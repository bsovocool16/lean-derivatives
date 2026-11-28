import Derivatives.ISDACompiler

/-!
# What it means for an ISDA relationship to compile

For a given history of events, the 2002 form usually determines one outcome: a termination date,
a basis and a close-out payment. At a few points it does not. We model the text as a **relation**:
the set of outcomes reachable when every open point is resolved in some way the text allows. The
compiler is sound and complete with respect to that relation:

* if it returns `unique o`, then `o` is permitted and every permitted outcome equals `o`
  (`explore_unique_sound`);
* if it returns `ambiguous o₁ o₂`, then both are permitted and they differ (`explore_ambiguous_sound`),
  so the halt is real: the text, as modelled, allows two different outcomes for this history;
* every permitted outcome is one the explorer found (`explore_complete`).

**The open points** (`DayChoice`) are where the form, as modelled, leaves the next state
undetermined. Each one's option set comes from the clause-level results in `ISDA.lean`:
* *mutual non-payment* (2(a)(iii)): the two static fixed points, "A defaulted" and "B defaulted"
  (`mutual_nonpayment_asymmetric`), plus the start-of-day reading, "both defaulted";
* *5(c)(ii)*: the exclusive and residual readings (`hierarchy_readings_diverge`);
* *same-day notices on different bases*: one option per basis among the earliest candidates.
  6(c)(i) makes each notice effective, and nothing ranks them (`resolve_conflict`).

A Credit Event Upon Merger affecting both parties is **not** an open point. The text determines
that nobody may designate (`ceum_two_affected_no_designator`). The outcome is unique: there is no
termination on that ground, which is a gap in the bargain but not an ambiguity.

**The four elections** (`Elections4`) close the open points, plus the CEUM gap. With all four
set, every day has exactly one option, so the program is a total, deterministic function of the
history (`explore_total`).

What is *not* shown here: that the deterministic transition between open points (`stepWith`)
matches the text. That rests on the clause-level theorems in `ISDA.lean`, the worked runs, and
the tests.
-/

namespace Derivatives
namespace ISDA
namespace Compiler

/-! ## Open points and the elections that close them -/

inductive MutualChoice | aDefaults | bDefaults | bothDefault
deriving DecidableEq, Repr

inductive TieRule | preferEoD | preferTE
deriving DecidableEq, Repr

inductive CeumRule | eitherParty
deriving DecidableEq, Repr

/-- Extra Schedule elections that make the form executable. `none` leaves the point open. -/
structure Elections4 where
  mutualNP : Option MutualChoice := none
  h5cii : Option Reading := none
  tieBreak : Option TieRule := none
  ceumBoth : Option CeumRule := none
deriving DecidableEq, Repr

def Elections4.complete (e : Elections4) : Bool :=
  e.mutualNP.isSome && e.h5cii.isSome && e.tieBreak.isSome && e.ceumBoth.isSome

/-- Defaults used to show the elections suffice: start-of-day for mutual non-payment, the residual
reading of 5(c)(ii), the default route first on a tie, and either party under a two-sided CEUM. -/
def Elections4.defaults : Elections4 :=
  { mutualNP := some .bothDefault, h5cii := some .residual, tieBreak := some .preferEoD, ceumBoth := some .eitherParty }

structure DayChoice where
  read : Bool          -- the reading of "has occurred" (true: a same-day failure counts)
  dA : Bool            -- whether A's obligation is due today
  dB : Bool
  h : Reading
  t : Nat
deriving DecidableEq, Repr

instance : Inhabited DayChoice := ⟨⟨false, true, true, .exclusive, 0⟩⟩

structure Prog where
  terms : Terms
  trades : List Trade
  el : Elections4

def Prog.base (P : Prog) : Program := compile P.terms P.trades {}

namespace Prog

/-! ## The day, split into phases -/

/-- Status events before payments. -/
def phaseA (P : Prog) (s0 : St) (d : Nat) (f : DayFacts) : St := Id.run do
  let mut s := s0
  for p in parties do
    -- Unpaid Amounts are measured as at the Early Termination Date: a later payment does not
    -- change them (6(e), Section 14)
    if f.cure p && !(match s.etd with | some e => e.day < d | none => false) then
      -- a remedied failure-to-pay default is no longer "continuing" (6(a), 2(a)(iii))
      let eodFromPayment := match s.noticeDay p, s.eodSince p with
        | some _, some _ => s.petitionDay p == none
        | _, _ => false
      s := { s with overdue := upd s.overdue p 0, missDay := upd s.missDay p none, noticeDay := upd s.noticeDay p none,
                    eodSince := if eodFromPayment then upd s.eodSince p none else s.eodSince }
    if f.petition p then s := { s with petitionDay := upd s.petitionDay p (some d) }
    if f.dismiss p && (s.dismissedDay p).isNone then s := { s with dismissedDay := upd s.dismissedDay p (some d) }
    if f.ceum p && P.terms.ceum.contains p && !s.ceumOn.contains p then s := { s with ceumOn := s.ceumOn ++ [p] }
    if f.illegal p && s.illegal.isNone then
      let ts := (P.trades.map (·.id)).filter (f.illegalTrade p)
      s := { s with illegal := some (p, d), illegalTrades := ts }
  for i in List.range P.terms.ates.length do
    if f.ate i && !s.atesOn.contains i then s := { s with atesOn := s.atesOn ++ [i] }
  -- 5(a)(i): an unremedied failure becomes an Event of Default at the start of the second Local
  -- Business Day after notice, before that day's payments
  for p in parties do
    if (s.eodSince p).isNone then
      match s.noticeDay p with
      | some n => if d ≥ n + 2 && s.overdue p > 0 then s := { s with eodSince := upd s.eodSince p (some (n + 2)) }
      | none => pure ()
  return s

def stopped (s : St) (d : Nat) : Bool := match s.etd with | some e => e.day ≤ d | none => false

def owesOf (due : Int × Int × Int × Int) (p : Party) : Int :=
  match p with | .a => due.1 | .b => due.2.1

def illOf (s : St) (f : DayFacts) (p : Party) : Bool :=
  f.missByIll p && (match s.illegal with | some (q, _) => q == p | none => false)

def regAteOf (P : Prog) (s : St) (p : Party) : Bool :=
  s.atesOn.any fun i => match P.terms.ates[i]? with
    | some sp => sp.regulatory && sp.affected.contains p | none => false

/-- What each party pays today on live trades given which obligations are due (2(a)(i), 2(c),
5(d)), and what each would have paid but for 2(a)(iii) or 5(d) (for Unpaid Amounts). Netting under
2(c) comes first, per trade and per date, and the condition then applies to the net obligation.
Returns (A pays, B pays, A's held-back amount, B's held-back amount). -/
def owedWith (P : Prog) (s : St) (d : Nat) (dA dB : Bool) : Int × Int × Int × Int := Id.run do
  let live := P.trades.filter fun tr => match s.etd with | some e => !e.trades.contains tr.id | none => true
  let mut pA : Int := 0
  let mut pB : Int := 0
  let mut hA : Int := 0
  let mut hB : Int := 0
  for tr in live do
    let deferred := Program.waitingOn s d && s.illegalTrades.contains tr.id
    for (day, ya, yb) in tr.flows do
      if day == d then
        if deferred then
          hA := hA + max 0 (ya - yb); hB := hB + max 0 (yb - ya)
        else
          -- 2(c) nets first; 2(a)(iii) then holds back the net payer's obligation (Lomas, paras 72–79)
          let nA := max 0 (ya - yb)
          let nB := max 0 (yb - ya)
          if dA then pA := pA + nA else hA := hA + nA
          if dB then pB := pB + nB else hB := hB + nB
  return (pA, pB, hA, hB)

/-- Due at the start of the day: no default or potential default of the other party has occurred on
an earlier day, and no Early Termination Date has been reached. -/
def startDue (P : Prog) (s : St) (p : Party) (d : Nat) : Bool := !Program.suspended P.base s p d

def payOf (o : Int × Int × Int × Int) (p : Party) : Int := match p with | .a => o.1 | .b => o.2.1
def heldOf (o : Int × Int × Int × Int) (p : Party) : Int := match p with | .a => o.2.2.1 | .b => o.2.2.2

/-- A failure today (5(a)(i)) by `p`, other than one caused by an Illegality (5(c)(i)). -/
def failsWith (P : Prog) (s : St) (d : Nat) (f : DayFacts) (dA dB : Bool) (p : Party) : Bool :=
  f.miss p && payOf (P.owedWith s d dA dB) p > 0 && !illOf s f p

/-- The due-flags consistent with 2(a)(iii) when a failure earlier the same day counts: each party's
obligation is due iff it was due at the start of the day and the other party has not failed today. -/
def staticDues (P : Prog) (s : St) (d : Nat) (f : DayFacts) : List (Bool × Bool) :=
  let sa := P.startDue s .a d
  let sb := P.startDue s .b d
  [(true, true), (true, false), (false, true), (false, false)].filter fun (dA, dB) =>
    dA == (sa && !P.failsWith s d f dA dB .b) && dB == (sb && !P.failsWith s d f dA dB .a)

/-- The 5(c)(ii) open point: a failure caused by an Illegality of a party affected by an
illegality-type Additional Termination Event, before the reading has been fixed. -/
def h5Cond (P : Prog) (s : St) (d : Nat) (f : DayFacts) (dA dB : Bool) : Bool :=
  s.h5Read.isNone && !stopped s d && parties.any fun p =>
    f.miss p && payOf (P.owedWith s d dA dB) p > 0 && illOf s f p && regAteOf P s p

/-- Payments and failures, given the day's resolution. -/
def phaseB (P : Prog) (sA : St) (d : Nat) (f : DayFacts) (c : DayChoice) : St := Id.run do
  let o := P.owedWith sA d c.dA c.dB
  let mut s := { sA with suspendedOwed := upd (upd sA.suspendedOwed .a (sA.suspendedOwed .a + heldOf o .a)) .b (sA.suspendedOwed .b + heldOf o .b) }
  if stopped s d then return s
  if (f.miss .a || f.miss .b) && s.sameDayRead.isNone && !P.terms.noPEoD then
    s := { s with sameDayRead := some c.read }
  if P.h5Cond sA d f c.dA c.dB then s := { s with h5Read := some c.h }
  for p in parties do
    let owes := payOf o p
    if f.miss p && owes > 0 then
      if illOf s f p then
        s := { s with suspendedOwed := upd s.suspendedOwed p (s.suspendedOwed p + owes), illFailure := upd s.illFailure p true }
      else
        s := { s with overdue := upd s.overdue p (s.overdue p + owes),
                      missDay := upd s.missDay p (some ((s.missDay p).getD d)) }
    else if owes > 0 then
      s := { s with paidAfter := s.paidAfter ++ [(d, p, owes)] }
  return s

/-- 5(c)(ii): the Illegality affecting `x` is treated as the illegality-type Additional Termination
Event it also constitutes, unless a failure it caused puts it within clause (i) and the exclusive
reading applies. -/
def illegalityDisplaced (P : Prog) (s : St) (x : Party) : Bool :=
  regAteOf P s x && !(s.illFailure x && s.h5Read == some .exclusive)

/-- Notices, Events of Default (with AET candidates) and designations. -/
def phaseC (P : Prog) (sB : St) (d : Nat) (f : DayFacts) : St × List ETD := Id.run do
  let mut s := sB
  for p in parties do
    if f.notice p && (s.missDay p).isSome && (s.noticeDay p).isNone then
      s := { s with noticeDay := upd s.noticeDay p (some d) }
  let mut cands : List ETD := []
  let all := P.trades.map (·.id)
  for p in parties do
    if (s.eodSince p).isNone then
      match s.noticeDay p with
      | some n => if d ≥ n + 2 && s.overdue p > 0 then s := { s with eodSince := upd s.eodSince p (some (n + 2)) }
      | none => pure ()
    if f.voluntary p then
      if (s.eodSince p).isNone then s := { s with eodSince := upd s.eodSince p (some d) }
      if P.terms.aet.contains p then cands := cands ++ [⟨d, .eod p, all, true⟩]
    match s.petitionDay p with
    | some t =>
      match creditorPetitionEoDDay t none (s.dismissedDay p) with
      | some e =>
        if e == d then
          if (s.eodSince p).isNone then s := { s with eodSince := upd s.eodSince p (some d) }
          if P.terms.aet.contains p then
            match aetDate 4 none t d with
            | some back => cands := cands ++ [⟨back, .eod p, all, true⟩]
            | none => pure ()
      | none => pure ()
    | none => pure ()
  let mut chosen : List Party := []
  for p in parties do
    let routes := [Route2.eod, .ceum, .illegality] ++ (List.range P.terms.ates.length).map Route2.ate
    for r in routes do
      if f.designate p r then
        let res : Except String ETD :=
          if r == .ceum && s.ceumOn.length == 2 then
            match P.el.ceumBoth with
            | some .eitherParty => .ok ⟨d, .twoAffected, all, false⟩
            | none => .error "Credit Event Upon Merger affects both parties: no Non-affected Party"
          else if r == .illegality then
            match s.illegal with
            | some (x, _) =>
              if P.illegalityDisplaced s x then .error "treated as the Termination Event under 5(c)(ii)"
              else Program.check P.base s d p r
            | none => Program.check P.base s d p r
          else Program.check P.base s d p r
        if r == .ceum && s.ceumOn.length == 2 && P.el.ceumBoth.isNone then
          s := { s with gaps := s.gaps ++ [.ceumNoDesignator d] }
        match res with
        | .ok e =>
          if !(chosen.contains p) then
            cands := cands ++ [e]
            chosen := chosen ++ [p]
        | .error why => s := { s with warnings := s.warnings ++ [.rejected d p r why] }
  return (s, cands)

/-- The candidates on the earliest day, one per distinct basis. -/
def tied (cur : Option ETD) (cands : List ETD) : List ETD :=
  match allCands cur cands with
  | [] => []
  | x :: xs =>
    let first := (x :: xs).filter (·.day == minDay x xs)
    first.foldl (fun acc e => if acc.any (·.basis == e.basis) then acc else acc ++ [e]) []

def isEoDBasis : Basis → Bool | .eod _ => true | _ => false

/-- Options at the tie open point: indices into `tied`. -/
def tieOpts (P : Prog) (cur : Option ETD) (cands : List ETD) : List Nat :=
  let ts := tied cur cands
  if ts.length ≤ 1 then [0]
  else match P.el.tieBreak with
    | some .preferEoD => [(ts.findIdx (fun e => isEoDBasis e.basis)) % ts.length]
    | some .preferTE => [(ts.findIdx (fun e => !isEoDBasis e.basis)) % ts.length]
    | none => List.range ts.length

/-- Settle the Early Termination Date and record the day. -/
def phaseD (P : Prog) (sC : St) (d : Nat) (cands : List ETD) (t : Nat) : St := Id.run do
  let mut s := sC
  if !cands.isEmpty then
    let ts := tied s.etd cands
    let new : Option ETD := if ts.length ≤ 1 then ts.head? else ts[t % ts.length]?
    match s.etd, new with
    | some old, some n => if n.day < old.day then s := { s with warnings := s.warnings ++ [.superseded d] }
    | _, _ => pure ()
    match new with
    | some n => if n.auto && n.day < d then s := { s with warnings := s.warnings ++ [.lookBackPayments n.day d] }
    | none => pure ()
    s := { s with etd := new }
  let ds : DayState := {
    day := d
    peod := parties.filter (fun p => Program.peodOn s p && !Program.eodOn s p d)
    eod := parties.filter (fun p => Program.eodOn s p d)
    suspended := parties.filter (fun p => Program.suspended P.base s p d)
    waiting := Program.waitingOn s d
    mayDesignate := []
    etd := s.etd.map (·.day) }
  return { s with days := s.days ++ [ds] }

def stepWith (P : Prog) (s : St) (d : Nat) (f : DayFacts) (c : DayChoice) : St :=
  let sA := P.phaseA s d f
  let sB := P.phaseB sA d f c
  let (sC, cands) := P.phaseC sB d f
  P.phaseD sC d cands c.t

/-- The readings of "has occurred" still open today. -/
def readOpts (P : Prog) (sA : St) (d : Nat) (f : DayFacts) : List Bool :=
  if (f.miss .a || f.miss .b) && sA.sameDayRead.isNone && !P.terms.noPEoD && !stopped sA d then
    match P.el.mutualNP with
    | some .bothDefault => [false]
    | some _ => [true]
    | none => [false, true]
  else [sA.sameDayRead.getD false]

/-- The due-flags each reading allows today. -/
def dueOpts (P : Prog) (sA : St) (d : Nat) (f : DayFacts) (read : Bool) : List (Bool × Bool) :=
  let start := (P.startDue sA .a d, P.startDue sA .b d)
  let cs := if read && !P.terms.noPEoD && !stopped sA d then P.staticDues sA d f else [start]
  let cs := if cs.isEmpty then [start] else cs
  match P.el.mutualNP with
  | some .aDefaults => [(cs.find? (· == (true, false))).getD (cs.headD start)]
  | some .bDefaults => [(cs.find? (· == (false, true))).getD (cs.headD start)]
  | some .bothDefault => [cs.headD start]
  | none => cs

def h5Opts (P : Prog) (sA : St) (d : Nat) (f : DayFacts) (dA dB : Bool) : List Reading :=
  if P.h5Cond sA d f dA dB then (match P.el.h5cii with | some r => [r] | none => [.exclusive, .residual]) else [.exclusive]

/-- Every way the text allows the day to be resolved. -/
def dayOpts (P : Prog) (s : St) (d : Nat) (f : DayFacts) : List DayChoice :=
  let sA := P.phaseA s d f
  (P.readOpts sA d f).flatMap fun r => (P.dueOpts sA d f r).flatMap fun (dA, dB) =>
    (P.h5Opts sA d f dA dB).flatMap fun h =>
      let sB := P.phaseB sA d f ⟨r, dA, dB, h, 0⟩
      let (sC, cands) := P.phaseC sB d f
      (P.tieOpts sC.etd cands).map fun t => ⟨r, dA, dB, h, t⟩

def optsNE (l : List DayChoice) : List DayChoice := if l.isEmpty then [default] else l

def pick (l : List DayChoice) (i : Nat) : DayChoice := (optsNE l)[i % (optsNE l).length]?.getD default

/-! ## Runs: one per choice oracle, and all of them -/

def runWith (P : Prog) (es : List Dated) (o : Nat → Nat) : Nat → St
  | 0 => P.stepWith {} 0 (Program.factsOn es 0) (pick (P.dayOpts {} 0 (Program.factsOn es 0)) (o 0))
  | n + 1 =>
    let s := P.runWith es o n
    P.stepWith s (n + 1) (Program.factsOn es (n + 1)) (pick (P.dayOpts s (n + 1) (Program.factsOn es (n + 1))) (o (n + 1)))

def runAll (P : Prog) (es : List Dated) : Nat → List St
  | 0 => (optsNE (P.dayOpts {} 0 (Program.factsOn es 0))).map (P.stepWith {} 0 (Program.factsOn es 0))
  | n + 1 => (P.runAll es n).flatMap fun s =>
      (optsNE (P.dayOpts s (n + 1) (Program.factsOn es (n + 1)))).map (P.stepWith s (n + 1) (Program.factsOn es (n + 1)))

/-- What the parties end up with: the Early Termination Date and the 6(e) payment. -/
abbrev Outcome := Option ETD × Settlement

def outcome (P : Prog) (inp : Inputs) (s : St) : Outcome :=
  (s.etd, match Program.closeOut P.base inp s with | some (_, st) => st | none => none)

/-- **The text as a relation**: `o` is permitted if some resolution of the open points yields it. -/
def Permits (P : Prog) (inp : Inputs) (es : List Dated) (o : Outcome) : Prop :=
  ∃ oracle : Nat → Nat, P.outcome inp (P.runWith es oracle inp.horizon) = o

inductive Verdict
  | unique (o : Outcome)
  | ambiguous (o₁ o₂ : Outcome)
  | empty
deriving Repr, DecidableEq

def Verdict.isUnique : Verdict → Bool | .unique _ => true | _ => false
def Verdict.isAmbiguous : Verdict → Bool | .ambiguous _ _ => true | _ => false

def outcomes (P : Prog) (inp : Inputs) (es : List Dated) : List Outcome :=
  ((P.runAll es inp.horizon).map (P.outcome inp)).eraseDups

def explore (P : Prog) (inp : Inputs) (es : List Dated) : Verdict :=
  match P.outcomes inp es with
  | [] => .empty
  | [x] => .unique x
  | x :: y :: _ => .ambiguous x y

/-- The deterministic run under the first option everywhere (used for day-by-day reports). -/
def report (P : Prog) (inp : Inputs) (es : List Dated) : St := P.runWith es (fun _ => 0) inp.horizon

end Prog

/-! ## Soundness and completeness -/

namespace Prog

theorem pick_mem (l : List DayChoice) (i : Nat) : pick l i ∈ optsNE l := by
  unfold pick
  have hne : (optsNE l).length > 0 := by unfold optsNE; split <;> simp_all [List.isEmpty_iff]; exact List.length_pos_iff.mpr ‹_›
  have hi : i % (optsNE l).length < (optsNE l).length := Nat.mod_lt _ hne
  rw [List.getElem?_eq_getElem hi]
  simp

theorem pick_index (l : List DayChoice) (i : Nat) (hi : i < (optsNE l).length) :
    pick l i = (optsNE l)[i] := by
  unfold pick
  rw [Nat.mod_eq_of_lt hi, List.getElem?_eq_getElem hi]
  rfl

theorem runWith_agree (P : Prog) (es : List Dated) (o₁ o₂ : Nat → Nat) :
    ∀ m, (∀ d, d ≤ m → o₁ d = o₂ d) → P.runWith es o₁ m = P.runWith es o₂ m := by
  intro m
  induction m with
  | zero => intro h; simp [runWith, h 0 (Nat.le_refl 0)]
  | succ n ih =>
    intro h
    have := ih (fun d hd => h d (by omega))
    simp only [runWith, this, h (n + 1) (Nat.le_refl _)]

/-- **The explorer reaches exactly the states some resolution of the open points reaches.** -/
theorem mem_runAll (P : Prog) (es : List Dated) (n : Nat) (s : St) :
    s ∈ P.runAll es n ↔ ∃ o : Nat → Nat, P.runWith es o n = s := by
  induction n generalizing s with
  | zero =>
    simp only [runAll, runWith, List.mem_map]
    constructor
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      exact ⟨fun _ => i, by rw [pick_index _ _ hi]⟩
    · rintro ⟨o, rfl⟩
      exact ⟨_, pick_mem _ _, rfl⟩
  | succ n ih =>
    simp only [runAll, runWith, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨s0, hs0, c, hc, rfl⟩
      obtain ⟨o, ho⟩ := (ih s0).mp hs0
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hc
      let o' : Nat → Nat := fun d => if d = n + 1 then i else o d
      have hag : P.runWith es o' n = P.runWith es o n :=
        runWith_agree P es o' o n (fun d hd => by simp [o']; omega)
      refine ⟨o', ?_⟩
      simp only [hag, ho]
      simp [o', pick_index _ _ hi]
    · rintro ⟨o, rfl⟩
      exact ⟨_, (ih _).mpr ⟨o, rfl⟩, _, pick_mem _ _, rfl⟩

theorem mem_outcomes (P : Prog) (inp : Inputs) (es : List Dated) (o : Outcome) :
    o ∈ P.outcomes inp es ↔ P.Permits inp es o := by
  unfold outcomes Permits
  rw [List.mem_eraseDups, List.mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    obtain ⟨or, rfl⟩ := (mem_runAll P es _ s).mp hs
    exact ⟨or, rfl⟩
  · rintro ⟨or, rfl⟩
    exact ⟨_, (mem_runAll P es _ _).mpr ⟨or, rfl⟩, rfl⟩

/-- **Completeness.** Every outcome the text permits is one the explorer finds. -/
theorem explore_complete (P : Prog) (inp : Inputs) (es : List Dated) (o : Outcome)
    (h : P.Permits inp es o) : o ∈ P.outcomes inp es := (mem_outcomes P inp es o).mpr h

/-- **Soundness, unique case.** A `unique` verdict is the only outcome the text permits. -/
theorem explore_unique_sound (P : Prog) (inp : Inputs) (es : List Dated) (o : Outcome)
    (h : P.explore inp es = .unique o) :
    P.Permits inp es o ∧ ∀ o', P.Permits inp es o' → o' = o := by
  unfold explore at h
  generalize hl : P.outcomes inp es = L at h
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp at h
  subst h
  refine ⟨(mem_outcomes P inp es _).mp (by rw [hl]; simp), ?_⟩
  intro o' ho'
  have := (mem_outcomes P inp es o').mpr ho'
  rw [hl] at this
  simpa using this

theorem eraseDups_two_ne {α} [BEq α] [LawfulBEq α] (l : List α) (a b : α) (r : List α)
    (h : l.eraseDups = a :: b :: r) : a ≠ b := by
  cases l with
  | nil => simp at h
  | cons z zs =>
    rw [List.eraseDups_cons] at h
    have h1 : z = a := (List.cons.inj h).1
    have h2 : (zs.filter (fun w => !w == z)).eraseDups = b :: r := (List.cons.inj h).2
    have hb : b ∈ (zs.filter (fun w => !w == z)).eraseDups := by rw [h2]; simp
    rw [List.mem_eraseDups, List.mem_filter] at hb
    intro hab
    have hbz : b = z := by rw [← hab, ← h1]
    have := hb.2
    simp [hbz] at this

/-- **Soundness, ambiguous case: every halt is real.** Both witnesses are permitted, and they
differ. -/
theorem explore_ambiguous_sound (P : Prog) (inp : Inputs) (es : List Dated) (o₁ o₂ : Outcome)
    (h : P.explore inp es = .ambiguous o₁ o₂) :
    P.Permits inp es o₁ ∧ P.Permits inp es o₂ ∧ o₁ ≠ o₂ := by
  unfold explore at h
  generalize hl : P.outcomes inp es = L at h
  rcases L with _ | ⟨x, _ | ⟨y, rest⟩⟩ <;> simp at h
  obtain ⟨h1, h2⟩ := h
  subst h1 h2
  refine ⟨(mem_outcomes P inp es _).mp (by rw [hl]; simp),
          (mem_outcomes P inp es _).mp (by rw [hl]; simp), ?_⟩
  unfold outcomes at hl
  exact eraseDups_two_ne _ _ _ _ hl

/-- The explorer never comes back empty: at least one resolution exists. -/
theorem explore_nonempty (P : Prog) (inp : Inputs) (es : List Dated) : P.explore inp es ≠ .empty := by
  have : P.Permits inp es (P.outcome inp (P.runWith es (fun _ => 0) inp.horizon)) := ⟨_, rfl⟩
  have hm := explore_complete P inp es _ this
  unfold explore
  intro h
  split at h
  · rename_i hl; rw [hl] at hm; simp at hm
  · cases h
  · cases h

/-! ## The four elections make the program total -/

theorem tieOpts_single (P : Prog) (cur : Option ETD) (cands : List ETD) (h : P.el.tieBreak.isSome) :
    (P.tieOpts cur cands).length = 1 := by
  unfold tieOpts
  cases ht : P.el.tieBreak with
  | none => simp [ht] at h
  | some r => cases r <;> simp only [ht] <;> split <;> simp

theorem flatMap_singletons {α β} (l : List α) (f : α → List β) (hl : l.length = 1) (hf : ∀ a, (f a).length = 1) :
    (l.flatMap f).length = 1 := by
  match l, hl with
  | [x], _ => simp [hf x]

theorem readOpts_single (P : Prog) (sA : St) (d : Nat) (f : DayFacts) (h : P.el.mutualNP.isSome) :
    (P.readOpts sA d f).length = 1 := by
  unfold readOpts
  cases hm : P.el.mutualNP with
  | none => simp [hm] at h
  | some m => cases m <;> split <;> simp

theorem dueOpts_single (P : Prog) (sA : St) (d : Nat) (f : DayFacts) (r : Bool) (h : P.el.mutualNP.isSome) :
    (P.dueOpts sA d f r).length = 1 := by
  unfold dueOpts
  cases hm : P.el.mutualNP with
  | none => simp [hm] at h
  | some m => cases m <;> simp

theorem h5Opts_single (P : Prog) (sA : St) (d : Nat) (f : DayFacts) (dA dB : Bool) (h : P.el.h5cii.isSome) :
    (P.h5Opts sA d f dA dB).length = 1 := by
  unfold h5Opts
  cases hm : P.el.h5cii with
  | none => simp [hm] at h
  | some m => split <;> simp

theorem dayOpts_single (P : Prog) (s : St) (d : Nat) (f : DayFacts) (h : P.el.complete) :
    (P.dayOpts s d f).length = 1 := by
  simp only [Elections4.complete, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hm, hr⟩, ht⟩, -⟩ := h
  unfold dayOpts
  apply flatMap_singletons _ _ (readOpts_single P _ d f hm)
  intro r
  apply flatMap_singletons _ _ (dueOpts_single P _ d f r hm)
  intro dd
  apply flatMap_singletons _ _ (h5Opts_single P _ d f _ _ hr)
  intro h'
  simp only [List.length_map]
  exact tieOpts_single P _ _ ht

theorem optsNE_single (l : List DayChoice) (h : l.length = 1) : (optsNE l).length = 1 := by
  unfold optsNE; split <;> simp_all

theorem runAll_single (P : Prog) (es : List Dated) (h : P.el.complete) : ∀ n, (P.runAll es n).length = 1 := by
  intro n
  induction n with
  | zero => simp [runAll, optsNE_single _ (dayOpts_single P _ _ _ h)]
  | succ n ih =>
    simp only [runAll]
    apply flatMap_singletons _ _ ih
    intro s
    simp [optsNE_single _ (dayOpts_single P _ _ _ h)]

theorem eraseDups_single {α} [BEq α] (l : List α) (h : l.length = 1) : ∃ x, l.eraseDups = [x] := by
  match l, h with
  | [x], _ => exact ⟨x, by simp [List.eraseDups_cons]⟩

/-- **Totality.** With all four elections made, the program never halts: for every history it
returns the unique outcome the text plus the elections determine. -/
theorem explore_total (P : Prog) (inp : Inputs) (es : List Dated) (h : P.el.complete) :
    ∃ o, P.explore inp es = .unique o := by
  have hl : ((P.runAll es inp.horizon).map (P.outcome inp)).length = 1 := by
    simp [runAll_single P es h]
  obtain ⟨x, hx⟩ := eraseDups_single _ hl
  exact ⟨x, by simp [explore, outcomes, hx]⟩

/-- **Determinism up to listing order**, for the explorer. -/
theorem explore_congr (P : Prog) (inp : Inputs) (l1 l2 : List Dated) (h : ∀ e, e ∈ l1 ↔ e ∈ l2) :
    P.explore inp l1 = P.explore inp l2 := by
  have : ∀ n, P.runAll l1 n = P.runAll l2 n := by
    intro n
    induction n with
    | zero => simp [runAll, factsOn_congr l1 l2 h]
    | succ n ih => simp [runAll, ih, factsOn_congr l1 l2 h]
  simp [explore, outcomes, this]

end Prog

/-! ## Worked histories -/

def ex : Prog := ⟨{}, [swap1, swap2], {}⟩
def exInp : Inputs := { horizon := 6, coa := fun p _ => match p with | .a => 50 | .b => -30 }

/-- A plain default is unique. -/
theorem plain_default_unique :
    (ex.explore exInp [⟨2, .miss .b false⟩, ⟨2, .notice .b⟩, ⟨4, .designate .a .eod⟩]).isUnique = true := by
  decide

/-- Mutual non-payment followed by notices and a designation by A: the outcome depends on who
defaulted, so the halt is real. -/
theorem mutual_real :
    (ex.explore exInp [⟨1, .miss .a false⟩, ⟨1, .miss .b false⟩, ⟨1, .notice .b⟩, ⟨1, .notice .a⟩,
        ⟨3, .designate .a .eod⟩]).isAmbiguous = true := by decide

/-- Mutual non-payment that is cured the next day, with no notice and no designation: every
resolution ends the same way, so there is nothing to halt for. -/
theorem mutual_spurious :
    (ex.explore exInp [⟨1, .miss .a false⟩, ⟨1, .miss .b false⟩, ⟨2, .cure .a⟩, ⟨2, .cure .b⟩]).isUnique = true := by
  decide

end Compiler
end ISDA
end Derivatives
