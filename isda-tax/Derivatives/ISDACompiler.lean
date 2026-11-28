import Derivatives.ISDAElections

/-!
# A compiler for ISDA 2002 relationships

`compile` takes a Schedule's elections (`Terms`), the trades (`Trade`: dated payment flows in one
currency) and a reading for each known ambiguity (`Readings`). It returns a program
(`Program.run`) that steps through the days of a dated event stream (missed payments, notices,
cures, bankruptcy petitions, Termination Events, designations). Each day it reports the state the
2002 Master Agreement puts the parties in. At the end it computes the 6(e) payment, given each
party's Close-out Amounts as inputs. All the clause logic comes from `ISDA.lean` and
`ISDATimeline.lean`.

Where the form gives no answer, the program never chooses silently:
* **halts** with a named `Ambiguity` (mutual non-payment, same-day conflicting designations, the
  5(c)(ii) reading), unless the corresponding `Readings` field supplies a reading;
* records a named `Gap` and refuses the act when the form gives nobody the right (CEUM with two
  Affected Parties);
* records a `Warning` when the form gives an answer that is surprising (AET superseding an earlier
  designation, payments made in the AET look-back window).

Properties proved below:
* `facts_congr`, `run_congr`: the result depends only on *which* events happen on which day, not
  on the order in which they are listed (determinism up to listing order);
* `resolve_le`, `resolve_conflict`: the Early Termination Date is the earliest valid candidate,
  and the program halts when the earliest candidates disagree on the basis, so there is never more
  than one Early Termination Date;
* `closeOut_agrees`, `closeOut_total`: the compiled close-out is exactly the base module's
  6(e) function, so it inherits `eta_total` (nothing, or one positive payment one way);
* `mutual_halts`: mutual non-payment without a reading halts.

Simplifications: one currency; every day is a Local Business Day; the notice of a failure to pay is
an event; Close-out Amounts are inputs. Under 5(d), payments deferred during a Waiting Period are
carried to close-out as Unpaid Amounts rather than demanded again. A 2(a)(iii) time limit ends the
suspension for later payments only.
-/

namespace Derivatives
namespace ISDA
namespace Compiler

/-! ## Inputs -/

structure Trade where
  id : Nat
  flows : List (Nat × Int × Int)     -- (day, owed by A, owed by B)
deriving DecidableEq, Repr

structure AteSpec where
  affected : List Party
  regulatory : Bool := false          -- keyed to illegality / change in law
deriving DecidableEq, Repr

/-- A Schedule's elections, as far as the compiler needs them. -/
structure Terms where
  aet : List Party := []
  ceum : List Party := []
  ates : List AteSpec := []
  suspensionLimit : Option Nat := none   -- 2(a)(iii)(1) ceases this many days after the default
  noPEoD : Bool := false                  -- "Potential Event of Default" deleted from 2(a)(iii)(1)
  setOff : Bool := true                   -- 6(f) left in place
  mtpn : Bool := false                    -- Multiple Transaction Payment Netting
deriving DecidableEq, Repr

inductive Route2
  | eod
  | ate (i : Nat)
  | ceum
  | illegality
deriving DecidableEq, Repr

inductive Ev
  | miss (p : Party) (byIllegality : Bool)   -- p fails to pay what it owes today
  | notice (p : Party)                       -- notice of p's failure to pay becomes effective
  | cure (p : Party)                         -- p pays everything overdue
  | petition (p : Party)                     -- creditor's petition against p (5(a)(vii)(4)(B))
  | dismiss (p : Party)
  | voluntaryBankruptcy (p : Party)          -- 5(a)(vii)(1), (3), (5) or (6)
  | ate (i : Nat)                            -- Additional Termination Event number i occurs
  | ceum (p : Party)                         -- Designated Event weakening p's credit
  | illegality (p : Party) (trades : List Nat)  -- 5(b)(i)(1) Illegality affecting p on these trades
  | designate (by_ : Party) (r : Route2)     -- notice designating today as Early Termination Date
deriving DecidableEq, Repr

structure Dated where
  day : Nat
  ev : Ev
deriving DecidableEq, Repr

inductive MutualReading | startOfDay
deriving DecidableEq, Repr

/-- A reading for each ambiguity the compiler knows about. `none` means: halt if it arises. -/
structure Readings where
  mutualReading : Option MutualReading := none
  h5cii : Option Reading := none
deriving DecidableEq, Repr

structure Inputs where
  horizon : Nat
  coa : Party → Nat → Int := fun _ _ => 0     -- each party's Close-out Amount per trade
  otherAmounts : Int := 0                      -- owed by B to A outside the agreement (6(f))

/-! ## Outputs -/

inductive Ambiguity
  | mutualNonPayment (day : Nat)
  | sameDayConflict (day : Nat) (bases : List Basis)
  | hierarchy5cii (day : Nat)
deriving DecidableEq, Repr

inductive Gap
  | ceumNoDesignator (day : Nat)
deriving DecidableEq, Repr

inductive Warning
  | rejected (day : Nat) (by_ : Party) (r : Route2) (why : String)
  | superseded (day : Nat)          -- an earlier ETD from AET relation-back replaces a later one
  | lookBackPayments (fromDay toDay : Nat)   -- payments made after an AET date that relates back
deriving DecidableEq, Repr

structure ETD where
  day : Nat
  basis : Basis
  trades : List Nat
  auto : Bool
deriving DecidableEq, Repr

/-- The parties' position on one day, as the program reports it. -/
structure DayState where
  day : Nat
  peod : List Party
  eod : List Party
  suspended : List Party          -- parties whose payments 2(a)(iii) suspends
  waiting : Bool                  -- an Illegality Waiting Period is running
  mayDesignate : List (Party × Route2)
  etd : Option Nat
deriving DecidableEq, Repr

structure Report where
  days : List DayState
  etd : Option ETD
  settlement : Settlement         -- doubled amounts, as in ISDA.lean
  afterSetOff : Option Int        -- signed to A, doubled, if 6(f) applied
  halted : Option Ambiguity
  gaps : List Gap
  warnings : List Warning
deriving Repr

/-! ## One day's facts, from the events of that day

Every field is a membership test on the day's events, so the order in which events are listed
cannot matter (`facts_congr`). -/

structure DayFacts where
  miss : Party → Bool
  missByIll : Party → Bool
  notice : Party → Bool
  cure : Party → Bool
  petition : Party → Bool
  dismiss : Party → Bool
  voluntary : Party → Bool
  ate : Nat → Bool
  ceum : Party → Bool
  illegal : Party → Bool
  illegalTrade : Party → Nat → Bool
  designate : Party → Route2 → Bool

def facts (es : List Ev) : DayFacts where
  miss p := es.any fun e => e == .miss p false || e == .miss p true
  missByIll p := es.any fun e => e == .miss p true
  notice p := es.any fun e => e == .notice p
  cure p := es.any fun e => e == .cure p
  petition p := es.any fun e => e == .petition p
  dismiss p := es.any fun e => e == .dismiss p
  voluntary p := es.any fun e => e == .voluntaryBankruptcy p
  ate i := es.any fun e => e == .ate i
  ceum p := es.any fun e => e == .ceum p
  illegal p := es.any fun e => match e with | .illegality q _ => q == p | _ => false
  illegalTrade p t := es.any fun e => match e with | .illegality q ts => q == p && ts.contains t | _ => false
  designate p r := es.any fun e => e == .designate p r

theorem any_congr {α} (l1 l2 : List α) (h : ∀ e, e ∈ l1 ↔ e ∈ l2) (f : α → Bool) :
    l1.any f = l2.any f := by
  cases h1 : l1.any f <;> cases h2 : l2.any f <;> try rfl
  · rw [List.any_eq_false] at h1; rw [List.any_eq_true] at h2
    obtain ⟨x, hx, fx⟩ := h2; exact absurd fx (h1 x ((h x).2 hx))
  · rw [List.any_eq_true] at h1; rw [List.any_eq_false] at h2
    obtain ⟨x, hx, fx⟩ := h1; exact absurd fx (h2 x ((h x).1 hx))

/-- **Listing order does not matter.** Two event lists with the same members give the same day. -/
theorem facts_congr (l1 l2 : List Ev) (h : ∀ e, e ∈ l1 ↔ e ∈ l2) : facts l1 = facts l2 := by
  simp only [facts]
  congr 1 <;> funext <;> (try funext) <;> exact any_congr l1 l2 h _

/-! ## Early Termination Date resolution -/

def allCands (cur : Option ETD) (cands : List ETD) : List ETD :=
  (match cur with | some e => [e] | none => []) ++ cands

def minDay (x : ETD) (xs : List ETD) : Nat := xs.foldl (fun a e => min a e.day) x.day

/-- Pick the Early Termination Date from the current one (if any) and today's valid candidates:
the earliest day wins; two different bases on that day are a conflict. -/
def resolve (cur : Option ETD) (cands : List ETD) : Except Unit (Option ETD) :=
  match allCands cur cands with
  | [] => .ok none
  | x :: xs =>
    let first := (x :: xs).filter (·.day == minDay x xs)
    if first.any (fun e => e.basis != (first.headD x).basis) then .error ()
    else .ok (first.head?)

theorem foldl_min_le (xs : List ETD) (init : Nat) :
    xs.foldl (fun a e => min a e.day) init ≤ init ∧
    ∀ e ∈ xs, xs.foldl (fun a e => min a e.day) init ≤ e.day := by
  induction xs generalizing init with
  | nil => simp
  | cons y ys ih =>
    simp only [List.foldl_cons, List.mem_cons]
    have := ih (min init y.day)
    refine ⟨by omega, ?_⟩
    intro e he
    rcases he with rfl | he
    · omega
    · exact this.2 e he

theorem head_filter_day {l : List ETD} {m : Nat} {e : ETD} (h : (l.filter (·.day == m)).head? = some e) :
    e.day = m := by
  have := List.mem_of_mem_head? (by rw [h]; rfl : e ∈ (l.filter (·.day == m)).head?)
  simp at this
  exact this.2

/-- **The chosen date is the earliest.** Whatever `resolve` picks is on or before the current
Early Termination Date and every candidate. -/
theorem resolve_le (cur : Option ETD) (cands : List ETD) (e : ETD)
    (h : resolve cur cands = .ok (some e)) :
    ∀ c ∈ allCands cur cands, e.day ≤ c.day := by
  unfold resolve at h
  split at h
  · cases h
  · rename_i x xs hall
    simp only at h
    split at h
    · cases h
    · simp only [Except.ok.injEq] at h
      have hd := head_filter_day h
      have hm := foldl_min_le xs x.day
      intro c hc
      rw [hall] at hc
      unfold minDay at hd
      rcases List.mem_cons.mp hc with rfl | hc
      · omega
      · have := hm.2 c hc; omega

/-- **Two bases on the earliest day halt.** -/
theorem resolve_conflict (e1 e2 : ETD) (h : e1.day = e2.day) (hb : e1.basis ≠ e2.basis) :
    resolve none [e1, e2] = .error () := by
  unfold resolve allCands minDay
  simp [h, Ne.symm hb]

/-! ## The program -/

structure St where
  overdue : Party → Int := fun _ => 0          -- unpaid by the party, past due
  suspendedOwed : Party → Int := fun _ => 0    -- would have been payable but for 2(a)(iii) / 5(d)
  missDay : Party → Option Nat := fun _ => none
  noticeDay : Party → Option Nat := fun _ => none
  eodSince : Party → Option Nat := fun _ => none
  petitionDay : Party → Option Nat := fun _ => none
  dismissedDay : Party → Option Nat := fun _ => none
  illegal : Option (Party × Nat) := none
  illegalTrades : List Nat := []
  illegalityDropped : Bool := false
  sameDayRead : Option Bool := none          -- reading of "has occurred" in 2(a)(iii), once it matters
  h5Read : Option Reading := none             -- reading of 5(c)(ii), once it matters
  illFailure : Party → Bool := fun _ => false -- a failure caused by an Illegality has occurred
  atesOn : List Nat := []
  ceumOn : List Party := []
  etd : Option ETD := none
  paidAfter : List (Nat × Party × Int) := []   -- ledger
  days : List DayState := []
  halted : Option Ambiguity := none
  gaps : List Gap := []
  warnings : List Warning := []

def upd {α} (f : Party → α) (p : Party) (v : α) : Party → α := fun q => if q == p then v else f q

def parties : List Party := [.a, .b]

def isSome' (o : Option Nat) (d : Nat) : Bool := match o with | some x => x ≤ d | none => false

structure Program where
  terms : Terms
  trades : List Trade
  readings : Readings

def compile (t : Terms) (trades : List Trade) (r : Readings) : Program := ⟨t, trades, r⟩

namespace Program

def eodOn (s : St) (p : Party) (d : Nat) : Bool := isSome' (s.eodSince p) d

def peodOn (s : St) (p : Party) : Bool := (s.missDay p).isSome && s.overdue p > 0

/-- 2(a)(iii)(1)-(2): is p's obligation to pay suspended today? -/
def suspended (P : Program) (s : St) (p : Party) (d : Nat) : Bool :=
  let q := p.other
  let byDefault :=
    (eodOn s q d || (!P.terms.noPEoD && peodOn s q)) &&
    (match P.terms.suspensionLimit, s.eodSince q with
      | some n, some e => d < e + n
      | _, _ => true)
  let byEtd := match s.etd with | some e => e.day ≤ d | none => false
  byDefault || byEtd

def waitingOn (s : St) (d : Nat) : Bool :=
  match s.illegal with
  | some (_, start) => !s.illegalityDropped && d < start + waitingPeriod (.illegality false) false + 1
  | none => false

/-- What each party owes today on live trades, after 2(a)(iii), 5(d) and 2(c). Returns (owed by A,
owed by B, suspended amounts of A, of B). -/
def dueToday (P : Program) (s : St) (d : Nat) : Int × Int × Int × Int := Id.run do
  let live := P.trades.filter fun tr => match s.etd with | some e => !e.trades.contains tr.id | none => true
  let mut netA : Int := 0
  let mut netB : Int := 0
  let mut susA : Int := 0
  let mut susB : Int := 0
  let mut grossA : Int := 0
  let mut grossB : Int := 0
  for tr in live do
    let deferred := waitingOn s d && s.illegalTrades.contains tr.id
    for (day, ya, yb) in tr.flows do
      if day == d then
        let sa := suspended P s .a d || deferred
        let sb := suspended P s .b d || deferred
        if sa then susA := susA + ya
        if sb then susB := susB + yb
        let a := if sa then 0 else ya
        let b := if sb then 0 else yb
        if P.terms.mtpn then
          grossA := grossA + a; grossB := grossB + b
        else
          if a > b then netA := netA + (a - b) else netB := netB + (b - a)
  if P.terms.mtpn then
    if grossA > grossB then netA := grossA - grossB else netB := grossB - grossA
  return (netA, netB, susA, susB)

def basisOfAte (aff : List Party) : Basis :=
  match aff with
  | [p] => .oneAffected p
  | _ => .twoAffected

/-- Validate one designation against the rights of 6(a) and 6(b)(iv). -/
def check (P : Program) (s : St) (d : Nat) (by_ : Party) (r : Route2) : Except String ETD :=
  let all := P.trades.map (·.id)
  match r with
  | .eod =>
    if eodOn s by_.other d then .ok ⟨d, .eod by_.other, all, false⟩
    else .error "no Event of Default with respect to the other party"
  | .ate i =>
    match P.terms.ates[i]? with
    | none => .error "no such Additional Termination Event"
    | some spec =>
      if !s.atesOn.contains i then .error "the event has not occurred"
      else if (designators (.te .additional spec.affected)).contains by_ then
        .ok ⟨d, basisOfAte spec.affected, all, false⟩
      else .error "not a designator for this event"
  | .ceum =>
    if s.ceumOn.isEmpty then .error "no Credit Event Upon Merger"
    else if (designators (.te .creditEventUponMerger s.ceumOn)).contains by_ then
      .ok ⟨d, basisOfAte s.ceumOn, all, false⟩
    else .error "not a designator for this event"
  | .illegality =>
    match s.illegal with
    | none => .error "no Illegality"
    | some (p, start) =>
      if s.illegalityDropped then .error "treated as the Termination Event under 5(c)(ii)"
      else if d < start + waitingPeriod (.illegality false) false + 1 then .error "Waiting Period running"
      else .ok ⟨d, .oneAffected p, s.illegalTrades, false⟩

/-- One day. -/
def step (P : Program) (s0 : St) (d : Nat) (f : DayFacts) : St := Id.run do
  let mut s := s0
  if s.halted.isSome then return s
  -- events that change status before payments
  for p in parties do
    if f.cure p then
      s := { s with overdue := upd s.overdue p 0, missDay := upd s.missDay p none, noticeDay := upd s.noticeDay p none }
    if f.petition p then s := { s with petitionDay := upd s.petitionDay p (some d) }
    if f.dismiss p && (s.dismissedDay p).isNone then s := { s with dismissedDay := upd s.dismissedDay p (some d) }
    -- 5(b)(v) applies only to a party for which the Schedule elects it
    if f.ceum p && P.terms.ceum.contains p && !s.ceumOn.contains p then s := { s with ceumOn := s.ceumOn ++ [p] }
    if f.illegal p && s.illegal.isNone then
      let ts := (P.trades.map (·.id)).filter (f.illegalTrade p)
      s := { s with illegal := some (p, d), illegalTrades := ts }
  for i in List.range P.terms.ates.length do
    if f.ate i && !s.atesOn.contains i then s := { s with atesOn := s.atesOn ++ [i] }
  -- payments
  let (owA, owB, susA, susB) := dueToday P s d
  s := { s with suspendedOwed := upd (upd s.suspendedOwed .a (s.suspendedOwed .a + susA)) .b (s.suspendedOwed .b + susB) }
  let owes : Party → Int := fun p => match p with | .a => owA | .b => owB
  let stopped := match s.etd with | some e => e.day ≤ d | none => false
  if !stopped then
    -- mutual non-payment (I11)
    -- deleting "Potential Event of Default" from 2(a)(iii)(1) removes the circularity
    if f.miss .a && f.miss .b && owA > 0 && owB > 0 && !P.terms.noPEoD && P.readings.mutualReading.isNone then
      return { s with halted := some (.mutualNonPayment d) }
    for p in parties do
      if f.miss p && owes p > 0 then
        -- 5(c)(i): a failure caused by an Illegality is not an Event of Default
        let ill := f.missByIll p && (match s.illegal with | some (q, _) => q == p | none => false)
        if ill then
          -- 5(c)(ii) with an illegality-type ATE (I6)
          let regAte := s.atesOn.any fun i => match P.terms.ates[i]? with
            | some sp => sp.regulatory && sp.affected.contains p | none => false
          if regAte then
            match P.readings.h5cii with
            | none => return { s with halted := some (.hierarchy5cii d) }
            | some .residual => s := { s with illegalityDropped := true }
            | some .exclusive => pure ()
          s := { s with suspendedOwed := upd s.suspendedOwed p (s.suspendedOwed p + owes p) }
        else
          s := { s with overdue := upd s.overdue p (s.overdue p + owes p),
                        missDay := upd s.missDay p (some ((s.missDay p).getD d)) }
      else if owes p > 0 then
        s := { s with paidAfter := s.paidAfter ++ [(d, p, owes p)] }
  -- a notice of failure to pay can follow a failure the same day
  for p in parties do
    if f.notice p && (s.missDay p).isSome && (s.noticeDay p).isNone then
      s := { s with noticeDay := upd s.noticeDay p (some d) }
  -- Events of Default
  let mut cands : List ETD := []
  for p in parties do
    -- 5(a)(i): notice, then one Local Business Day to cure
    if (s.eodSince p).isNone then
      match s.noticeDay p with
      | some n => if d ≥ n + 2 && s.overdue p > 0 then s := { s with eodSince := upd s.eodSince p (some (n + 2)) }
      | none => pure ()
    -- 5(a)(vii)(1), (3), (5), (6): voluntary proceedings
    if f.voluntary p then
      if (s.eodSince p).isNone then s := { s with eodSince := upd s.eodSince p (some d) }
      if P.terms.aet.contains p && aetTriggers 1 then
        cands := cands ++ [⟨d, .eod p, P.trades.map (·.id), true⟩]
    -- 5(a)(vii)(4)(B): a creditor's petition not dismissed within 15 days
    match s.petitionDay p with
    | some t =>
      match creditorPetitionEoDDay t none (s.dismissedDay p) with
      | some e =>
        if e == d then
          if (s.eodSince p).isNone then s := { s with eodSince := upd s.eodSince p (some d) }
          if P.terms.aet.contains p then
            match aetDate 4 none t d with
            | some back => cands := cands ++ [⟨back, .eod p, P.trades.map (·.id), true⟩]
            | none => pure ()
      | none => pure ()
    | none => pure ()
  -- designations
  let mut chosen : List Party := []
  for p in parties do
    let routes := [Route2.eod, .ceum, .illegality] ++ (List.range P.terms.ates.length).map Route2.ate
    for r in routes do
      if f.designate p r then
        if r == .ceum && s.ceumOn.length == 2 then
          s := { s with gaps := s.gaps ++ [.ceumNoDesignator d] }
        match check P s d p r with
        | .ok e =>
          -- a party that serves several valid notices on one day is held to the first, in the
          -- order 6(a), CEUM, Illegality, Additional Termination Events
          if !(chosen.contains p) then
            cands := cands ++ [e]
            chosen := chosen ++ [p]
        | .error why => s := { s with warnings := s.warnings ++ [.rejected d p r why] }
  if !cands.isEmpty then
    match resolve s.etd cands with
    | .error () =>
      let m := (allCands s.etd cands).foldl (fun a e => min a e.day) d
      let bs := ((allCands s.etd cands).filter (·.day == m)).map (·.basis)
      return { s with halted := some (.sameDayConflict d bs.eraseDups) }
    | .ok new =>
      match s.etd, new with
      | some old, some n =>
        if n.day < old.day then s := { s with warnings := s.warnings ++ [.superseded d] }
      | _, _ => pure ()
      match new with
      | some n =>
        if n.auto && n.day < d then s := { s with warnings := s.warnings ++ [.lookBackPayments n.day d] }
      | none => pure ()
      s := { s with etd := new }
  -- report
  let may := parties.flatMap fun p =>
    ([Route2.eod, .ceum, .illegality] ++ (List.range P.terms.ates.length).map Route2.ate).filterMap fun r =>
      match check P s d p r with | .ok _ => some (p, r) | .error _ => none
  let ds : DayState := {
    day := d
    peod := parties.filter (fun p => peodOn s p && !eodOn s p d)
    eod := parties.filter (fun p => eodOn s p d)
    suspended := parties.filter (fun p => suspended P s p d)
    waiting := waitingOn s d
    mayDesignate := may
    etd := s.etd.map (·.day) }
  return { s with days := s.days ++ [ds] }

def factsOn (es : List Dated) (d : Nat) : DayFacts := facts ((es.filter (·.day == d)).map (·.ev))

def runFrom (P : Program) (es : List Dated) : Nat → St
  | 0 => step P {} 0 (factsOn es 0)
  | n + 1 => step P (runFrom P es n) (n + 1) (factsOn es (n + 1))

/-- 6(e) for the final state: Unpaid Amounts owed to each party are the other's arrears and the
amounts 2(a)(iii) or 5(d) held back from it. -/
def bookOf (inp : Inputs) (s : St) (e : ETD) : Book where
  coa := inp.coa
  unpaid := fun p t => if t == e.trades.headD 0 then s.overdue p.other + s.suspendedOwed p.other else 0

def closeOut (_P : Program) (inp : Inputs) (s : St) : Option (ETD × Settlement) :=
  match s.etd with
  | none => none
  | some e => some (e, eta (bookOf inp s e) e.trades e.basis)

def run (P : Program) (inp : Inputs) (es : List Dated) : Report :=
  let s := runFrom P es inp.horizon
  let co := if s.halted.isSome then none else closeOut P inp s
  let settlement := match co with | some (_, st) => st | none => none
  let afterSetOff := match co with
    | some (e, st) =>
      let isCeum := false
      if P.terms.setOff && setOffAvailable e.basis isCeum (e.trades.length == P.trades.length) then
        let x := toA st
        -- A's claim on B (or B's on A) netted against Other Amounts owed by B to A
        some (x + 2 * inp.otherAmounts)
      else none
    | none => none
  { days := s.days, etd := s.etd, settlement, afterSetOff, halted := s.halted, gaps := s.gaps, warnings := s.warnings }

end Program

/-! ## Properties of the compiled program -/

theorem factsOn_congr (l1 l2 : List Dated) (h : ∀ e, e ∈ l1 ↔ e ∈ l2) (d : Nat) :
    Program.factsOn l1 d = Program.factsOn l2 d := by
  unfold Program.factsOn
  apply facts_congr
  intro e
  simp only [List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩; exact ⟨x, ⟨(h x).1 hx, hd⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hd⟩, rfl⟩; exact ⟨x, ⟨(h x).2 hx, hd⟩, rfl⟩

/-- **Determinism up to listing order.** The program's whole report depends only on which dated
events occur, not on the order they are listed in. -/
theorem run_congr (P : Program) (inp : Inputs) (l1 l2 : List Dated) (h : ∀ e, e ∈ l1 ↔ e ∈ l2) :
    P.run inp l1 = P.run inp l2 := by
  have : ∀ n, P.runFrom l1 n = P.runFrom l2 n := by
    intro n
    induction n with
    | zero => simp [Program.runFrom, factsOn_congr l1 l2 h]
    | succ n ih => simp [Program.runFrom, ih, factsOn_congr l1 l2 h]
  simp [Program.run, this]

/-- **The compiled close-out is the base module's 6(e).** -/
theorem closeOut_agrees (P : Program) (inp : Inputs) (s : St) (e : ETD) (h : s.etd = some e) :
    P.closeOut inp s = some (e, eta (Program.bookOf inp s e) e.trades e.basis) := by
  simp [Program.closeOut, h]

/-- **So it is total**: nothing, or one positive payment one way (`eta_total`). -/
theorem closeOut_total (P : Program) (inp : Inputs) (s : St) (e : ETD) (st : Settlement)
    (h : P.closeOut inp s = some (e, st)) :
    st = none ∨ ∃ payer payee x, st = some (payer, payee, x) ∧ payer ≠ payee ∧ x > 0 := by
  unfold Program.closeOut at h
  split at h
  · cases h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    exact eta_total _ _ _

/-! ## Worked runs -/

def swap1 : Trade := ⟨1, [(1, 100, 0), (2, 0, 100), (3, 100, 0), (4, 0, 100), (5, 100, 0), (6, 0, 100)]⟩
def swap2 : Trade := ⟨2, [(1, 0, 70), (3, 0, 70), (5, 0, 70)]⟩

/-- B misses on day 2, notice day 2, no cure: Event of Default from day 4; A designates day 4. -/
def runDefault : Report :=
  (compile {} [swap1, swap2] {}).run { horizon := 6, coa := fun p _ => match p with | .a => 50 | .b => -30 }
    [⟨2, .miss .b false⟩, ⟨2, .notice .b⟩, ⟨4, .designate .a .eod⟩]

theorem runDefault_etd : runDefault.etd.map (·.day) = some 4 ∧ runDefault.halted = none := by decide

/-- Both miss on day 1 (A on swap1, B on swap2; not netted across trades without MTPN). -/
def runMutual (r : Readings) : Report :=
  (compile {} [swap1, swap2] r).run { horizon := 3 } [⟨1, .miss .a false⟩, ⟨1, .miss .b false⟩]

/-- **Mutual non-payment halts unless a reading is given.** -/
theorem mutual_halts : (runMutual {}).halted = some (.mutualNonPayment 1) ∧
    (runMutual { mutualReading := some .startOfDay }).halted = none := by decide

/-- With Multiple Transaction Payment Netting the two obligations net to one, and nothing is circular. -/
theorem mtpn_dissolves_mutual :
    ((compile { mtpn := true } [swap1, swap2] {}).run { horizon := 3 }
      [⟨1, .miss .a false⟩, ⟨1, .miss .b false⟩]).halted = none := by decide

/-- CEUM for both parties: a designation is refused and the gap is recorded. -/
theorem ceum_gap :
    let R := (compile { ceum := [.a, .b] } [swap1] {}).run { horizon := 3 }
      [⟨1, .ceum .a⟩, ⟨1, .ceum .b⟩, ⟨2, .designate .a .ceum⟩]
    R.gaps = [.ceumNoDesignator 2] ∧ R.etd = none := by decide

/-- AET: a creditor petition against B on day 1 that is not dismissed. A designates on day 5 under a
separate failure to pay; on day 17 the AET date (day 1) supersedes it. -/
theorem aet_supersedes :
    let R := (compile { aet := [.b] } [swap1] {}).run { horizon := 18 }
      [⟨1, .petition .b⟩, ⟨2, .miss .b false⟩, ⟨2, .notice .b⟩, ⟨5, .designate .a .eod⟩]
    R.etd.map (·.day) = some 1 ∧ R.warnings.contains (.superseded 17) = true := by decide

end Compiler
end ISDA
end Derivatives
