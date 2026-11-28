import Derivatives.ISDAExplore

/-!
# An independent specification of the ISDA default and termination core

This file is written separately from the compiler (`ISDACompiler.lean`, `ISDAExplore.lean`) and from
the clause-level model (`ISDA.lean`). It shares the input *data types* (events, terms, trades,
parties, bases) so that the two can be compared on the same histories, but no functions.

**Style.** Each clause is a predicate on a *world*. A world assigns to every day whether each party's
payment obligation is due, together with an interpretation of the two phrases whose meaning the
text leaves open. The permitted outcomes for a history are those of every world that satisfies all
the clause predicates, found by generate-and-test day by day. Nothing here lists ambiguities.
Wherever the text admits more than one world, the spec keeps them all.

Clauses, in paraphrase (section references only; the agreement's text is copyrighted and kept out
of git):

* **2(a)(iii)**: a party need not pay while the other party has an Event of Default or Potential
  Event of Default that is still continuing, or once an Early Termination Date has occurred or
  been designated (paraphrase; see 2(a)(iii)(1)–(2)).
  *Open phrase:* "has occurred" — whether a failure on the same day counts (`sameDay`).
* **2(c)**: same-day amounts on one Transaction are netted, whether or not the 2(a)(iii) conditions
  are met; the condition then applies to the net obligation (*Lomas*, CA 2012).
* **5(a)(i)**: a failure to pay when due becomes an Event of Default if it is not remedied by the
  end of the Local Business Day after notice. It continues until remedied.
* **5(c)(i)**: a failure caused by an Illegality is not an Event of Default.
* **5(c)(ii)**: an event that would be an Illegality but is also another Termination Event is
  treated as that Termination Event, "except in circumstances contemplated by clause (i)".
  *Open phrase:* the scope of that exception (`wholeCircumstance`).
* **5(d)**: during a Waiting Period, payments on affected Transactions are deferred.
* **6(a)**: the Non-defaulting Party may designate while an Event of Default is continuing.
* **6(b)(iv)**: after an Additional Termination Event or a Credit Event Upon Merger, the
  Non-affected Party may designate where there is one Affected Party, and either Affected Party may
  designate where an Additional Termination Event has two. After an Illegality, either party may
  designate once the Waiting Period has expired.
* **6(c)**: a designated date is effective, and no further payments are required after it.
* **6(e)**: the one-sided and two-sided payment formulas, with Unpaid Amounts.

Not covered: Automatic Early Termination and bankruptcy (their 15-day windows exceed the search
bound), Multiple Transaction Payment Netting, 2(a)(iii) time limits, and set-off.
-/

namespace Derivatives
namespace ISDA
namespace Spec

open Compiler (Trade AteSpec Terms Route2 Ev Dated)

/-! ## Reading the history -/

def occurs (es : List Dated) (d : Nat) (e : Ev) : Bool := es.any fun x => x.day == d && x.ev == e

def missed (es : List Dated) (p : Party) (d : Nat) : Bool := occurs es d (.miss p false) || occurs es d (.miss p true)

def missedByIll (es : List Dated) (p : Party) (d : Nat) : Bool := occurs es d (.miss p true)

def curedOn (es : List Dated) (p : Party) (d : Nat) : Bool := occurs es d (.cure p)

def noticeOn (es : List Dated) (p : Party) (d : Nat) : Bool := occurs es d (.notice p)

/-- The day an Illegality affecting `p` first occurs, if any. -/
def illegalityStart (es : List Dated) (p : Party) : Option Nat :=
  (es.filter fun x => match x.ev with | .illegality q _ => q == p | _ => false).foldl
    (fun acc x => match acc with | some a => some (min a x.day) | none => some x.day) none

def ateSince (es : List Dated) (i : Nat) : Option Nat :=
  (es.filter fun x => x.ev == .ate i).foldl
    (fun acc x => match acc with | some a => some (min a x.day) | none => some x.day) none

def ceumSince (es : List Dated) (p : Party) : Option Nat :=
  (es.filter fun x => x.ev == .ceum p).foldl
    (fun acc x => match acc with | some a => some (min a x.day) | none => some x.day) none

def before (o : Option Nat) (d : Nat) : Bool := match o with | some x => x ≤ d | none => false

/-! ## Worlds -/

structure World where
  dues : List (Bool × Bool) := []      -- day by day: is A's obligation due, is B's
  sameDay : Bool                        -- "has occurred" includes a failure earlier the same day
  wholeCircumstance : Bool              -- 5(c)(ii) exception covers the whole circumstance
  etd : Option (Nat × Basis) := none
deriving DecidableEq, Repr

def World.due (w : World) (p : Party) (d : Nat) : Bool :=
  match w.dues[d]? with
  | some (a, b) => match p with | .a => a | .b => b
  | none => false

structure H where
  terms : Terms
  trades : List Trade
  es : List Dated
  horizon : Nat
  coa : Party → Int                     -- Close-out Amount per Transaction, by Determining Party

/-! ## Clause predicates -/

/-- 6(c)(ii): no payment is required on a day after the Early Termination Date. -/
def live (w : World) (d : Nat) : Bool := match w.etd with | some (e, _) => d ≤ e | none => true

/-- 5(d): the Waiting Period runs for three Local Business Days after the Illegality; payments on the
affected Transactions fall due again on the day after. -/
def deferredBy5d (h : H) (tr : Trade) (d : Nat) : Bool :=
  [Party.a, .b].any fun p => match illegalityStart h.es p with
    | some s => s ≤ d && d ≤ s + 3 &&
        h.es.any (fun x => match x.ev with | .illegality q ts => q == p && ts.contains tr.id | _ => false)
    | none => false

/-- 2(a)(i) and 2(c): what `p` must pay on day `d`, given which obligations are due. -/
def payable (h : H) (w : World) (p : Party) (d : Nat) : Int :=
  if !live w d then 0 else
  h.trades.foldl (fun acc tr =>
    if deferredBy5d h tr d then acc else
    tr.flows.foldl (fun acc2 (day, ya, yb) =>
      if day != d then acc2 else
      -- 2(c): amounts "otherwise payable" are netted whether or not the conditions are met; the
      -- condition then governs the net obligation (Lomas v JFB Firth Rixson, CA 2012)
      let net := match p with | .a => max 0 (ya - yb) | .b => max 0 (yb - ya)
      acc2 + (if w.due p d then net else 0)) acc) 0

/-- What `p` would have had to pay on day `d` had its own obligation been due (for Unpaid Amounts). -/
def payableIfDue (h : H) (w : World) (p : Party) (d : Nat) : Int :=
  if !live w d then 0 else
  h.trades.foldl (fun acc tr =>
    tr.flows.foldl (fun acc2 (day, ya, yb) =>
      if day != d then acc2 else
      acc2 + (match p with | .a => max 0 (ya - yb) | .b => max 0 (yb - ya))) acc) 0

/-- 5(c)(i): the failure is caused by an Illegality affecting `p`. -/
def causedByIllegality (h : H) (p : Party) (d : Nat) : Bool :=
  missedByIll h.es p d && before (illegalityStart h.es p) d

/-- A failure to pay when due (5(a)(i)), other than one 5(c)(i) excludes. -/
def failure (h : H) (w : World) (p : Party) (d : Nat) : Bool :=
  missed h.es p d && w.due p d && payable h w p d > 0 && !causedByIllegality h p d

/-- The failure on day `f` is still unremedied at the end of day `t` (a cure on a later day pays it). -/
def unremedied (h : H) (p : Party) (f t : Nat) : Bool :=
  !((List.range (t + 1)).any fun c => f < c && c ≤ t && curedOn h.es p c)

/-- 5(a)(i): an Event of Default with respect to `p` has occurred and is continuing on day `d`. -/
def eventOfDefault (h : H) (w : World) (p : Party) (d : Nat) : Bool :=
  (List.range (d + 1)).any fun n =>
    noticeOn h.es p n && n + 2 ≤ d &&
    (List.range (n + 1)).any fun f => failure h w p f && unremedied h p f (n + 1) && unremedied h p f d

/-- A Potential Event of Default with respect to `p` that has occurred by day `d`: an unremedied
failure, earlier on day `d` included or not according to the world's reading of "has occurred". -/
def potentialDefault (h : H) (w : World) (p : Party) (d : Nat) : Bool :=
  (List.range (d + 1)).any fun f =>
    (f < d || (w.sameDay && f == d)) && failure h w p f && unremedied h p f d

/-- 2(a)(iii): the condition precedent to `p`'s obligation on day `d`. -/
def conditionHolds (h : H) (w : World) (p : Party) (d : Nat) : Bool :=
  let q := p.other
  !(eventOfDefault h w q d || (!h.terms.noPEoD && potentialDefault h w q d)) &&
  (match w.etd with | some (e, _) => d ≤ e | none => true)

/-- The world is consistent on day `d`: each party's obligation is due exactly when the condition
holds. -/
def consistentOn (h : H) (w : World) (d : Nat) : Bool :=
  w.due .a d == conditionHolds h w .a d && w.due .b d == conditionHolds h w .b d

/-- 5(c)(ii): whether the Illegality affecting `p` is treated as the Additional Termination Event it
also constitutes. The exception for "circumstances contemplated by clause (i)" applies only when a
failure caused by the Illegality has occurred. The world's reading decides whether it then
protects the Illegality as a whole. -/
def illegalityDisplaced (h : H) (w : World) (p : Party) (d : Nat) : Bool :=
  let alsoAte := (List.range h.terms.ates.length).any fun i =>
    before (ateSince h.es i) d &&
    (match h.terms.ates[i]? with | some sp => sp.regulatory && sp.affected.contains p | none => false)
  -- clause (i) needs an actual failure: a payment that was due and not made (a payment deferred
  -- under 5(d) cannot fail)
  let clauseI := (List.range (d + 1)).any fun f =>
    missed h.es p f && causedByIllegality h p f && w.due p f && payable h w p f > 0
  alsoAte && !(clauseI && w.wholeCircumstance)

/-- 6(a) and 6(b)(iv): the basis on which `p` may designate day `d` by route `r`, if it may. -/
def mayDesignate (h : H) (w : World) (p : Party) (d : Nat) (r : Route2) : Option Basis :=
  match r with
  | .eod => if eventOfDefault h w p.other d then some (.eod p.other) else none
  | .ate i =>
    match h.terms.ates[i]? with
    | none => none
    | some sp =>
      if !before (ateSince h.es i) d then none
      else match sp.affected with
        | [x] => if p != x then some (.oneAffected x) else none
        | [x, y] => if x != y && (p == x || p == y) then some .twoAffected else none
        | _ => none
  | .ceum =>
    let affected := [Party.a, .b].filter fun x => h.terms.ceum.contains x && before (ceumSince h.es x) d
    match affected with
    | [x] => if p != x then some (.oneAffected x) else none
    | _ => none
  | .illegality =>
    let affected := [Party.a, .b].filter fun x =>
      match illegalityStart h.es x with
      | some s => s + 4 ≤ d && !illegalityDisplaced h w x d
      | none => false
    match affected with
    | [x] => some (.oneAffected x)
    | _ => none

def routes (h : H) : List Route2 := [.eod, .ceum, .illegality] ++ (List.range h.terms.ates.length).map Route2.ate

/-- Every basis on which a notice served on day `d` validly designates `d`. -/
def validNotices (h : H) (w : World) (d : Nat) : List Basis :=
  ([Party.a, .b].flatMap fun p => (routes h).filterMap fun r =>
    if occurs h.es d (.designate p r) then mayDesignate h w p d r else none).eraseDups

/-! ## 6(e) -/

/-- Unpaid Amounts owed to `q` at the Early Termination Date `e`: the other party's unremedied
failures, and what it would have paid but for 2(a)(iii), 5(c)(i) or 5(d). -/
def unpaidTo (h : H) (w : World) (q : Party) (e : Nat) : Int :=
  let p := q.other
  (List.range (e + 1)).foldl (fun acc d =>
    let failed := if failure h w p d && unremedied h p d e then payable h w p d else 0
    let suspended := if !w.due p d then payableIfDue h w p d else 0
    let excused := if missed h.es p d && w.due p d && causedByIllegality h p d then payable h w p d else 0
    -- 5(d) defers the payments that would otherwise be required, which 2(c) has already netted
    let deferred := h.trades.foldl (fun a tr => if deferredBy5d h tr d && live w d then
        a + tr.flows.foldl (fun b (day, ya, yb) => if day == d then b + (match p with | .a => max 0 (ya - yb) | .b => max 0 (yb - ya)) else b) 0
      else a) 0
    acc + failed + suspended + excused + deferred) 0

/-- The 6(e) amount, signed towards A and doubled (as in `ISDA.lean`), computed afresh. -/
def closeOut (h : H) (w : World) : Int :=
  match w.etd with
  | none => 0
  | some (e, basis) =>
    let n := h.trades.length
    let total (p : Party) := (n : Int) * h.coa p
    let uA := unpaidTo h w .a e
    let uB := unpaidTo h w .b e
    match basis with
    | .eod dp =>
      let nd := dp.other
      let x := 2 * (total nd + (if nd == .a then uA else uB) - (if nd == .a then uB else uA))
      if nd == .a then x else -x
    | .oneAffected ap =>
      let na := ap.other
      let x := 2 * (total na + (if na == .a then uA else uB) - (if na == .a then uB else uA))
      if na == .a then x else -x
    | .twoAffected => (total .a - total .b) + 2 * (uA - uB)

/-! ## The permitted outcomes -/

abbrev SOutcome := Option (Nat × Basis) × Int

def extendDay (h : H) (w : World) (d : Nat) : List World :=
  let cands := [(true, true), (true, false), (false, true), (false, false)].map fun c => { w with dues := w.dues ++ [c] }
  let ok := cands.filter fun w' => consistentOn h w' d
  ok.flatMap fun w' =>
    match w'.etd with
    | some _ => [w']
    | none =>
      match validNotices h w' d with
      | [] => [w']
      | bs => bs.map fun b => { w' with etd := some (d, b) }

def worlds (h : H) : List World := Id.run do
  let readingsSame := if h.terms.noPEoD then [false] else [false, true]
  let mut ws : List World := readingsSame.flatMap fun s => [true, false].map fun c => ({ sameDay := s, wholeCircumstance := c } : World)
  for d in List.range (h.horizon + 1) do
    ws := ws.flatMap fun w => extendDay h w d
  return ws

def permitted (h : H) : List SOutcome :=
  ((worlds h).map fun w => (w.etd, closeOut h w)).eraseDups

end Spec

/-! ## Comparing the spec with the compiler -/

namespace SpecCompare
open Compiler

def toSpec (t : Terms) (trades : List Trade) (inp : Inputs) (es : List Dated) : Spec.H :=
  { terms := t, trades, es, horizon := inp.horizon, coa := fun p => inp.coa p 0 }

def toA' : Settlement → Int
  | some (_, .a, x) => x
  | some (_, .b, x) => -x
  | none => 0

def compilerOutcomes (t : Terms) (trades : List Trade) (inp : Inputs) (es : List Dated) : List Spec.SOutcome :=
  let P : Prog := ⟨t, trades, {}⟩
  ((P.outcomes inp es).map fun (e, st) => (e.map fun x => (x.day, x.basis), toA' st)).eraseDups

def sameSet (xs ys : List Spec.SOutcome) : Bool := xs.all (ys.contains ·) && ys.all (xs.contains ·)

structure Diff where
  es : List Dated
  spec : List Spec.SOutcome
  compiler : List Spec.SOutcome
deriving Repr

def compare (t : Terms) (trades : List Trade) (inp : Inputs) (hs : List (List Dated)) : Nat × List Diff := Id.run do
  let mut n := 0
  let mut diffs : List Diff := []
  for es in hs do
    n := n + 1
    let s := Spec.permitted (toSpec t trades inp es)
    let c := compilerOutcomes t trades inp es
    if !sameSet s c then diffs := diffs ++ [⟨es, s, c⟩]
  return (n, diffs)

end SpecCompare
end ISDA
end Derivatives
