import Derivatives.ISDA

/-!
# ISDA 2002: a day-by-day timeline, exhaustive search and the designation game

The base module (`ISDA.lean`) treats each provision on its own. This module puts them on one
timeline. Party B is the party that defaults or is affected. Facts give the day on which each
right arises:

* `eodDay`: the first day B's Event of Default exists (after any cure period: see
  `failureToPayEoDDay`), which gives A the 6(a) right;
* `ateDay`: the first day of an Additional Termination Event with **two** Affected Parties,
  which gives *either* party the 6(b)(iv)(1) right;
* `petitionDay`: the day a creditor's petition is presented against B with Automatic Early
  Termination elected for B. If it is not dismissed, the Event of Default exists 16 days later,
  and the AET Early Termination Date relates back to the petition day (`aetDate`).

A party designates by giving notice that takes effect on a day and names that day as the Early
Termination Date (6(a), 6(b)(iv): it may be no earlier than the notice). The first Early
Termination Date to occur terminates the Transactions. Any later one has nothing left to
terminate. Rights are assumed to continue once they arise, since 6(c)(i) makes a validly
designated date effective even if the event has ended by then.

Payments use the base module's 6(e) functions. Because amounts are doubled there, payoffs here are
**doubled** too. Set-off (6(f)) and credit risk are added, so that the race has stakes beyond the
valuation basis. `othBtoA` is what B owes A outside the terminated book (negative if A owes B), and
`recoveryPct` is the share of a net claim on B that A actually collects.
-/

namespace Derivatives
namespace ISDA
namespace Timeline

inductive Route | eod | ate
deriving DecidableEq, Repr

structure Move where
  route : Route
  day : Nat
deriving DecidableEq, Repr

structure Facts where
  eodDay : Option Nat
  ateDay : Option Nat
  petitionDay : Option Nat := none
  coaA : Int          -- A's Close-out Amount for the whole book (positive: A's loss)
  coaB : Int          -- B's Close-out Amount (positive: B's loss)
  unpaidA : Int := 0  -- Unpaid Amounts owing to A
  unpaidB : Int := 0
  othBtoA : Int := 0  -- Other Amounts owed by B to A (for 6(f))
  recoveryPct : Nat := 100
deriving DecidableEq, Repr

def atLeast (start : Option Nat) (d : Nat) : Bool :=
  match start with
  | some s => s ≤ d
  | none => false

/-- Whether party `p` holds the right to designate by route `r` on day `d`. A holds 6(a) once
B's Event of Default exists. Both hold the two-Affected-Party ATE right. B has no 6(a) right,
since B is the Defaulting Party. -/
def hasRight (f : Facts) (p : Party) (m : Move) : Bool :=
  match p, m.route with
  | .a, .eod => atLeast f.eodDay m.day
  | _, .ate => atLeast f.ateDay m.day
  | .b, .eod => false

/-- The AET Early Termination Date, if any: the petition day (Event of Default 16 days later). -/
def aetETD (f : Facts) : Option Nat := f.petitionDay

/-- Outcome of the timeline. -/
inductive Outcome
  | none                      -- no Early Termination Date
  | settled (route : Route) (day : Nat) (bySelf : Bool)  -- bySelf: AET rather than notice
  | conflict (day : Nat)      -- two notices for different routes take effect the same day
deriving DecidableEq, Repr

/-- The valid moves, with the AET date included as an Event of Default termination. -/
def candidates (f : Facts) (mA mB : Option Move) : List (Move × Bool) :=
  let a := match mA with | some m => if hasRight f .a m then [(m, false)] else [] | none => []
  let b := match mB with | some m => if hasRight f .b m then [(m, false)] else [] | none => []
  let aet := match aetETD f with | some d => [({ route := .eod, day := d }, true)] | none => []
  aet ++ a ++ b

def earliest : List (Move × Bool) → Option Nat
  | [] => none
  | (m, _) :: rest => match earliest rest with
    | some d => some (min m.day d)
    | none => some m.day

def outcome (f : Facts) (mA mB : Option Move) : Outcome :=
  let cs := candidates f mA mB
  match earliest cs with
  | none => .none
  | some d =>
    let first := cs.filter (·.1.day == d)
    let routes := (first.map (·.1.route)).eraseDups
    if routes.length > 1 then .conflict d
    else match first with
      | (m, s) :: _ => .settled m.route d (first.any (·.2) || s)
      | [] => .none

/-- A *phantom* designation: valid when made, but superseded by an AET date that relates back
to an earlier day, which no one could know until the petition had gone undismissed for 16 days. -/
def phantom (f : Facts) (mA mB : Option Move) : Bool :=
  match aetETD f with
  | none => false
  | some p =>
    let ms := (match mA with | some m => if hasRight f .a m then [m] else [] | none => []) ++
              (match mB with | some m => if hasRight f .b m then [m] else [] | none => [])
    ms.any (fun m => p < m.day && m.day < p + 16)

/-! ## Payoffs -/

def book1 (f : Facts) : Book where
  coa := fun p _ => match p with | .a => f.coaA | .b => f.coaB
  unpaid := fun p _ => match p with | .a => f.unpaidA | .b => f.unpaidB

/-- Doubled signed Early Termination Amount to A, by route. -/
def etaToA (f : Facts) : Route → Int
  | .eod => toA (eta (book1 f) [0] (.eod .b))
  | .ate => toA (eta (book1 f) [0] .twoAffected)

/-- A collects `recoveryPct` percent of any net claim on B. -/
def collect (f : Facts) (claim : Int) : Int :=
  if claim > 0 then claim * f.recoveryPct / 100 else claim

/-- What A ends up with, doubled. On the Event of Default route A may set off (6(f)), so the
Early Termination Amount and the Other Amounts are netted before credit risk. On the two-Affected-
Party route set-off is unavailable, so each claim stands on its own. -/
def payoffA (f : Facts) (r : Route) : Int :=
  let e := etaToA f r
  let o := 2 * f.othBtoA
  match r with
  | .eod => collect f (e + o)
  | .ate => collect f e + collect f o

/-- A's payoff from an outcome, or `none` when the outcome is a conflict or no termination. -/
def value (f : Facts) : Outcome → Option Int
  | .settled r _ _ => some (payoffA f r)
  | _ => none

/-! ## The game

Each party chooses no designation, or a route and a day up to the horizon `H`. A wants
`payoffA` high; B wants it low. -/

def movesFor (p : Party) (H : Nat) : List (Option Move) :=
  none :: ((List.range (H + 1)).flatMap fun d =>
    (match p with | .a => [Route.eod, .ate] | .b => [Route.ate]).map fun r => some { route := r, day := d })

/-- The value of a pair of moves. A conflict or no termination counts as the *worse* of the two
routes for the side evaluating (pessimistic for whoever is optimizing), so neither side can win
by provoking a conflict. -/
def scoreForA (f : Facts) (mA mB : Option Move) : Int :=
  match outcome f mA mB with
  | .settled r _ _ => payoffA f r
  | _ => min (payoffA f .eod) (payoffA f .ate)

def scoreForB (f : Facts) (mA mB : Option Move) : Int :=
  match outcome f mA mB with
  | .settled r _ _ => payoffA f r
  | _ => max (payoffA f .eod) (payoffA f .ate)

def maxL : List Int → Int
  | [] => 0
  | [x] => x
  | x :: xs => max x (maxL xs)

def minL : List Int → Int
  | [] => 0
  | [x] => x
  | x :: xs => min x (minL xs)

/-- A's guaranteed value: the best A can secure against every move of B. -/
def guaranteeA (f : Facts) (H : Nat) : Int :=
  maxL ((movesFor .a H).map fun mA => minL ((movesFor .b H).map fun mB => scoreForA f mA mB))

/-- B's guaranteed cap: the least B can hold A to against every move of A. -/
def guaranteeB (f : Facts) (H : Nat) : Int :=
  minL ((movesFor .b H).map fun mB => maxL ((movesFor .a H).map fun mA => scoreForB f mA mB))

/-! ## Results on the worked example (I10): A's loss 100, B's gain 60 -/

def ex (eod ate : Option Nat) (recov : Nat := 100) (oth : Int := 0) : Facts :=
  { eodDay := eod, ateDay := ate, coaA := 100, coaB := -60, recoveryPct := recov, othBtoA := oth }

/-- The two routes, doubled: 6(a) gives A 200 (100), the ATE route gives A 160 (80). -/
theorem ex_routes : payoffA (ex none none) .eod = 200 ∧ payoffA (ex none none) .ate = 160 := by decide

/-- **B preempts when the ATE comes first.** If the ATE arises on day 1 and B's Event of
Default on day 3, B can designate under the ATE on day 1. A can do no better than 160. -/
theorem preempt_by_B : guaranteeA (ex (some 3) (some 1)) 4 = 160 ∧ guaranteeB (ex (some 3) (some 1)) 4 = 160 := by
  decide

/-- **A preempts when the Event of Default comes first.** -/
theorem preempt_by_A : guaranteeA (ex (some 1) (some 3)) 4 = 200 ∧ guaranteeB (ex (some 1) (some 3)) 4 = 200 := by
  decide

/-- **A tie on the same day is a genuine conflict.** If both rights arise on day 2 and each party
designates under its preferred route on day 2, the two notices name the same day under different
bases, and nothing in the agreement says which governs. -/
theorem same_day_conflict :
    outcome (ex (some 2) (some 2)) (some ⟨.eod, 2⟩) (some ⟨.ate, 2⟩) = .conflict 2 := by decide

/-- On a tie, neither side can secure its preferred basis: A is guaranteed only the worse route
and B can cap A only at the better one. The gap between them is the value the agreement leaves
unresolved. -/
theorem tie_gap : guaranteeA (ex (some 2) (some 2)) 4 = 160 ∧ guaranteeB (ex (some 2) (some 2)) 4 = 200 := by
  decide

/-- **Credit risk widens the stakes.** If B owes A 50 outside the book and A recovers only 40
percent of net claims on B, the 6(a) route (with set-off) gives A 0.4 × (200 + 100) = 120, while
the ATE route (no set-off) gives 0.4 × 160 + 0.4 × 100 = 104. With A owing B 50 instead, set-off
matters more: 6(a) gives 0.4 × (200 − 100) = 40, and the ATE route gives 0.4 × 160 − 100 = −36. -/
theorem credit_risk_stakes :
    payoffA (ex none none 40 50) .eod = 120 ∧ payoffA (ex none none 40 50) .ate = 104 ∧
    payoffA (ex none none 40 (-50)) .eod = 40 ∧ payoffA (ex none none 40 (-50)) .ate = -36 := by decide

/-- **Phantom designation under AET.** With the petition on day 2, A designates on day 5 for a
separate failure-to-pay Event of Default. The designation is valid when made. But once the
petition goes undismissed (day 18), AET's date relates back to day 2, and A's date terminates
nothing. -/
theorem aet_phantom :
    let f : Facts := { eodDay := some 4, ateDay := none, petitionDay := some 2, coaA := 100, coaB := -60 }
    phantom f (some ⟨.eod, 5⟩) none = true ∧ outcome f (some ⟨.eod, 5⟩) none = .settled .eod 2 true := by
  decide

/-! ## Exhaustive search

`search H` enumerates every fact pattern with `eodDay`, `ateDay`, `petitionDay` ∈ {none, 0 … H}
and every pair of moves, and classifies the outcomes. It is run (not proved) by
`tools/isda_search.lean`. The proved theorems above pin down representative cases. -/

structure Tally where
  patterns : Nat := 0
  profiles : Nat := 0
  conflicts : Nat := 0
  phantoms : Nat := 0
  patternsWithConflict : Nat := 0
  patternsWithPhantom : Nat := 0
  patternsBPreempts : Nat := 0   -- A's guarantee is the ATE basis although A prefers 6(a)
  patternsTieGap : Nat := 0      -- guarantees differ: the game has no determinate value
deriving Repr

def optDays (H : Nat) : List (Option Nat) := none :: (List.range (H + 1)).map some

def search (H : Nat) : Tally := Id.run do
  let mut t : Tally := {}
  for e in optDays H do
    for a in optDays H do
      for p in optDays H do
        let f : Facts := { eodDay := e, ateDay := a, petitionDay := p, coaA := 100, coaB := -60 }
        t := { t with patterns := t.patterns + 1 }
        let mut anyC := false
        let mut anyP := false
        for mA in movesFor .a H do
          for mB in movesFor .b H do
            t := { t with profiles := t.profiles + 1 }
            match outcome f mA mB with
            | .conflict _ => t := { t with conflicts := t.conflicts + 1 }; anyC := true
            | _ => pure ()
            if phantom f mA mB then
              t := { t with phantoms := t.phantoms + 1 }; anyP := true
        let gA := guaranteeA f H
        let gB := guaranteeB f H
        t := { t with patternsWithConflict := t.patternsWithConflict + (if anyC then 1 else 0),
                      patternsWithPhantom := t.patternsWithPhantom + (if anyP then 1 else 0),
                      patternsBPreempts := t.patternsBPreempts + (if gA == 160 && gB == 160 && e.isSome then 1 else 0),
                      patternsTieGap := t.patternsTieGap + (if gA != gB then 1 else 0) }
  return t

/-! ## Characterization

The earliest day on which an Event-of-Default termination is possible is the earlier of `eodDay`
(A's 6(a) right) and `petitionDay` (AET, relating back). The game's value is A's basis (200) when
that day comes strictly before the ATE, and the ATE basis (160) when the ATE comes strictly first.
When they fall on the same day the game has no determinate value: each side can force only a
conflict. -/

def minOpt : Option Nat → Option Nat → Option Nat
  | some x, some y => some (min x y)
  | some x, none => some x
  | none, y => y

/-- The predicted (guaranteeA, guaranteeB) for the worked example. -/
def predicted (f : Facts) : Int × Int :=
  match minOpt f.eodDay f.petitionDay, f.ateDay with
  | none, none => (160, 200)          -- no right at all: no termination (scored pessimistically)
  | some _, none => (200, 200)
  | none, some _ => (160, 160)
  | some e, some a => if e < a then (200, 200) else if a < e then (160, 160) else (160, 200)

def ex3 (e a p : Option Nat) : Facts := { eodDay := e, ateDay := a, petitionDay := p, coaA := 100, coaB := -60 }

/-- **Exhaustive over a 4-day horizon (proved).** For every timing of the Event of Default, the
ATE and an AET petition in days 0–3, and every strategy of both parties, the game's guaranteed
values are exactly `predicted`. Whoever's right arises first fixes the basis. AET's
relation-back counts as an Event-of-Default right on the petition day, so it defeats a
designation B made under the ATE in the meantime. A same-day tie leaves the outcome
undetermined. -/
theorem characterization_H3 :
    (optDays 3).all (fun e => (optDays 3).all (fun a => (optDays 3).all (fun p =>
      (guaranteeA (ex3 e a p) 3, guaranteeB (ex3 e a p) 3) == predicted (ex3 e a p)))) = true := by
  decide +kernel

end Timeline
end ISDA
end Derivatives
