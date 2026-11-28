/-!
# Basic vocabulary

Dates, money, positions and the scenario a single taxpayer-year is described by.
Money is integer cents (`Int`). Dates are day numbers (`Int`, days since 1970-01-01)
in the proleptic Gregorian calendar.
-/

namespace Derivatives

/-- Integer cents. -/
abbrev Cents := Int

/-- A day number: days since 1970-01-01. -/
abbrev Day := Int

/-- Gregorian leap year. -/
def isLeap (y : Int) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

/-- Days in month `m` (1–12) of year `y`. -/
def monthLen (y : Int) (m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Int number of a civil date (H. Hinnant's `days_from_civil`; `Int./` is floor division). -/
def daysFromCivil (y : Int) (m d : Nat) : Int :=
  let y' : Int := if m ≤ 2 then y - 1 else y
  let era : Int := y' / 400
  let yoe : Int := y' - era * 400
  let mp : Int := if m > 2 then (m : Int) - 3 else (m : Int) + 9
  let doy : Int := (153 * mp + 2) / 5 + (d : Int) - 1
  let doe : Int := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe - 719468

/-- Civil date `(y, m, d)` of a day number (`civil_from_days`). -/
def civilFromDays (z0 : Int) : Int × Nat × Nat :=
  let z := z0 + 719468
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let y := yoe + era * 400
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  ((if m ≤ 2 then y + 1 else y), m.toNat, d.toNat)

/-- Add `n` calendar months, clamping the day to the month's length. -/
def addMonths (t : Int) (n : Int) : Int :=
  let (y, m, d) := civilFromDays t
  let total : Int := y * 12 + ((m : Int) - 1) + n
  let y2 := total / 12
  let m2 := (total % 12).toNat + 1
  daysFromCivil y2 m2 (min d (monthLen y2 m2))

def showDate (t : Int) : String :=
  let (y, m, d) := civilFromDays t
  let p2 (n : Nat) : String := if n < 10 then s!"0{n}" else s!"{n}"
  s!"{y}-{p2 m}-{p2 d}"

/-- Parse `"YYYY-MM-DD"`. -/
def parseDate (s : String) : Option Int := do
  let parts := s.splitOn "-"
  match parts with
  | [ys, ms, ds] =>
    let y ← ys.toInt?
    let m ← ms.toNat?
    let d ← ds.toNat?
    if 1 ≤ m ∧ m ≤ 12 ∧ 1 ≤ d ∧ d ≤ monthLen y m then some (daysFromCivil y m d) else none
  | _ => none

/-- First and last day of calendar year `y`. -/
def yearStart (y : Int) : Int := daysFromCivil y 1 1
def yearEnd (y : Int) : Int := daysFromCivil y 12 31

/-! ## Position vocabulary -/

inductive Kind where
  | stock | shortStock | equityOption | nonequityOption | dealerEquityOption
  | rfc | fcc | forward | npc | debt
deriving Repr, BEq, DecidableEq, Inhabited

inductive Side where
  | long | short
deriving Repr, BEq, DecidableEq, Inhabited

inductive OptType where
  | call | put
deriving Repr, BEq, DecidableEq, Inhabited

/-- Mixed-straddle elections: §1256(d), §1092(b)(2)(A)(i)(I) identified mixed straddle
(§1.1092(b)-3T), §1092(b)(2)(A)(i)(II) mixed straddle account (§1.1092(b)-4T). -/
inductive MSElection where
  | none | e1256d | identified | account
deriving Repr, BEq, DecidableEq, Inhabited

/-- Character of gain or loss. `sixtyForty` is §1256(a)(3) treatment, split only when reported. -/
inductive Character where
  | ordinary | shortTerm | longTerm | sixtyForty
deriving Repr, BEq, DecidableEq, Inhabited

def Character.toString : Character → String
  | .ordinary => "ordinary" | .shortTerm => "short_term" | .longTerm => "long_term" | .sixtyForty => "60/40"

structure Mark where
  date : Int
  fmv : Int
deriving Repr, Inhabited

/-- §1.446-3 payment kinds; `loan` is an amount §1.446-3(h)(4)(i) treats as lent or borrowed. -/
inductive PayKind where
  | periodic | nonperiodic | termination | loan
deriving Repr, BEq, DecidableEq, Inhabited

/-- A slice of a nonperiodic payment allocated to a period. -/
structure Alloc where
  periodStart : Int
  periodEnd : Int
  amount : Int
deriving Repr, Inhabited

/-- §1.446-3(f) allocation method for a nonperiodic payment:
* `allocation` — an explicit schedule (general rules (f)(2)(ii) and (iv): forward prices or
  option prices; the schedule is an input);
* `level_payment` — (f)(2)(iii)(A) / (v)(A): an upfront payment repaid in level payments at `rate`;
* `installments` — the payment treated as a loan repaid in given installments at `rate`
  (the (f)(4) Example 7 application of the general rule);
* `deferred` — (f)(2)(iii)(B) / (v)(B): a payment made after the start is a deemed upfront
  payment (its present value) plus a loan whose time value is recognized with it. -/
inductive NpMethod where
  | allocation | levelPayment | installments | deferred
deriving Repr, BEq, DecidableEq, Inhabited

structure Payment where
  date : Int
  amount : Int
  kind : PayKind
  periodStart : Option Int := none
  periodEnd : Option Int := none
  /-- `actual` (actual days) or `30/360` -/
  dayCount : String := "actual"
  /-- §1.446-3(e)(2)(ii): amount presumed at the end of the prior year for a payment set in arrears -/
  priorEstimate : Option Int := none
  method : NpMethod := .allocation
  rate : Option Rat := none
  allocation : List Alloc := []
  /-- periods for level-payment amortization, or installments for `installments` -/
  periods : List Alloc := []
deriving Repr, Inhabited

structure NpcTerms where
  termStart : Int
  termEnd : Int
  payments : List Payment
  /-- §1.446-3(g)(2): risk reduced by other contracts (alternative methods unavailable) -/
  hedged : Bool := false
  /-- §1.446-3(c)(4)(iii) dealer in notional principal contracts -/
  dealer : Bool := false
deriving Repr, Inhabited

structure Position where
  id : String
  kind : Kind
  underlying : String
  side : Side
  optType : Option OptType := none
  strike : Option Int := none
  expiry : Option Int := none
  listed : Bool := false
  qty : Int := 1
  openDate : Int
  closeDate : Option Int := none
  basis : Int := 0
  amountRealized : Option Int := none
  fmvYearEnd : Option Int := none
  delta : Option Rat := none
  identifiedHedge : Bool := false
  election : MSElection := .none
  marks : List Mark := []
  washRepl : Option Bool := none
  applicableStockPrice : Option Int := none
  availableStrikes : List Int := []
  carryingCharges : Int := 0
  incomeOffsets : Int := 0
  securitiesFutures : Bool := false
  capitalAsset : Option Bool := none
  npc : Option NpcTerms := none
  complexContract : Bool := false
deriving Repr, Inhabited

inductive TaxpayerKind where
  | individual | corporation
deriving Repr, BEq, DecidableEq, Inhabited

structure Taxpayer where
  kind : TaxpayerKind := .individual
  dealerInSecurities : Bool := false
  usPerson : Bool := true
  optionsDealer : Option Bool := none
deriving Repr, Inhabited

def Taxpayer.isOptionsDealer (t : Taxpayer) : Bool := t.optionsDealer.getD t.dealerInSecurities

structure DeferredLoss where
  positionId : String
  amount : Int          -- a positive number: the loss amount
  character : Character
  rule : String := "1092a"
deriving Repr, Inhabited

structure Dividend where
  underlying : String
  exDate : Int
  perShare : Int
deriving Repr, Inhabited

structure MsaInfo where
  account : String
  carryingCharges : Int
deriving Repr, Inhabited

structure Scenario where
  year : Int
  taxpayer : Taxpayer
  positions : List Position
  straddles : List (List String) := []
  identifiedStraddles : List (List String) := []
  deferredIn : List DeferredLoss := []
  priorMtm : List (String × Int) := []
  dividends : List Dividend := []
  combinations : List (List String) := []
  msaInfo : List MsaInfo := []
  /-- §1.1092(c)-1(b)(2) open question: test §1092(c)(4)(D)(iii)–(iv)'s $25 / $150 thresholds on
  the unadjusted applicable stock price (default: the adjusted price). -/
  qccThresholdUnadjusted : Bool := false
  /-- Differential-testing convention (`options.declared_groups_offset`): treat positions declared
  in a common `straddles` group as offsetting whatever their direction (the declaration then stands
  for the §1092(c)(2)(A) substantial-diminution finding). Default false: offsetting also requires
  opposite exposure. -/
  declaredGroupsOffset : Bool := false
  /-- `options.loss_deferral = "pooled"`: the legacy pooled §1.1092(b)-1T(a)(2) allocation
  (`deferPooled`). Default `"flow"` (`maxFlowPhased`). -/
  pooledDeferral : Bool := false
deriving Repr, Inhabited

/-! ## Gain arithmetic -/

/-- Gain on a position valued at `v`: long positions gain `v - basis`; short positions
(premium/proceeds received as `basis`) gain `basis - v`. -/
def Position.gainAt (p : Position) (v : Int) : Int :=
  match p.side with
  | .long => v - p.basis
  | .short => p.basis - v

/-- Economic exposure direction to the underlying: +1 long, -1 short. Long puts and written
calls are short exposure (the basis of "offsetting", §1092(c)(2)(A): substantial diminution
of risk of loss). -/
def Position.direction (p : Position) : Int :=
  let s : Int := if p.side == .long then 1 else -1
  match p.kind, p.optType with
  | .shortStock, _ => -1
  | _, some .put => -s
  | _, _ => s

/-- A split of recognized amounts by character. -/
structure Split where
  ordinary : Int := 0
  shortTerm : Int := 0
  longTerm : Int := 0
deriving Repr, Inhabited, BEq, DecidableEq

instance : Add Split := ⟨fun a b => ⟨a.ordinary + b.ordinary, a.shortTerm + b.shortTerm, a.longTerm + b.longTerm⟩⟩

def Split.total (s : Split) : Int := s.ordinary + s.shortTerm + s.longTerm

/-- Sixty percent of `x`, rounded toward zero (so the split is symmetric in sign). -/
def sixtyPct (x : Int) : Int := if x ≥ 0 then x * 3 / 5 else -((-x) * 3 / 5)

/-- §1256(a)(3): 60 percent long-term, 40 percent short-term. The short-term part is the
remainder, so the parts always sum to `x`. -/
def split6040 (x : Int) : Split := { longTerm := sixtyPct x, shortTerm := x - sixtyPct x }

/-- Report an amount of a given character as a `Split`. -/
def Character.split (c : Character) (x : Int) : Split :=
  match c with
  | .ordinary => { ordinary := x }
  | .shortTerm => { shortTerm := x }
  | .longTerm => { longTerm := x }
  | .sixtyForty => split6040 x

/-- A recognized or deferred amount with its character. -/
structure Chunk where
  amount : Int
  character : Character
deriving Repr, Inhabited, BEq

def chunksSplit (cs : List Chunk) : Split := cs.foldl (fun acc c => acc + c.character.split c.amount) {}
def chunksTotal : List Chunk → Int
  | [] => 0
  | c :: cs => c.amount + chunksTotal cs

end Derivatives
