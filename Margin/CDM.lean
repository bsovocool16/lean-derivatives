import Margin.Schedule
/-!
# ISDA Common Domain Model: standardized schedule, checked against the rule text

Transcribed from FINOS `common-domain-model`, `rosetta-source/src/main/rosetta/margin-schedule-func.rosetta`
(commit b14dde5, 25 Nov 2026), functions `GetStandardizedScheduleMarginRate` and
`GetNetInitialMarginFromExposure`, and `margin-schedule-enum.rosetta`. CDM is published under the
Community Specification License 1.0; the logic is restated here, not copied.

CDM durations are `number` years from effective date to termination date (for swaptions, time to
expiry plus underlying tenor). The model takes days, with CDM's comparisons `<= 2`, `> 2 and <= 5`,
`> 5` on years.
-/

namespace Margin.CDM
open Margin.Schedule

/-- `StandardizedScheduleAssetClassEnum`: five classes. The rule's "Other" (15%) row has no
counterpart, and cross-currency swaps have no class of their own. -/
inductive CdmClass | interestRates | credit | foreignExchange | equity | commodity
  deriving DecidableEq, Repr

/-- `GetStandardizedScheduleMarginRate`. Endpoints go to the lower band: exactly 2 years is 1%,
exactly 5 years is 2%. -/
def cdmRate : CdmClass → Nat → Nat
  | .interestRates, d => if d ≤ 2 * Y then 1 else if d ≤ 5 * Y then 2 else 4
  | .credit, d => if d ≤ 2 * Y then 2 else if d ≤ 5 * Y then 5 else 10
  | .foreignExchange, _ => 6
  | .equity, _ => 15
  | .commodity, _ => 15

def toRule : CdmClass → AssetClass
  | .interestRates => .ir
  | .credit => .credit
  | .foreignExchange => .fx
  | .equity => .equity
  | .commodity => .commodity

/-- Soundness: whatever CDM returns is a rate the rule text allows for that class and duration.
At the endpoints CDM has picked one of the two the text allows. -/
theorem cdmRate_sound (c : CdmClass) (d : Nat) : cdmRate c d ∈ rates (toRule c) d := by
  cases c <;> simp only [cdmRate, toRule, rates, rates.banded] <;> (repeat' split) <;> simp <;> omega

/-- CDM is the lower of the two rates at both endpoints. -/
theorem cdm_lower_at_endpoints :
    cdmRate .interestRates (2 * Y) = 1 ∧ cdmRate .interestRates (5 * Y) = 2 ∧
    cdmRate .credit (2 * Y) = 2 ∧ cdmRate .credit (5 * Y) = 5 := by decide

/-- `GetNetInitialMarginFromExposure`: net RC is the signed sum, gross RC the sum of positive MtMs,
NGR = net / gross with no guard for gross = 0 (the rule's "set NGR to 1.0" is missing). `none` stands
for the division by zero. The result is unrounded; we return the numerator over 10 × gross. -/
def cdmNetIM (p : List Trade) : Option Int :=
  if grossRC p = 0 then none else some (imNum .signed p / (10 * grossRC p))

/-- CDM's post-condition `NonNegativeNetInitialMargin`. -/
def postcondition (p : List Trade) : Bool :=
  match cdmNetIM p with
  | some v => decide (0 ≤ v)
  | none => true

/-- When gross RC is positive, CDM computes the signed reading of the rule. -/
theorem cdm_is_signed (p : List Trade) (h : grossRC p ≠ 0) : cdmNetIM p = some (im .signed p) := by
  simp [cdmNetIM, im, h]

/-- When every trade is at or below zero to the entity, CDM divides by zero, where the rule says
Gross IM. -/
theorem cdm_undefined_gross_zero : cdmNetIM flat = none ∧ im .signed flat = 80000000 := by decide

/-- On the `plusOne` portfolio from `Schedule`, CDM's formula is negative and its own post-condition
fails. -/
theorem cdm_postcondition_fails : postcondition plusOne = false := by decide

/-- A smaller, everyday case: two $10m-notional 5y+ swaps (Gross IM $400k each), one $100k in the
money to the entity and one $300k out of the money. The signed formula gives −$640k; the floored reading gives $320k. -/
def everyday : List Trade := [⟨400000, 100000⟩, ⟨400000, -300000⟩]

theorem everyday_negative : cdmNetIM everyday = some (-640000) ∧ im .floored everyday = 320000 := by
  decide

/-- The post-condition fails exactly when net RC is below −2/3 of gross RC (and Gross IM is positive):
4·G·g + 6·G·n < 0 ⟺ n < −(2/3)·g. Stated for one concrete boundary pair. -/
theorem threshold_two_thirds :
    cdmNetIM [⟨300, 300⟩, ⟨300, -500⟩] = some 0 ∧ cdmNetIM [⟨300, 300⟩, ⟨300, -501⟩] = some (-2) := by
  decide

end Margin.CDM
