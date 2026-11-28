/-!
# Standardized initial margin schedule

Sources (identical wording in all six rules, checked by text diff):
* 17 CFR 23.154(c) (CFTC);
* Appendix A to 12 CFR part 45 (OCC), subpart A of part 237 (Fed), subpart A of part 349 (FDIC),
  part 624 (FCA), part 1221 (FHFA).

Two parts: Table A (a rate per asset class and "duration" band) and the net-to-gross (NGR) formula
  IM = 0.4 × Gross IM + 0.6 × NGR × Gross IM,   NGR = net current replacement cost / gross current replacement cost,
with NGR := 1.0 when gross replacement cost is zero.

Money is integer dollars. Durations are integer days, a year being 365 days. The rules never define
"duration"; the model takes it as an input (see `CDM.lean` for the reading CDM chose).
-/

namespace Margin.Schedule

inductive AssetClass
  | credit | commodity | equity | fx | ccs | ir | other
  deriving DecidableEq, Repr

/-- One year, in days. -/
abbrev Y : Nat := 365

/-- Table A read literally. The bands "0-2 year", "2-5 year" and "5+ year" are written as closed
ranges; nothing in the text says which band owns an endpoint, so a duration of exactly 2 or 5 years
falls in two bands. Returns every rate the text supports. -/
def rates : AssetClass → Nat → List Nat
  | .commodity, _ => [15]
  | .equity, _ => [15]
  | .fx, _ => [6]
  | .other, _ => [15]
  | .credit, d => banded d 2 5 10
  | .ccs, d => banded d 1 2 4
  | .ir, d => banded d 1 2 4
where
  banded (d r1 r2 r3 : Nat) : List Nat :=
    (if d ≤ 2 * Y then [r1] else []) ++
    (if 2 * Y ≤ d ∧ d ≤ 5 * Y then [r2] else []) ++
    (if 5 * Y ≤ d then [r3] else [])

/-- Totality: every asset class and duration gets at least one rate. -/
theorem rates_total (c : AssetClass) (d : Nat) : rates c d ≠ [] := by
  cases c <;> simp [rates, rates.banded] <;> omega

/-- Table A is not a function: at exactly two years an interest-rate swap is both 1% and 2%. -/
theorem rates_not_functional_at_2y : rates .ir (2 * Y) = [1, 2] := by decide

theorem rates_not_functional_at_5y : rates .credit (5 * Y) = [5, 10] := by decide

/-- Away from the two endpoints the table gives exactly one rate. -/
theorem rates_unique_off_boundary (c : AssetClass) (d : Nat) (h2 : d ≠ 2 * Y) (h5 : d ≠ 5 * Y) :
    (rates c d).length = 1 := by
  cases c <;> simp only [rates, rates.banded] <;> (try rfl) <;>
    (repeat' split) <;> simp <;> omega

/-! ## Net-to-gross ratio -/

/-- A trade in one netting set: its gross initial margin (effective notional × Table A rate) and its
replacement cost to the covered swap entity (signed: positive when the counterparty owes). -/
structure Trade where
  gim : Int
  rc : Int
  deriving Repr, DecidableEq

def grossIM (p : List Trade) : Int := (p.map (·.gim)).sum

/-- "the sum of the replacement cost for each ... swap ... for which the cost is positive". -/
def grossRC (p : List Trade) : Int := (p.map (fun t => max t.rc 0)).sum

/-- "the total replacement cost for all ... swaps". -/
def netRCSigned (p : List Trade) : Int := (p.map (·.rc)).sum

/-- The text allows two readings of "net current replacement cost":
* `signed`: the plain sum, which is negative when the entity is out of the money overall;
* `floored`: the Basel convention, max(sum, 0), which keeps NGR in [0, 1]. -/
inductive Reading | signed | floored
  deriving DecidableEq, Repr

def netRC : Reading → List Trade → Int
  | .signed, p => netRCSigned p
  | .floored, p => max (netRCSigned p) 0

/-- 10 × grossRC × IM, kept as an integer so that theorems need no division. -/
def imNum (r : Reading) (p : List Trade) : Int :=
  4 * (grossIM p * grossRC p) + 6 * (grossIM p * netRC r p)

/-- Standardized IM in dollars (rounded toward −∞). When gross replacement cost is zero the text sets
NGR to 1.0, so IM = Gross IM. -/
def im (r : Reading) (p : List Trade) : Int :=
  if grossRC p = 0 then grossIM p else imNum r p / (10 * grossRC p)

/-- §23.154(a)(3)–(4), §45.3(a): subtract the unused threshold, floor at zero. -/
def collect (r : Reading) (threshold : Int) (p : List Trade) : Int :=
  max 0 (im r p - threshold)

theorem grossRC_nonneg (p : List Trade) : 0 ≤ grossRC p := by
  induction p with
  | nil => simp [grossRC]
  | cons t p ih => simp [grossRC] at *; omega

theorem net_le_gross (p : List Trade) : netRCSigned p ≤ grossRC p := by
  induction p with
  | nil => simp [netRCSigned, grossRC]
  | cons t p ih => simp [netRCSigned, grossRC] at *; omega

theorem grossIM_nonneg (p : List Trade) (h : ∀ t ∈ p, 0 ≤ t.gim) : 0 ≤ grossIM p := by
  induction p with
  | nil => simp [grossIM]
  | cons t p ih =>
    simp [grossIM] at *
    have := h.1; have := ih h.2; omega

/-- Under the floored reading the formula does what it was meant to: IM lies between 40% and 100% of
Gross IM (stated multiplied through by 10 × grossRC). -/
theorem floored_bounds (p : List Trade) (hg : ∀ t ∈ p, 0 ≤ t.gim) (hpos : 0 < grossRC p) :
    4 * (grossIM p * grossRC p) ≤ imNum .floored p ∧
    imNum .floored p ≤ 10 * (grossIM p * grossRC p) := by
  have hG := grossIM_nonneg p hg
  have hn : netRCSigned p ≤ grossRC p := net_le_gross p
  have h0 : 0 ≤ max (netRCSigned p) 0 := by omega
  have h1 : max (netRCSigned p) 0 ≤ grossRC p := by omega
  have a1 : 0 ≤ grossIM p * max (netRCSigned p) 0 := Int.mul_nonneg hG h0
  have a2 : grossIM p * max (netRCSigned p) 0 ≤ grossIM p * grossRC p :=
    Int.mul_le_mul_of_nonneg_left h1 hG
  simp only [imNum, netRC]
  omega

/-! ## Counterexamples

A $1bn, 10-year interest-rate swap has Gross IM of 4% = $40m. Take two such swaps in one netting set,
Gross IM $80m, and a $50m threshold. -/

/-- The entity owes $5m on swap 2 and is flat on swap 1: gross RC is zero, NGR is set to 1. -/
def flat : List Trade := [⟨40000000, 0⟩, ⟨40000000, -5000000⟩]
/-- Swap 1 moves $1 in the entity's favour. -/
def plusOne : List Trade := [⟨40000000, 1⟩, ⟨40000000, -5000000⟩]

theorem flat_im : im .floored flat = 80000000 ∧ im .signed flat = 80000000 := by decide
theorem flat_collect : collect .floored 50000000 flat = 30000000 := by decide

/-- One dollar of exposure moves IM from 100% to 40% of Gross under the floored reading, and the
$30m requirement disappears. -/
theorem plusOne_floored : im .floored plusOne = 32000000 ∧ collect .floored 50000000 plusOne = 0 := by
  decide

/-- Under the signed reading the formula goes negative (NGR ≈ −5,000,000), which the threshold floor
then clips to zero. -/
theorem plusOne_signed : im .signed plusOne < 0 ∧ collect .signed 50000000 plusOne = 0 := by decide

/-- The requirement is not monotone in exposure: the counterparty owing the entity more lowers the
margin the entity must collect. -/
theorem not_monotone :
    ∃ p q : List Trade, (∀ i : Fin 2, (p.getD i ⟨0,0⟩).rc ≤ (q.getD i ⟨0,0⟩).rc) ∧
      collect .floored 50000000 q < collect .floored 50000000 p :=
  ⟨flat, plusOne, by decide, by decide⟩

end Margin.Schedule
