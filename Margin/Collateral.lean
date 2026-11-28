/-!
# Collateral haircuts: two regulators' tables and the schedules in filed CSAs

* Bank regulators: 12 CFR 45.6(c) and Appendix B (identical in parts 237, 349, 624, 1221; checked by
  diff).
* CFTC: 17 CFR 23.156(a)(3) and (b)(2), with Table 1 to paragraph (a)(3)(i)(B) (as amended
  17 July 2026, 91 FR 45162).
* Contracts: the Paragraph 13 collateral schedules of three VM CSA families filed on EDGAR (see
  `csa/filings.txt`). Each also carries a clause cutting any Valuation Percentage down to the
  "maximum permitted" by law.

Haircuts are in basis points (0.5% = 50). Residual maturity is in days, a year being 365.
-/

namespace Margin.Collateral

abbrev Y : Nat := 365

/-! ## Maturity bands for government debt

Appendix B and Table 1 both say "residual maturity less than one-year" (0.5%), "between one and five
years" (2%), "greater than five years" (4%). Whether "between" includes its endpoints decides whether
the table covers a bond with exactly one or exactly five years left. -/

inductive Between | inclusive | exclusive deriving DecidableEq, Repr

/-- Every haircut the text supports for a government bond with `d` days left. -/
def govHaircuts (r : Between) (d : Nat) : List Nat :=
  (if d < Y then [50] else []) ++
  (match r with
   | .inclusive => if Y ≤ d ∧ d ≤ 5 * Y then [200] else []
   | .exclusive => if Y < d ∧ d < 5 * Y then [200] else []) ++
  (if 5 * Y < d then [400] else [])

/-- Read inclusively, the bands are total and never overlap. -/
theorem inclusive_exact (d : Nat) : (govHaircuts .inclusive d).length = 1 := by
  simp only [govHaircuts]; (repeat' split) <;> simp <;> omega

/-- Read exclusively, a bond with exactly one or exactly five years left has no haircut and so no
prescribed value. (Contrast Table A of the IM schedule, where "0-2" and "2-5" overlap at 2.) -/
theorem exclusive_gaps : govHaircuts .exclusive Y = [] ∧ govHaircuts .exclusive (5 * Y) = [] := by
  decide

/-- The required haircut under the inclusive reading. -/
def regGov (d : Nat) : Nat := if d < Y then 50 else if d ≤ 5 * Y then 200 else 400

theorem regGov_is_inclusive (d : Nat) : govHaircuts .inclusive d = [regGov d] := by
  simp only [govHaircuts, regGov]; (repeat' split) <;> simp_all <;> omega

/-! ## Filed CSA schedules for US Treasuries (haircut = 100% − Valuation Percentage)

`none` means the bond is not Eligible Collateral at that maturity. -/

/-- JPMorgan form, filed by about a dozen commodity pools: <1y 99.5; 1y–5y incl. 98; >5y–10y incl. 96; >10y but less than 30y 96. -/
def jpm (d : Nat) : Option Nat :=
  if d < Y then some 50 else if d ≤ 5 * Y then some 200 else if d < 30 * Y then some 400 else none

/-- USCF funds' form (USO, UNG; AA-rated row): <1 99; 1–5 98; >5–10 96; >10–20 93; >20–30 89. -/
def uscf (d : Nat) : Option Nat :=
  if d < Y then some 100 else if d ≤ 5 * Y then some 200 else if d ≤ 10 * Y then some 400
  else if d ≤ 20 * Y then some 700 else if d ≤ 30 * Y then some 1100 else none

/-- USCI form: one year or less 99.5; more than one to five 98; more than five 96. -/
def usci (d : Nat) : Option Nat :=
  if d ≤ Y then some 50 else if d ≤ 5 * Y then some 200 else some 400

/-- A schedule is sound at `d` if, where it accepts the bond, its haircut is at least the rule's. -/
def soundAt (s : Nat → Option Nat) (d : Nat) : Bool :=
  (s d).all (fun h => decide (regGov d ≤ h))

theorem jpm_sound (d : Nat) : soundAt jpm d = true := by
  simp only [soundAt, jpm, regGov, Y]; (repeat' split) <;> simp_all <;> omega

theorem uscf_sound (d : Nat) : soundAt uscf d = true := by
  simp only [soundAt, uscf, regGov, Y]; (repeat' split) <;> simp_all <;> omega

/-- The USCI schedule under-haircuts on exactly one day of a bond's life: with exactly one year left
it takes 0.5% where the rule takes 2%. Its override clause rescues it, but only if "maximum permitted"
is defined at that maturity, which needs the inclusive reading above. -/
theorem usci_unsound_at_one_year : soundAt usci Y = false ∧ ∀ d, d ≠ Y → soundAt usci d = true := by
  refine ⟨by decide, fun d hd => ?_⟩
  simp only [Y] at hd; simp only [soundAt, usci, regGov, Y]; (repeat' split) <;> simp_all <;> omega

/-- The JPM schedule stops "less than 30 years": a newly auctioned 30-year bond, with exactly 30 years
left, is not Eligible Collateral on its issue date. The rule takes it at 4%. -/
theorem jpm_excludes_new_30y : jpm (30 * Y) = none ∧ regGov (30 * Y) = 400 := by decide

/-! ## Money market funds

Bank rule (Appendix B, note 1): the fund's haircut is the value-weighted average of its holdings'
haircuts. CFTC (Table 1): a bucket chosen by "the respective fund's maximum value-weighted average time
to maturity or maximum residual maturity of any individual investment", two measures joined by "or". -/

/-- A holding: value (whole dollars) and residual maturity in days. Cash is maturity 0 with no haircut;
we model only Treasuries and cash, so a holding's haircut is `regGov` unless it is cash. -/
structure Holding where
  value : Nat
  days : Nat
  cash : Bool
  deriving Repr, DecidableEq

def hcut (h : Holding) : Nat := if h.cash then 0 else regGov h.days

/-- Bank rule, times total value (to stay in Nat): Σ value × haircut. -/
def bankNum (f : List Holding) : Nat := (f.map (fun h => h.value * hcut h)).sum
def total (f : List Holding) : Nat := (f.map (·.value)).sum

/-- CFTC by weighted-average maturity (WAM, rounded down to whole days). -/
def cftcWAM (f : List Holding) : Nat := regGov ((f.map (fun h => h.value * h.days)).sum / total f)
/-- CFTC by the longest single holding. -/
def cftcMax (f : List Holding) : Nat := regGov ((f.map (·.days)).foldl max 0)

/-- Appendix B's own example: $100 of 91-day bills and $100 of 3-year notes. Bank rule 1.25%; CFTC 2%
on either measure. -/
def example1 : List Holding := [⟨100, 91, false⟩, ⟨100, 3 * Y, false⟩]
theorem example1_split : bankNum example1 = 125 * total example1 ∧
    cftcWAM example1 = 200 ∧ cftcMax example1 = 200 := by decide

/-- Half cash, half 6-year notes. Bank rule 2%; CFTC 2% by WAM (3 years) but 4% by longest holding.
The "or" decides. -/
def example2 : List Holding := [⟨100, 0, true⟩, ⟨100, 6 * Y, false⟩]
theorem example2_split : bankNum example2 = 200 * total example2 ∧
    cftcWAM example2 = 200 ∧ cftcMax example2 = 400 := by decide

/-! ## Currency mismatch: the CFTC counts it twice

23.156(a)(3)(i): the IM haircut is "the sum of" (A) 8% for collateral not in the settlement currency,
except collateral in a single termination currency, and (B) "the discounts set forth in the following
table". The table ends with an "Additional (additive) haircut on asset in which the
currency of the swap obligation differs from that of the collateral asset: 8.0", with no exception,
the sum counts the mismatch twice and overrides (A)'s exception. 23.156(b)(2)(i) does the same for VM
by importing the table. The bank rule's Appendix B has no such row. -/

structure Item where
  base : Nat          -- the asset-class row (bp)
  mismatch : Bool     -- collateral currency ≠ settlement currency
  termCcy : Bool      -- in the single termination currency (IM exception)
  deriving Repr, DecidableEq

def bankIM (i : Item) : Nat := i.base + (if i.mismatch && !i.termCcy then 800 else 0)

/-- CFTC read literally: (A) plus every applicable table row, including the 8% mismatch row. -/
def cftcIM (i : Item) : Nat :=
  (if i.mismatch && !i.termCcy then 800 else 0) + i.base + (if i.mismatch then 800 else 0)

/-- A 3-year euro sovereign bond posted against a dollar swap: 10% at the banks, 18% at the CFTC. -/
theorem double_count : bankIM ⟨200, true, false⟩ = 1000 ∧ cftcIM ⟨200, true, false⟩ = 1800 := by decide

/-- And in the termination currency, which (A) exempts, the table still charges 8%. -/
theorem exception_undone : bankIM ⟨200, true, true⟩ = 200 ∧ cftcIM ⟨200, true, true⟩ = 1000 := by decide

/-- The two agree exactly when there is no mismatch. -/
theorem agree_iff (i : Item) : bankIM i = cftcIM i ↔ i.mismatch = false := by
  cases i with
  | mk b m t => cases m <;> cases t <;> simp [bankIM, cftcIM]

end Margin.Collateral
