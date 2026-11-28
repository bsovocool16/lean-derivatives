/-!
# Material swaps exposure: the CFTC and the bank regulators measure different things

* 17 CFR 23.151: "as of September 1 of any year, the entity and its margin affiliates have an average
  month-end aggregate notional amount ... for March, April, and May of that year that exceeds
  $8 billion, where such amount is calculated only for the last business day of the month." An
  anti-evasion sentence follows.
* 12 CFR 45.2 (same in 237, 349, 624, 1221): "an average daily aggregate notional amount ... for June,
  July, and August of the previous calendar year that exceeds $8 billion, where such amount is
  calculated only for business days."

The CFTC changed its test in 2020; the bank regulators did not. A financial end user facing a bank
swap dealer and a non-bank swap dealer can owe initial margin to one and not the other.

The CFTC text gives status only "as of September 1". The model reads it as lasting until the next
September 1, the reading the compliance-date provisions (23.161(a)) suggest. Notional in $ millions.
-/

namespace Margin.MSE

/-- One business-day observation of aggregate notional (entity plus affiliates). -/
structure Obs where
  month : Nat
  day : Nat
  notional : Nat
  deriving Repr, DecidableEq

/-- Business-day observations for one calendar year. -/
abbrev Year := List Obs

def inMonth (m : Nat) (y : Year) : List Obs := y.filter (·.month == m)

/-- Notional on the last business day of month m (none if the month has no observations). -/
def monthEnd (y : Year) (m : Nat) : Option Nat :=
  (inMonth m y).foldl (fun acc o => match acc with
    | none => some o
    | some b => if o.day ≥ b.day then some o else some b) none |>.map (·.notional)

def threshold : Nat := 8000

/-- CFTC: average of three month-end figures exceeds $8bn. -/
def cftc (y : Year) : Bool :=
  match monthEnd y 3, monthEnd y 4, monthEnd y 5 with
  | some a, some b, some c => decide (a + b + c > 3 * threshold)
  | _, _, _ => false

/-- Bank regulators: average over every business day in June, July and August exceeds $8bn
(compared multiplied through by the count). -/
def prudential (y : Year) : Bool :=
  let obs := y.filter (fun o => o.month == 6 || o.month == 7 || o.month == 8)
  decide ((obs.map (·.notional)).sum > threshold * obs.length)

/-- The CFTC test reads three days a year. Any two years that agree on those three days get the same
answer, whatever happens on the other 250 or so business days. -/
theorem cftc_reads_three_days (y y' : Year)
    (h3 : monthEnd y 3 = monthEnd y' 3) (h4 : monthEnd y 4 = monthEnd y' 4)
    (h5 : monthEnd y 5 = monthEnd y' 5) : cftc y = cftc y' := by
  simp only [cftc, h3, h4, h5]

/-- A fund runs $20bn of notional every business day and $7bn on the three CFTC month-ends.
(Two observations per month stand in for every business day.) -/
def dressed : Year :=
  [⟨3, 15, 20000⟩, ⟨3, 31, 7000⟩, ⟨4, 15, 20000⟩, ⟨4, 30, 7000⟩, ⟨5, 15, 20000⟩, ⟨5, 29, 7000⟩,
   ⟨6, 15, 20000⟩, ⟨6, 30, 20000⟩, ⟨7, 15, 20000⟩, ⟨7, 31, 20000⟩, ⟨8, 14, 20000⟩, ⟨8, 31, 20000⟩]

theorem dressed_split : cftc dressed = false ∧ prudential dressed = true := by decide

/-! ## Which year's data governs on a given date -/

/-- History: data for each calendar year. -/
abbrev History := Nat → Year

/-- CFTC status in month m of year yr: September onward uses this year's March–May; January to August
uses last year's. -/
def cftcOn (h : History) (yr m : Nat) : Bool := if 9 ≤ m then cftc (h yr) else cftc (h (yr - 1))

/-- Bank status in any month of year yr uses last year's June–August. -/
def prudentialOn (h : History) (yr _m : Nat) : Bool := prudential (h (yr - 1))

def flatYear (n : Nat) : Year :=
  [3, 4, 5, 6, 7, 8].flatMap (fun m => [⟨m, 15, n⟩, ⟨m, 28, n⟩])

/-- A fund holds $5bn through 2025 and $10bn from 2026. From September to December 2026 the CFTC
treats it as having material swaps exposure and the bank rules do not. From January 2027 both do. -/
def growing : History := fun yr => if yr ≤ 2025 then flatYear 5000 else flatYear 10000

theorem growing_lag :
    cftcOn growing 2026 9 = true ∧ prudentialOn growing 2026 9 = false ∧
    cftcOn growing 2026 8 = false ∧
    cftcOn growing 2027 1 = true ∧ prudentialOn growing 2027 1 = true := by decide

/-- A fund that shrinks gets the opposite: from September to December the bank rules still count it
and the CFTC no longer does. -/
def shrinking : History := fun yr => if yr ≤ 2025 then flatYear 10000 else flatYear 5000

theorem shrinking_lag : cftcOn shrinking 2026 10 = false ∧ prudentialOn shrinking 2026 10 = true := by
  decide

end Margin.MSE
