/-!
# Dividend equivalents under §871(m): where the long party can push

Treas. Reg. §1.871-15 (2025 CFR). A foreign "long party" on an equity derivative owes U.S. withholding
on dividend equivalents only if the contract is a section 871(m) transaction:
* (d)(2), (e): a simple contract with delta ≥ 0.8 at its calculation time (its pricing or issuance);
* (r)(2) and Notice 2026-61: for payments through 2028, only transactions with a delta of one count;
* (j): the dividend equivalent is dividend × shares × delta;
* (n): legs entered "in connection with each other" combine, but a broker may presume otherwise for legs
  two or more business days apart (n)(3)(iii) or held in separate accounts (n)(3)(ii);
* (n)(6): legs that could combine are combined "in a manner that results in the most transactions with a
  delta of 0.8 or higher";
* (l): an index is "qualified", and so not looked through, if on the first business day of the year it has
  25 or more components, none above 15%, and no five above 40%.

Delta is in hundredths (0.8 = 80), weights in basis points of the index (15% = 1500), dividends in cents
per share. Withholding is proportional to the dividend-equivalent base, so we track the base.
-/

namespace Tax.DE

/-- One leg: its delta (long exposure, hundredths) and number of shares. -/
structure Leg where
  delta : Nat
  shares : Nat
  deriving Repr, DecidableEq

/-- Base on which withholding applies, under a threshold rule with threshold `t`: dividend × shares ×
delta if delta ≥ t, else nothing. -/
def base (t : Nat) (div : Nat) (l : Leg) : Nat :=
  if t ≤ l.delta then div * l.shares * l.delta else 0

abbrev regs : Nat := 80      -- §1.871-15(d)(2), (e)
abbrev notice : Nat := 100   -- delta-one only, through 2028

/-! ## 1. The threshold cliff

Attack: write the contract one hundredth of delta below the line. Under the notice a 0.99-delta total
return swap (a TRS with a sliver of optionality) keeps 99% of the dividend economics and none of the
withholding. Under the regulation proper, 0.79 does the same with 79%. -/

def trs : Leg := ⟨100, 1000000⟩
def trs99 : Leg := ⟨99, 1000000⟩
def call79 : Leg := ⟨79, 1000000⟩

/-- A $1 dividend on a million shares. -/
theorem notice_cliff : base notice 100 trs = 10000000000 ∧ base notice 100 trs99 = 0 := by decide
theorem regs_cliff : base regs 100 ⟨80, 1000000⟩ = 8000000000 ∧ base regs 100 call79 = 0 := by decide

/-- In general, for any threshold t ≥ 1, stepping one hundredth below it gives up one hundredth of
exposure and removes t hundredths of withholding base. -/
theorem cliff (t div sh : Nat) (ht : 1 ≤ t) :
    base t div ⟨t, sh⟩ = div * sh * t ∧ base t div ⟨t - 1, sh⟩ = 0 := by
  simp [base]; omega

/-- Patch: a ramp. No withholding up to delta 0.5, full withholding from 0.8, linear in between, so the
base is continuous in delta. Stated times 30 (= 80 − 50) to stay in whole numbers, per share and per cent
of dividend. -/
def ramp30 (d : Nat) : Nat :=
  if d ≤ 50 then 0 else if 80 ≤ d then 30 * d else 80 * (d - 50)

/-- The ramp agrees with the regulation from 0.8 up, and below 0.5 is zero. -/
theorem ramp_agrees (d : Nat) (h : 80 ≤ d) : ramp30 d = 30 * d := by
  simp only [ramp30]; (repeat' split) <;> omega

/-- One hundredth of delta moves the ramp by at most 0.8/0.3 ≈ 2.7 hundredths of base, instead of 80. -/
theorem ramp_lipschitz (d : Nat) : ramp30 (d + 1) ≤ ramp30 d + 80 := by
  simp only [ramp30]; (repeat' split) <;> omega

theorem ramp_monotone (d : Nat) : ramp30 d ≤ ramp30 (d + 1) := by
  simp only [ramp30]; (repeat' split) <;> omega

/-! ## 2. Splitting a forward across days or accounts

Attack: buy an at-the-money call on Monday and sell the matching put on Wednesday, or in a second
account. Together they are a forward with delta one, a section 871(m) transaction even under the notice.
Apart, each is 0.5. The long party must combine them ((n)(5)(ii)), but the broker, which does the
withholding, may presume they are unrelated, so nothing is withheld. -/

def call50 : Leg := ⟨50, 1000000⟩
def shortPut50 : Leg := ⟨50, 1000000⟩

/-- What the broker withholds on legs it treats as separate. -/
def withheldSeparate (t div : Nat) (ls : List Leg) : Nat := (ls.map (base t div)).sum

/-- Combined: one leg whose delta is the sum, on the same shares. -/
def combine (a b : Leg) : Leg := ⟨a.delta + b.delta, a.shares⟩

theorem split_evades :
    withheldSeparate notice 100 [call50, shortPut50] = 0 ∧
    base notice 100 (combine call50 shortPut50) = 10000000000 := by decide

/-- Patch: the broker tests the long party's net position in the underlying at each calculation time,
across all its accounts, instead of asking whether legs were entered "in connection with" each other.
Net delta-shares is a sum, so no split across accounts or days changes it. -/
def netExposure (ls : List Leg) : Nat := (ls.map (fun l => l.delta * l.shares)).sum

theorem net_ignores_accounts (accts : List (List Leg)) :
    netExposure accts.flatten = (accts.map netExposure).sum := by
  induction accts with
  | nil => simp [netExposure]
  | cons a as ih => simp [netExposure, List.flatten_cons, List.map_append, List.sum_append] at *; omega

theorem net_ignores_order (ls ms : List Leg) : netExposure (ls ++ ms) = netExposure (ms ++ ls) := by
  simp [netExposure, List.map_append, List.sum_append]; omega

/-- The split forward has a million shares of delta-one exposure, however it is booked. -/
theorem split_caught : netExposure [call50, shortPut50] = 100 * 1000000 := by decide

/-! ## 3. A qualified index that concentrates after New Year

Attack: an index whose published, predefined rules hold 25 stocks at 4% each through the first business
day of January and then, at the first quarterly rebalance, move 90.4% into one stock. The year's status
is fixed on the January test date, so a swap on it written in April is a swap on a qualified index,
treated as a single security that is not an underlying security. The (l)(1) purpose clause is the only
backstop. -/

def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if y ≤ x then x :: y :: ys else y :: insertDesc x ys

def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)

def qualified (w : List Nat) : Bool :=
  decide (25 ≤ w.length) && w.all (· ≤ 1500) &&
    decide (((sortDesc w).take 5).sum ≤ 4000)

/-- The index's predefined weights by quarter. -/
def jan : List Nat := List.replicate 25 400
def apr : List Nat := 9040 :: List.replicate 24 40

theorem weights_sum : jan.sum = 10000 ∧ apr.sum = 10000 := by decide

/-- Status for the year is read off January; the April index fails every concentration test. -/
def statusForYear (january : List Nat) : Bool := qualified january

theorem concentrates : statusForYear jan = true ∧ qualified apr = false := by decide

/-- Patch: an index qualifies only if its predefined rules keep it qualified at every scheduled
rebalance, which is what "predefined criteria" (l)(3)(v) already makes checkable. -/
def qualifiedAlways (schedule : List (List Nat)) : Bool := schedule.all qualified

theorem patched_catches : qualifiedAlways [jan, apr] = false := by decide

theorem patched_sound (s : List (List Nat)) (h : qualifiedAlways s = true) :
    ∀ w ∈ s, qualified w = true := by
  simpa [qualifiedAlways] using h

/-! ## 4. The ordering rule does not pick one answer

(n)(6) combines legs so as to produce "the most transactions with a delta of 0.8 or higher". A short put
(0.5) and two calls (0.5 and 0.35) on the same million shares can combine two ways, each producing
exactly one such transaction. The withholding base differs by 15%, and the withholding agent chooses. -/

def callA : Leg := ⟨50, 1000000⟩
def callB : Leg := ⟨35, 1000000⟩

def outcome (t div : Nat) (combined : Leg) (rest : Leg) : Nat × Nat :=
  ((if t ≤ combined.delta then 1 else 0) + (if t ≤ rest.delta then 1 else 0),
   base t div combined + base t div rest)

theorem ordering_tie :
    outcome regs 100 (combine shortPut50 callA) callB = (1, 10000000000) ∧
    outcome regs 100 (combine shortPut50 callB) callA = (1, 8500000000) := by decide

end Tax.DE
