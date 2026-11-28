import Derivatives.Engine

/-!
# Theorems

Most theorems here are about functions the engine actually runs (`split6040`, `deferCore`,
`attrib`, `netPair`, `msaLimit`, `lqbCore`, `deltaTest`, `Ctx.mtmGain`). Two are about small
multi-year models built on top of an engine function, and say so: `runYears` (around
`deferCore`) and `mtmYears` (the year-to-year use of `Ctx.mtmGain`). What is **not** proved: that
the engine's loops in `LossDeferral.lean` and `Engine.lean` call these functions with the pools and
inputs their docstrings describe. That glue is checked by tests only (`tools/run_tests.py`,
`tools/property_tests.py`). No `sorry`.
-/

namespace Derivatives
open Ctx

/-! ## §1256(a)(3): the 60/40 split -/

/-- The two parts of the 60/40 split always add back to the gain or loss. -/
theorem split6040_total (x : Int) : (split6040 x).total = x := by
  simp [split6040, Split.total]

/-- The long-term part of a gain is 60 percent rounded down to the cent: 5·LT ≤ 3·x < 5·LT + 5. -/
theorem split6040_lt_bounds (x : Int) (h : 0 ≤ x) :
    5 * (split6040 x).longTerm ≤ 3 * x ∧ 3 * x < 5 * (split6040 x).longTerm + 5 := by
  show 5 * sixtyPct x ≤ 3 * x ∧ 3 * x < 5 * sixtyPct x + 5
  unfold sixtyPct; simp [h]; omega

/-- For a loss, the long-term part is 60 percent rounded toward zero. -/
theorem split6040_lt_bounds_neg (x : Int) (h : x < 0) :
    3 * x ≤ 5 * (split6040 x).longTerm ∧ 5 * (split6040 x).longTerm < 3 * x + 5 := by
  have : ¬ (0 ≤ x) := by omega
  show 3 * x ≤ 5 * sixtyPct x ∧ 5 * sixtyPct x < 3 * x + 5
  unfold sixtyPct; simp [this]; omega

/-- The split is exactly 60/40 whenever the amount is a multiple of 5 cents. -/
theorem split6040_exact (k : Int) :
    (split6040 (5 * k)).longTerm = 3 * k ∧ (split6040 (5 * k)).shortTerm = 2 * k := by
  show sixtyPct (5 * k) = 3 * k ∧ 5 * k - sixtyPct (5 * k) = 2 * k
  unfold sixtyPct
  by_cases h : 0 ≤ 5 * k
  · simp [h]; omega
  · simp [h]; omega

/-- Gains and losses split symmetrically. -/
theorem split6040_neg (x : Int) :
    (split6040 (-x)).longTerm = -(split6040 x).longTerm ∧ (split6040 (-x)).shortTerm = -(split6040 x).shortTerm := by
  show sixtyPct (-x) = -sixtyPct x ∧ -x - sixtyPct (-x) = -(x - sixtyPct x)
  unfold sixtyPct
  by_cases h1 : 0 ≤ x <;> by_cases h2 : 0 ≤ -x <;> simp [h1, h2] <;> omega

/-- 60/40 never assigns ordinary character. -/
theorem split6040_no_ordinary (x : Int) : (split6040 x).ordinary = 0 := rfl

/-! ## §1092(a)(1)(A): deferral is bounded by unrecognized gain -/

def lsum : List Int → Int
  | [] => 0
  | x :: xs => x + lsum xs

theorem lsum_nonneg (ls : List Int) (h : ∀ l ∈ ls, 0 ≤ l) : 0 ≤ lsum ls := by
  induction ls with
  | nil => simp [lsum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun l hl => h l (List.mem_cons_of_mem _ hl))
    simp [lsum]; omega

theorem lsum_append (a b : List Int) : lsum (a ++ b) = lsum a + lsum b := by
  induction a with
  | nil => simp [lsum]
  | cons x xs ih => simp [lsum, ih]; omega

/-- Every deferral is nonnegative. -/
theorem deferCore_nonneg (pool : Int) (ls : List Int) : ∀ d ∈ deferCore pool ls, 0 ≤ d := by
  induction ls generalizing pool with
  | nil => simp [deferCore]
  | cons x xs ih =>
    intro d hd
    simp only [deferCore, List.mem_cons] at hd
    rcases hd with rfl | hd
    · omega
    · exact ih _ d hd

/-- `deferCore` gives exactly one deferral per loss. Without this, `deferCore_le_loss` (stated
over `zip`) would hold trivially for a function that dropped entries. -/
theorem deferCore_length (pool : Int) (ls : List Int) : (deferCore pool ls).length = ls.length := by
  induction ls generalizing pool with
  | nil => simp [deferCore]
  | cons x xs ih => simp [deferCore, ih]

/-- No loss is deferred by more than its own amount (one deferral per loss, by `deferCore_length`). -/
theorem deferCore_le_loss (pool : Int) (ls : List Int) (h : ∀ l ∈ ls, 0 ≤ l) :
    ∀ p ∈ (deferCore pool ls).zip ls, p.1 ≤ p.2 := by
  induction ls generalizing pool with
  | nil => simp [deferCore]
  | cons x xs ih =>
    intro p hp
    have hx := h x (by simp)
    simp only [deferCore, List.zip_cons_cons, List.mem_cons] at hp
    rcases hp with rfl | hp
    · simp; omega
    · exact ih _ (fun l hl => h l (List.mem_cons_of_mem _ hl)) p hp

/-- The total deferred is exactly the lesser of the total loss and the pool of unrecognized gain:
losses are deferred only "to the extent" of that gain, and fully up to it. -/
theorem deferCore_sum (pool : Int) (ls : List Int) (hp : 0 ≤ pool) (h : ∀ l ∈ ls, 0 ≤ l) :
    lsum (deferCore pool ls) = min (lsum ls) pool := by
  induction ls generalizing pool with
  | nil => simp [deferCore, lsum]; omega
  | cons x xs ih =>
    have hx := h x (by simp)
    have h' : ∀ l ∈ xs, 0 ≤ l := fun l hl => h l (List.mem_cons_of_mem _ hl)
    have hs := lsum_nonneg xs h'
    simp only [deferCore, lsum]
    rw [ih _ (by omega) h']
    omega

/-- **Deferral never exceeds unrecognized gain** — the arithmetic only. At
`LossDeferral.lean` (`lossDeferrals`), the engine calls `deferCore` with pool `max 0 (ug - w)`, where
`ug` is the unrecognized gain in the component's successor and offsetting positions and `w` is the
component's §1.1092(b)-1T(a)(1) disallowance. Given that call, the (a)(2) deferral is at most `ug`.
The call itself, and the computation of `ug`, are not covered by this theorem. -/
theorem deferral_le_unrecognized_gain (ug w : Int) (ls : List Int) (hug : 0 ≤ ug) (hw : 0 ≤ w)
    (h : ∀ l ∈ ls, 0 ≤ l) :
    lsum (deferCore (max 0 (ug - w)) ls) ≤ max 0 (ug - w) ∧ lsum (deferCore (max 0 (ug - w)) ls) ≤ ug := by
  rw [deferCore_sum _ _ (by omega) h]
  constructor <;> omega

/-- No unrecognized gain, nothing deferred. -/
theorem deferCore_zero_pool (ls : List Int) (h : ∀ l ∈ ls, 0 ≤ l) : lsum (deferCore 0 ls) = 0 := by
  rw [deferCore_sum 0 ls (by omega) h]; have := lsum_nonneg ls h; omega

/-! ## Deferral is timing only (§1092(a)(1)(B), §1.1092(b)-1T(b))

A multi-year model of the carryover: each year the carried-in losses and the year's new losses
are run through `deferCore` with that year's pool; what is not deferred is recognized, what is
deferred is carried to the next year. -/

structure Year where
  newLosses : List Int
  pool : Int

/-- Run the carryover for a list of years from carried-in losses `carry`; returns
(total recognized, losses still carried out). -/
def runYears : List Int → List Year → Int × List Int
  | carry, [] => (0, carry)
  | carry, y :: ys =>
    let all := carry ++ y.newLosses
    let d := deferCore y.pool all
    ((lsum all - lsum d) + (runYears d ys).1, (runYears d ys).2)

/-- Conservation: recognized plus still deferred equals carried-in plus new losses. -/
theorem runYears_conserves (carry : List Int) (ys : List Year) :
    (runYears carry ys).1 + lsum (runYears carry ys).2 = lsum carry + lsum (ys.flatMap (·.newLosses)) := by
  induction ys generalizing carry with
  | nil => simp [runYears, lsum]
  | cons y ys ih =>
    have := ih (deferCore y.pool (carry ++ y.newLosses))
    simp only [runYears, List.flatMap_cons, lsum_append] at *
    omega

/-- After a year with no unrecognized gain left, nothing is carried out. -/
theorem runYears_last_zero (last : Year) (hlast : last.pool = 0) :
    ∀ (zs : List Year) (c : List Int), (∀ l ∈ c, 0 ≤ l) →
      (∀ y ∈ zs ++ [last], ∀ l ∈ y.newLosses, 0 ≤ l) → lsum (runYears c (zs ++ [last])).2 = 0 := by
  intro zs
  induction zs with
  | nil =>
    intro c hc hn
    simp only [List.nil_append, runYears, hlast]
    apply deferCore_zero_pool
    intro l hl
    rcases List.mem_append.mp hl with h1 | h1
    · exact hc l h1
    · exact hn last (by simp) l h1
  | cons z zs ih =>
    intro c hc hn
    simp only [List.cons_append, runYears]
    exact ih _ (deferCore_nonneg _ _) (fun y hy l hl => hn y (List.mem_cons_of_mem _ hy) l hl)

/-- **Timing only**, in the `runYears` model. If the last year's pool is zero, every loss
realized over the straddle's life is recognized in full: deferral moves losses between years and
never removes them. This is close to `runYears_conserves` plus `deferCore_zero_pool`, and it
assumes the zero final pool rather than deriving it. It also does not show that the engine, chained
through `carryover_out`, behaves like `runYears` (per-position characters are dropped here);
`tools/property_tests.py` tests that chaining. -/
theorem deferral_is_timing_only (carry : List Int) (ys : List Year) (last : Year)
    (hc : ∀ l ∈ carry, 0 ≤ l) (hn : ∀ y ∈ ys ++ [last], ∀ l ∈ y.newLosses, 0 ≤ l) (hlast : last.pool = 0) :
    (runYears carry (ys ++ [last])).1 = lsum carry + lsum ((ys ++ [last]).flatMap (·.newLosses)) := by
  have h1 := runYears_conserves carry (ys ++ [last])
  have h2 := runYears_last_zero last hlast ys carry hc hn
  omega

/-! ## §1256(a)(1)–(2): marking to market telescopes

Each year's mark-to-market gain is the cumulative gain less what was taken into account before
(`mtmGain`), and next year's `prior_1256_mtm` is this year's cumulative gain. Over the life of the
contract the yearly gains add up to the gain on final disposition. -/

def mtmYears : Int → List Int → List Int
  | _, [] => []
  | prior, total :: rest => (total - prior) :: mtmYears total rest

/-- Bridge to the engine: for a contract opened by year end and still open, the engine's
`mtmGain` is the cumulative year-end gain less the gain already recognized (`prior_1256_mtm`),
which is exactly one step of `mtmYears`. -/
theorem mtmGain_open (c : Ctx) (p : Position) (ho : ¬ p.openDate > c.ye) (hc : p.closeDate = none) :
    c.mtmGain p = some (p.gainAt (p.fmvYearEnd.getD p.basis) - c.priorMtm p.id) := by
  simp [Ctx.mtmGain, ho, hc]

theorem mtm_telescopes (prior : Int) (totals : List Int) (hne : totals ≠ []) :
    lsum (mtmYears prior totals) = totals.getLast hne - prior := by
  induction totals generalizing prior with
  | nil => contradiction
  | cons t ts ih =>
    cases ts with
    | nil => simp [mtmYears, lsum]
    | cons u us =>
      simp only [mtmYears, lsum] at *
      rw [ih t (by simp)]
      simp [List.getLast_cons]
      omega

/-! ## Mixed straddles: netting preserves amounts -/

theorem chunksTotal_filter (cs : List Chunk) : chunksTotal (cs.filter (·.amount != 0)) = chunksTotal cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c.amount = 0
    · simp [List.filter, h, chunksTotal, ih]
    · have : (c.amount != 0) = true := by simp [h]
      simp only [List.filter, this]
      simp [chunksTotal, ih]

/-- §1.1092(b)-3T / -4T "attributable to" netting never creates or destroys gain. -/
theorem attrib_total (n s : Int) : chunksTotal (attrib n s) = n + s := by
  unfold attrib
  rw [chunksTotal_filter]
  split
  · split <;> simp [chunksTotal]
  · simp only [chunksTotal]; omega

/-- When the two sides have opposite signs, `attrib` yields one chunk (the net) — the
"attributable to" netting really nets. Otherwise `attrib_total` alone would hold for a function
that kept both sides apart. -/
theorem attrib_opp_single (n s : Int) (h : opp n s = true) : (attrib n s).length ≤ 1 := by
  unfold attrib
  simp only [h, if_true]
  split <;> exact Nat.le_trans (List.length_filter_le _ _) (by simp)

/-- After `netPair`, the short-term and long-term amounts never have opposite signs: a gain in
one character does not survive beside a loss in the other. -/
theorem netPair_nets (st lt : Int) : opp (netPair st lt).1 (netPair st lt).2 = false := by
  unfold netPair opp
  split
  · split <;> simp
  · simp_all

/-- Cross-character netting (§1.1092(b)-4T(c)(6) Example 6) preserves the total. -/
theorem netPair_total (st lt : Int) : (netPair st lt).1 + (netPair st lt).2 = st + lt := by
  unfold netPair
  split
  · split <;> simp
  · simp

/-- §1.1092(b)-4T(c)(4): the limitation preserves the account total. -/
theorem msaLimit_total (st lt : Int) : (msaLimit st lt).1 + (msaLimit st lt).2 = st + lt := by
  unfold msaLimit
  by_cases h1 : st + lt > 0 ∧ lt * 2 > st + lt
  · simp [h1]
  · by_cases h2 : st + lt < 0 ∧ (-st) * 5 > (-(st + lt)) * 2
    · simp [h1, h2]; omega
    · simp [h1, h2]

/-- No more than 50 percent of a total net gain is long-term. -/
theorem msaLimit_gain_cap (st lt : Int) (h : st + lt > 0) : 2 * (msaLimit st lt).2 ≤ st + lt := by
  unfold msaLimit
  have h3 : ¬ (st + lt < 0) := by omega
  by_cases h1 : st + lt > 0 ∧ lt * 2 > st + lt
  · simp [h1]; omega
  · have : ¬ (lt * 2 > st + lt) := fun h' => h1 ⟨h, h'⟩
    simp [h1, h3]; omega

/-- The limitation only changes anything when needed: a net gain at most 50 percent long-term
passes through unchanged. -/
theorem msaLimit_id_gain (st lt : Int) (h : st + lt > 0) (hl : lt * 2 ≤ st + lt) :
    msaLimit st lt = (st, lt) := by
  unfold msaLimit
  have : ¬ (st + lt < 0) := by omega
  simp [this]; omega

/-- No more than 40 percent of a total net loss is short-term. -/
theorem msaLimit_loss_cap (st lt : Int) (h : st + lt < 0) : 2 * (st + lt) ≤ 5 * (msaLimit st lt).1 := by
  unfold msaLimit
  have h1 : ¬ (st + lt > 0 ∧ lt * 2 > st + lt) := fun h' => by omega
  by_cases h2 : st + lt < 0 ∧ (-st) * 5 > (-(st + lt)) * 2
  · simp [h1, h2]; omega
  · have : ¬ ((-st) * 5 > (-(st + lt)) * 2) := fun h' => h2 ⟨h, h'⟩
    simp [h1, h2]; omega

/-! ## §1092(c)(4)(D) and §1.1092(c)-1(b)(2): does the $25 threshold test the adjusted price?

A 32-month call (adjustment factor 1.20, §1.1092(c)-4(e)) with a $25 strike, on stock whose
applicable stock price is just under $25, where strikes are listed at $5 intervals. The strike is
$50 or less, so (D)(ii) does not apply and the bench mark starts as the highest strike below the
adjusted price — $25. -/

def grid5 : List Int := (List.range 20).map fun (i : Nat) => 500 * ((i : Int) + 1)
def grid250 : List Int := (List.range 40).map fun (i : Nat) => 250 * ((i : Int) + 1)
def aspRange : List Int := (List.range 49).map fun (i : Nat) => 2452 + (i : Int)

def deepITM (tp : ThresholdPrice) (asp : Int) (strikes : List Int) : Bool :=
  decide (2500 < lqbCore tp asp 2500 (some 120) true strikes)

/-- **Confirmed: the answer flips.** For every applicable stock price from $24.52 to $25.00, the
$25 call is a qualified covered call if the $25 threshold tests the adjusted price ($29.42–$30.00,
over $25, so the 85 percent rule is off) and deep in the money if it tests the unadjusted price
(the 85 percent rule then lifts the bench mark to 85 percent of the adjusted price, $25.01–$25.50). -/
theorem qcc_threshold_flips :
    aspRange.all (fun asp => !deepITM .adjusted asp grid5 && deepITM .unadjusted asp grid5) = true := by decide

/-- At $24.51 there is no flip: 85 percent of the adjusted price ($29.41) rounds to $25.00. -/
theorem qcc_threshold_no_flip_at_2451 :
    deepITM .adjusted 2451 grid5 = false ∧ deepITM .unadjusted 2451 grid5 = false := by decide

/-- With strikes at $2.50 intervals there is no flip either: $27.50 is available below the adjusted
price, so the $25 call is deep in the money under both readings. -/
theorem qcc_threshold_no_flip_250_grid :
    aspRange.all (fun asp => deepITM .adjusted asp grid250 && deepITM .unadjusted asp grid250) = true := by decide

/-! ## §1.871-15(g) delta and the examples

Delta (§1.871-15(g)(1)) is the change in a contract's value over a small change in the value of
the referenced shares: `dValue / (dPrice × shares)`. The 0.8 test of (d)(2)(i) and (e)(1), cleared
of fractions: delta ≥ 0.8 exactly when 5·dValue ≥ 4·dPrice·shares. -/

def deltaOf (dValue dPrice shares : Int) : Rat := (dValue : Rat) / ((dPrice * shares : Int) : Rat)

/-- (g)(5) Example 1: the NPC's value moves $1.00 for a $0.01 move in each of 100 shares: delta
1.0, and the engine's own test (`deltaTest`) makes it a specified NPC. -/
theorem g5_example_1 : deltaOf 100 1 100 = 1 ∧ deltaTest (deltaOf 100 1 100) = true := by decide +kernel

/-- (g)(5) Example 2: the call moves $0.30 for a $0.01 move in each of 100 shares: delta 0.3,
not a specified ELI under the engine's `deltaTest`. -/
theorem g5_example_2 : deltaOf 30 1 100 = 3/10 ∧ deltaTest (deltaOf 30 1 100) = false := by decide +kernel

/-- `deltaTest` sits exactly at 0.8: 0.8 passes, anything below fails. -/
theorem deltaTest_threshold (d : Rat) : deltaTest d = true ↔ 4/5 ≤ d := by
  simp [deltaTest]

end Derivatives
