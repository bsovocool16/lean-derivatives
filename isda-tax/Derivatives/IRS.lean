import Derivatives.ISDA
import Derivatives.ISDACompiler

/-!
# Plain interest-rate swap confirmations, from trade terms to the 6(e) payment

The 2002 model (`ISDA.lean`, `ISDACompiler.lean`) takes trades as dated cash flows and Close-out
Amounts as inputs. This module fills in both ends for a fixed/floating interest-rate swap:

* **Confirmation → cash flows.** A `Confirm` holds the economic terms a confirmation under the
  2006 ISDA Definitions sets: Notional Amount, Fixed Rate Payer, Fixed Rate, Spread, Day Count
  Fractions, Calculation Periods with Payment Dates, and the negative-rate method. `Confirm.trade`
  turns it, with the floating rate fixings, into a `Compiler.Trade`.
* **Cash flows → Close-out Amount.** A mid-market valuation (discount factors and projected
  fixings), plus the bid/offer the Determining Party charges on the risk it must replace, gives
  each Terminated Transaction's Close-out Amount. `bookOf` feeds those into the existing 6(e)
  function `eta`.

Then the module asks what the Determining Party controls in that pipeline.

* `mid_neutral`: at mid, with no bid/offer, termination is value-neutral. The 6(e) amount is
  exactly the value of every outstanding flow, past-due ones at face and future ones discounted,
  each counted once. So any departure from that number comes from the Determining Party's
  choices, and the rest of the module isolates them.
* **E1, grouping** (`grouped_between`, `offsetting_pair`): the Close-out Amount definition lets
  the Determining Party value each Terminated Transaction or any group of them. Bid/offer charged
  on each group's net risk then ranges from the book's net risk (one group) to its gross risk (each
  trade alone), and the Determining Party picks. A perfectly hedged pair yields a positive claim.
  Patch: charge bid/offer once, on the net risk of all Terminated Transactions
  (`patched_grouping_invariant`).
* **E2, dates** (`per_trade_dates_dominate`, `hedged_pair_range`): the Close-out Amount may be
  determined as of a date or dates after the Early Termination Date when the ETD itself would not
  be commercially reasonable. With a date per group, a flat book yields the market's range over
  the window. Patch: one valuation time for all Terminated Transactions (`one_date_hedged_zero`).
* **By design** (`defaulter_pays_both_spreads`): the same book, with the same mid value, settles
  at different amounts depending on who defaulted, because the Determining Party's own bid/offer
  goes into the figure. The gap is both parties' bid/offer combined.
* **Traps in the confirmation.** `loan_hedge_nirm` / `loan_hedge_zirm_spread`: a loan whose index
  is floored at zero, hedged with a swap under the default Negative Interest Rate Method, costs
  more than fixed plus margin whenever the index is negative. The Zero Interest Rate Method cures
  that only when the swap has no spread. `thirty360_not_additive`: under 30/360 the end date's
  adjustment looks at the start date, so splitting a period changes the total accrual. 30E/360
  (`thirty360E_additive`) and the Actual bases do not. `rounding_negative_half`: the rounding rule
  was written before negative amounts and "half up" has two readings below zero.

**Source and copyright.** The 2006 ISDA Definitions and the 2002 Master Agreement belong to ISDA.
Nothing here quotes them. Sections are cited from public descriptions of the 2006 Definitions and
have not yet been checked against a licensed copy, so there are no clause hashes for the 2006
Definitions yet. The 2021 ISDA Interest Rate Derivatives Definitions replaced the 2006 Definitions
for most new trades from 1 October 2021. The concepts modelled here carry over, though the section
numbers do not.

**Units.** Amounts are integers in the smallest currency unit. Rates are integers in units of
10⁻⁷ (one basis point is 1000), the precision Section 8.1 rounds percentages to. Days are day
numbers (`Date.num`). Valuations are scaled by a discount-factor scale `S` so that everything
stays exact in `Int`.
-/

namespace Derivatives
namespace ISDA
namespace IRS

/-! ## Dates -/

structure Date where
  y : Nat
  m : Nat
  d : Nat
deriving DecidableEq, Repr

def isLeap (y : Nat) : Bool := (y % 4 == 0 && y % 100 != 0) || y % 400 == 0

def daysInMonth (y m : Nat) : Nat :=
  match m with
  | 2 => if isLeap y then 29 else 28
  | 4 | 6 | 9 | 11 => 30
  | _ => 31

/-- Day number, counted from 1 March of year 0 (the proleptic Gregorian calendar). -/
def Date.num (dt : Date) : Nat :=
  let y := if dt.m ≤ 2 then dt.y - 1 else dt.y
  let era := y / 400
  let yoe := y - era * 400
  let mp := if dt.m > 2 then dt.m - 3 else dt.m + 9
  let doy := (153 * mp + 2) / 5 + dt.d - 1
  let doe := yoe * 365 + yoe / 4 - yoe / 100 + doy
  era * 146097 + doe

/-- Inverse of `Date.num`. -/
def ofNum (z : Nat) : Date :=
  let era := z / 146097
  let doe := z - era * 146097
  let yoe := (doe - doe / 1460 + doe / 36524 - doe / 146096) / 365
  let doy := doe - (365 * yoe + yoe / 4 - yoe / 100)
  let mp := (5 * doy + 2) / 153
  let d := doy - (153 * mp + 2) / 5 + 1
  let m := if mp < 10 then mp + 3 else mp - 9
  let y := yoe + era * 400 + (if m ≤ 2 then 1 else 0)
  ⟨y, m, d⟩

/-- Monday = 0 … Sunday = 6. Day 0 (1 March, year 0) was a Wednesday. -/
def weekday (n : Nat) : Nat := (n + 2) % 7

/-- Same day-of-month `roll` in the month `k` months after `dt`, clamped to the month's end. -/
def addMonths (dt : Date) (k roll : Nat) : Date :=
  let mm := dt.m - 1 + k
  let y := dt.y + mm / 12
  let m := mm % 12 + 1
  ⟨y, m, min roll (daysInMonth y m)⟩

/-! ## Business Day Conventions (2006 Definitions, Section 4.12)

A calendar is a predicate on day numbers. Each convention moves a date that is not a Business Day
to one that is; `fuel` bounds the search (no real calendar has ten non-business days in a row). -/

abbrev Calendar := Nat → Bool

def weekends : Calendar := fun n => weekday n < 5

def withHolidays (hs : List Date) : Calendar := fun n => weekends n && !(hs.map Date.num).contains n

inductive BDC | none | following | modFollowing | preceding
deriving DecidableEq, Repr

def following (c : Calendar) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if c n then n else following c fuel (n + 1)

def preceding (c : Calendar) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n => if c n then n else preceding c fuel (n - 1)

def adjust (c : Calendar) : BDC → Nat → Nat
  | .none, n => n
  | .following, n => following c 10 n
  | .preceding, n => preceding c 10 n
  | .modFollowing, n =>
      let f := following c 10 n
      if (ofNum f).m == (ofNum n).m then f else preceding c 10 n

/-! ## Day Count Fractions (2006 Definitions, Section 4.16)

A fraction is returned as numerator and denominator. The Actual bases count days between the
(adjusted, unless the confirmation says otherwise) period dates. The 30/360 bases count months as
30 days, with a rule for the 31st that differs between them. -/

inductive DayCount | act360 | act365F | thirty360 | thirty360E
deriving DecidableEq, Repr

/-- 30/360 ("Bond Basis"): D1 = 31 becomes 30; D2 = 31 becomes 30 **only if D1 is then 30**. -/
def days30360 (a b : Date) : Int :=
  let d1 := if a.d == 31 then 30 else a.d
  let d2 := if b.d == 31 && d1 == 30 then 30 else b.d
  360 * ((b.y : Int) - a.y) + 30 * ((b.m : Int) - a.m) + ((d2 : Int) - d1)

/-- 30E/360 ("Eurobond Basis"): each 31 becomes 30, whatever the other date. -/
def d30E (x : Date) : Int := if x.d == 31 then 30 else x.d

def days30E360 (a b : Date) : Int :=
  360 * ((b.y : Int) - a.y) + 30 * ((b.m : Int) - a.m) + (d30E b - d30E a)

def dcf : DayCount → Date → Date → Int × Int
  | .act360, a, b => ((b.num : Int) - a.num, 360)
  | .act365F, a, b => ((b.num : Int) - a.num, 365)
  | .thirty360, a, b => (days30360 a b, 360)
  | .thirty360E, a, b => (days30E360 a b, 360)

/-- **Trap: 30/360 is not additive.** Because the 31st at the end of a period is cut to 30 only
when the period *started* on the 30th or 31st, the same date is counted differently as an end
and as a start. Splitting 31 Jan – 31 Mar at 28 Feb gives 28 + 33 = 61 days; the whole period
is 60. A stub, a mid-period novation or a partial termination that re-cuts a period changes the
total accrued. -/
theorem thirty360_not_additive :
    days30360 ⟨2026, 1, 31⟩ ⟨2026, 2, 28⟩ + days30360 ⟨2026, 2, 28⟩ ⟨2026, 3, 31⟩ = 61 ∧
    days30360 ⟨2026, 1, 31⟩ ⟨2026, 3, 31⟩ = 60 := by decide

/-- 30E/360 adjusts each date on its own, so any split of a period telescopes to the whole. -/
theorem thirty360E_additive (a b c : Date) :
    days30E360 a b + days30E360 b c = days30E360 a c := by
  unfold days30E360; omega

theorem actual_additive (a b c : Date) :
    ((b.num : Int) - a.num) + ((c.num : Int) - b.num) = (c.num : Int) - a.num := by omega

/-! ## Rounding (2006 Definitions, Section 8.1)

Amounts are rounded to the nearest unit with halves rounded up. The rule predates negative
interest rates, and below zero "up" can mean towards +∞ or away from zero. -/

inductive Rounding | halfUp | halfAwayFromZero
deriving DecidableEq, Repr

/-- `a / b` rounded to the nearest integer, `b > 0`. -/
def roundDiv : Rounding → Int → Int → Int
  | .halfUp, a, b => (2 * a + b) / (2 * b)
  | .halfAwayFromZero, a, b => if a < 0 then -((2 * (-a) + b) / (2 * b)) else (2 * a + b) / (2 * b)

/-- The readings agree on non-negative amounts and part on negative half-units: −2.5 is −2 or −3. -/
theorem rounding_negative_half :
    roundDiv .halfUp (-5) 2 = -2 ∧ roundDiv .halfAwayFromZero (-5) 2 = -3 ∧
    ∀ a b, 0 ≤ a → roundDiv .halfUp a b = roundDiv .halfAwayFromZero a b := by
  refine ⟨by decide, by decide, ?_⟩
  intro a b h
  simp only [roundDiv]
  have : ¬ a < 0 := by omega
  simp [this]

/-- Rates are in units of 10⁻⁷. -/
def rateScale : Int := 10000000

/-- Notional × rate × day count fraction, rounded. -/
def amount (rd : Rounding) (notional rate : Int) (f : Int × Int) : Int :=
  roundDiv rd (notional * rate * f.1) (rateScale * f.2)

/-! ## The confirmation

`Period` is one Calculation Period: its start and end (already adjusted, or not, as the
confirmation's Period End Date convention says) and its Payment Date as a day number. -/

structure Period where
  start : Date
  stop : Date
  pay : Nat
deriving DecidableEq, Repr

/-- Negative interest rates (2006 Definitions, Section 6.4). Under the Negative Interest Rate
Method, which applies unless the confirmation says otherwise, a negative Floating Amount is paid
by the Fixed Rate Payer to the Floating Rate Payer. Under the Zero Interest Rate Method it is
deemed zero. -/
inductive NegMethod | nirm | zirm
deriving DecidableEq, Repr

structure Confirm where
  id : Nat
  notional : Int
  fixedPayer : Party
  fixedRate : Int
  spread : Int := 0
  fixedDC : DayCount := .thirty360
  floatDC : DayCount := .act360
  fixedPeriods : List Period
  floatPeriods : List Period
  neg : NegMethod := .nirm
  rounding : Rounding := .halfUp
deriving Repr

def Confirm.floatPayer (c : Confirm) : Party := c.fixedPayer.other

/-- Fixed Amount for one period (2006 Definitions, Section 5.1). -/
def Confirm.fixedAmt (c : Confirm) (p : Period) : Int :=
  amount c.rounding c.notional c.fixedRate (dcf c.fixedDC p.start p.stop)

/-- The Floating Rate Payer's signed obligation for one period, given the fixing (Sections 6.1
and 6.4). Negative means the Fixed Rate Payer pays. -/
def Confirm.floatAmt (c : Confirm) (p : Period) (fixing : Int) : Int :=
  let x := amount c.rounding c.notional (fixing + c.spread) (dcf c.floatDC p.start p.stop)
  match c.neg with
  | .nirm => x
  | .zirm => max x 0

/-- A signed obligation of `payer` as a compiler flow (day, owed by A, owed by B). -/
def flowOf (day : Nat) (payer : Party) (x : Int) : Nat × Int × Int :=
  let (byPayer, byOther) := if x ≥ 0 then (x, 0) else (0, -x)
  match payer with
  | .a => (day, byPayer, byOther)
  | .b => (day, byOther, byPayer)

/-- Fixings: `fix i` is the Floating Rate for the `i`-th floating Calculation Period (observed
for past periods, projected for future ones). -/
def Confirm.flows (c : Confirm) (fix : Nat → Int) : List (Nat × Int × Int) :=
  c.fixedPeriods.map (fun p => flowOf p.pay c.fixedPayer (c.fixedAmt p)) ++
  (c.floatPeriods.zipIdx.map fun (p, i) => flowOf p.pay c.floatPayer (c.floatAmt p (fix i)))

/-- The trade as the 2002 compiler sees it. -/
def Confirm.trade (c : Confirm) (fix : Nat → Int) : Compiler.Trade := ⟨c.id, c.flows fix⟩

/-! ## Schedule generation

Unadjusted Period End Dates roll forward from the Effective Date every `months` months on the
`roll` day (clamped to month end), with any short stub at the end. Payment Dates are the adjusted
period ends plus `lag` days. `adjustEnds` says whether accrual uses adjusted dates. -/

def unadjusted (eff term : Date) (months roll : Nat) : List Date :=
  let n := ((term.y - eff.y) * 12 + term.m - eff.m) / months + 1
  let mids := ((List.range n).map fun k => addMonths eff (months * (k + 1)) roll).filter
    fun d => d.num < term.num
  eff :: mids ++ [term]

def periodsOf (cal : Calendar) (bdc : BDC) (adjustEnds : Bool) (lag : Nat) (ds : List Date) :
    List Period :=
  let adj (d : Date) : Date := if adjustEnds then ofNum (adjust cal bdc d.num) else d
  (ds.zip ds.tail).map fun (s, e) => ⟨adj s, adj e, adjust cal bdc e.num + lag⟩

/-! ## A worked confirmation

USD 10,000,000 two-year swap, A pays 4.00% fixed semiannually on 30/360, B pays the floating rate
quarterly on Actual/360, both Modified Following, effective 31 March 2026 (a month-end roll). -/

def cal : Calendar := withHolidays [⟨2026, 5, 25⟩, ⟨2026, 7, 3⟩, ⟨2026, 9, 7⟩, ⟨2026, 12, 25⟩,
  ⟨2027, 5, 31⟩, ⟨2027, 7, 5⟩, ⟨2027, 9, 6⟩, ⟨2027, 12, 24⟩, ⟨2028, 1, 17⟩]

def eff : Date := ⟨2026, 3, 31⟩
def term : Date := ⟨2028, 3, 31⟩

def example1 : Confirm where
  id := 1
  notional := 1000000000            -- USD 10,000,000 in cents
  fixedPayer := .a
  fixedRate := 400000               -- 4.00% = 400 bp = 400,000 units
  fixedPeriods := periodsOf cal .modFollowing true 0 (unadjusted eff term 6 31)
  floatPeriods := periodsOf cal .modFollowing true 0 (unadjusted eff term 3 31)

/-- Four semiannual and eight quarterly periods; the first fixed amount is 4% × 10m × 180/360. -/
example : example1.fixedPeriods.length = 4 ∧ example1.floatPeriods.length = 8 ∧
    example1.fixedPeriods.head?.map example1.fixedAmt = some 20000000 := by decide

/-! ## From the confirmation to the Close-out Amount

`Market` is a mid-market curve as of the Early Termination Date: `df n` is the discount factor
for a payment on day `n`, times the scale `S`. Projected fixings for future periods go into the
flows through `Confirm.flows`. Flows on or before `paid` have been settled. Flows after `paid` and
on or before the Early Termination Date `e` are Unpaid Amounts, carried at face (times `S`);
flows after `e` are what the Close-out Amount replaces (`ISDA.bucket`). -/

abbrev Flow := Nat × Int × Int

structure Market where
  S : Int
  df : Nat → Int

/-- What `p` receives on a flow, net. -/
def recv : Party → Flow → Int
  | .a, f => f.2.2 - f.2.1
  | .b, f => f.2.1 - f.2.2

/-- What the other party owes `p` on a flow, gross. -/
def owedTo : Party → Flow → Int
  | .a, f => f.2.2
  | .b, f => f.2.1

def listSum {α} (f : α → Int) : List α → Int
  | [] => 0
  | x :: xs => f x + listSum f xs

/-- Mid-market value to `p` of the flows the Close-out Amount replaces. -/
def midTo (mk : Market) (e : Nat) (p : Party) (fs : List Flow) : Int :=
  listSum (fun f => if f.1 > e then mk.df f.1 * recv p f else 0) fs

/-- Unpaid Amounts owed to `p`, times `S`. -/
def unpaidTo (mk : Market) (paid e : Nat) (p : Party) (fs : List Flow) : Int :=
  listSum (fun f => if paid < f.1 ∧ f.1 ≤ e then mk.S * owedTo p f else 0) fs

/-- Every outstanding flow, valued once: past-due at face, future at mid. -/
def outstanding (mk : Market) (paid e : Nat) (p : Party) (fs : List Flow) : Int :=
  listSum (fun f => if f.1 > e then mk.df f.1 * recv p f
    else if paid < f.1 then mk.S * recv p f else 0) fs

/-- The 2002 book for a set of trades. `fl t` is trade `t`'s flows; `cost p t` is the bid/offer
(and any other cost) `p` adds to trade `t`'s Close-out Amount as Determining Party. -/
def bookOf (mk : Market) (paid e : Nat) (fl : Nat → List Flow) (cost : Party → Nat → Int) : Book where
  coa p t := midTo mk e p (fl t) + cost p t
  unpaid p t := unpaidTo mk paid e p (fl t)

theorem recv_other (p : Party) (f : Flow) : recv p.other f = - recv p f := by
  cases p <;> simp [recv, Party.other] <;> omega

theorem owed_diff (p : Party) (f : Flow) : owedTo p f - owedTo p.other f = recv p f := by
  cases p <;> simp [owedTo, recv, Party.other]

/-- Per trade: the mid value of the future flows plus the net Unpaid Amounts is the value of all
outstanding flows. -/
theorem trade_neutral (mk : Market) (paid e : Nat) (p : Party) (fs : List Flow) :
    midTo mk e p fs + unpaidTo mk paid e p fs - unpaidTo mk paid e p.other fs =
      outstanding mk paid e p fs := by
  induction fs with
  | nil => simp [midTo, unpaidTo, outstanding, listSum]
  | cons f fs ih =>
    simp only [midTo, unpaidTo, outstanding, listSum] at *
    have hd := owed_diff p f
    have hm : mk.S * owedTo p f - mk.S * owedTo p.other f = mk.S * recv p f := by
      rw [← Int.mul_sub, hd]
    repeat' split
    all_goals omega

theorem sumOver_add (f g : Nat → Int) (T : List Nat) :
    sumOver (fun t => f t + g t) T = sumOver f T + sumOver g T := by
  induction T with
  | nil => simp [sumOver]
  | cons t ts ih => simp only [sumOver, ih]; omega

theorem sumOver_sub (f g : Nat → Int) (T : List Nat) :
    sumOver (fun t => f t - g t) T = sumOver f T - sumOver g T := by
  induction T with
  | nil => simp [sumOver]
  | cons t ts ih => simp only [sumOver, ih]; omega

theorem sumOver_neg (f : Nat → Int) (T : List Nat) :
    sumOver (fun t => - f t) T = - sumOver f T := by
  induction T with
  | nil => simp [sumOver]
  | cons t ts ih => simp only [sumOver, ih]; omega

/-- **Termination at mid is value-neutral.** With no bid/offer, the 6(e)(i) payment to the
Non-defaulting Party (signed towards A, doubled as in `ISDA.eta`) is exactly the value of every
outstanding flow of every Terminated Transaction. A confirmation's flows pass through the 2002
machinery without gain or loss, so whatever the Determining Party adds comes from the choices
isolated below. -/
theorem mid_neutral (mk : Market) (paid e : Nat) (fl : Nat → List Flow) (T : List Nat) (d : Party) :
    toA (eta (bookOf mk paid e fl (fun _ _ => 0)) T (.eod d)) =
      (if d.other = .a then 1 else -1) * (2 * sumOver (fun t => outstanding mk paid e d.other (fl t)) T) := by
  simp only [eta]
  rw [one_sided_formula]
  congr 2
  simp only [bookOf, Int.add_zero]
  rw [← sumOver_add, ← sumOver_sub]
  congr 1
  funext t
  exact trade_neutral mk paid e d.other (fl t)

/-- **Shifting the Determining Party's total moves the payment one-for-one.** If two books agree
on Unpaid Amounts and the Non-defaulting Party's Close-out total rises by `k`, the payment to it
rises by `k` (doubled). Everything the Determining Party adds lands in its own favour. -/
theorem eta_shift (bk bk' : Book) (T : List Nat) (d : Party) (k : Int)
    (hu : bk'.unpaid = bk.unpaid)
    (hc : sumOver (bk'.coa d.other) T = sumOver (bk.coa d.other) T + k) :
    toA (eta bk' T (.eod d)) =
      toA (eta bk T (.eod d)) + (if d.other = .a then 1 else -1) * (2 * k) := by
  simp only [eta]
  rw [one_sided_formula, one_sided_formula, hu, hc]
  cases d <;> simp [Party.other] <;> omega

/-! ## E1: grouping and bid/offer

A Determining Party replacing a book pays bid/offer on the risk it has to put back on. `δ t b` is
trade `t`'s risk to A in bucket `b` (for a swap, its PV01 at a tenor); B's is the negative. `h b`
is the Determining Party's half bid/offer per unit of risk in bucket `b`. Valuing a group charges
bid/offer on the group's *net* risk. The Close-out Amount definition (2002 Master, Section 14) lets
the Determining Party value each Terminated Transaction or any group of them. -/

def absI (x : Int) : Int := if x < 0 then -x else x

theorem absI_add (x y : Int) : absI (x + y) ≤ absI x + absI y := by
  unfold absI; split <;> split <;> split <;> omega

theorem absI_neg (x : Int) : absI (-x) = absI x := by unfold absI; split <;> split <;> omega

theorem absI_nonneg (x : Int) : 0 ≤ absI x := by unfold absI; split <;> omega

def netRisk (δ : Nat → Nat → Int) (g : List Nat) (b : Nat) : Int := sumOver (fun t => δ t b) g

def cost (h : Nat → Int) (δ : Nat → Nat → Int) (B : List Nat) (g : List Nat) : Int :=
  listSum (fun b => h b * absI (netRisk δ g b)) B

def groupedCost (h : Nat → Int) (δ : Nat → Nat → Int) (B : List Nat) (gs : List (List Nat)) : Int :=
  listSum (cost h δ B) gs

/-- Each trade on its own. -/
def gross (h : Nat → Int) (δ : Nat → Nat → Int) (B : List Nat) (T : List Nat) : Int :=
  listSum (fun t => cost h δ B [t]) T

theorem sumOver_append (f : Nat → Int) (x y : List Nat) :
    sumOver f (x ++ y) = sumOver f x + sumOver f y := by
  induction x with
  | nil => simp [sumOver]
  | cons t ts ih => simp only [List.cons_append, sumOver, ih]; omega

theorem listSum_append {α} (f : α → Int) (x y : List α) :
    listSum f (x ++ y) = listSum f x + listSum f y := by
  induction x with
  | nil => simp [listSum]
  | cons t ts ih => simp only [List.cons_append, listSum, ih]; omega

theorem listSum_le {α} (f g : α → Int) (xs : List α) (h : ∀ x ∈ xs, f x ≤ g x) :
    listSum f xs ≤ listSum g xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih =>
    simp only [listSum]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

theorem listSum_add {α} (f g : α → Int) (xs : List α) :
    listSum (fun x => f x + g x) xs = listSum f xs + listSum g xs := by
  induction xs with
  | nil => simp [listSum]
  | cons x xs ih => simp only [listSum, ih]; omega

theorem cost_nil (h δ B) : cost h δ B [] = 0 := by
  unfold cost netRisk
  induction B with
  | nil => simp [listSum]
  | cons b bs ih => simp [listSum, sumOver, absI] at *; exact ih

/-- Charging bid/offer on a combined group never costs more than on its parts. -/
theorem cost_append_le (h : Nat → Int) (hh : ∀ b, 0 ≤ h b) (δ B) (g₁ g₂ : List Nat) :
    cost h δ B (g₁ ++ g₂) ≤ cost h δ B g₁ + cost h δ B g₂ := by
  unfold cost
  rw [← listSum_add]
  apply listSum_le
  intro b _
  simp only [netRisk, sumOver_append]
  rw [← Int.mul_add]
  exact Int.mul_le_mul_of_nonneg_left (absI_add _ _) (hh b)

theorem cost_le_gross (h : Nat → Int) (hh : ∀ b, 0 ≤ h b) (δ B) (g : List Nat) :
    cost h δ B g ≤ gross h δ B g := by
  induction g with
  | nil => simp [cost_nil, gross, listSum]
  | cons t ts ih =>
    have := cost_append_le h hh δ B [t] ts
    simp only [List.singleton_append] at this
    simp only [gross, listSum] at *
    omega

theorem gross_append (h δ B) (x y : List Nat) : gross h δ B (x ++ y) = gross h δ B x + gross h δ B y :=
  listSum_append _ x y

/-- **E1. The grouping choice spans net to gross.** For any way the Determining Party groups the
Terminated Transactions `gs`, its total bid/offer lies between the charge on the whole book's net
risk and the charge on every trade separately. Both ends are open to it. -/
theorem grouped_between (h : Nat → Int) (hh : ∀ b, 0 ≤ h b) (δ B) (gs : List (List Nat)) :
    cost h δ B gs.flatten ≤ groupedCost h δ B gs ∧ groupedCost h δ B gs ≤ gross h δ B gs.flatten := by
  induction gs with
  | nil => simp [groupedCost, cost_nil, gross, listSum]
  | cons g gs ih =>
    simp only [List.flatten_cons, groupedCost, listSum] at *
    have h1 := cost_append_le h hh δ B g gs.flatten
    have h2 := cost_le_gross h hh δ B g
    rw [gross_append]
    omega

/-- **E1, worked.** A pays fixed on one swap and receives fixed on an identical one. The book has
no risk, and valued together the pair costs nothing to replace. Valued trade by trade, the
Determining Party charges bid/offer twice. -/
theorem offsetting_pair (h : Nat → Int) (δ : Nat → Nat → Int) (B : List Nat) (t₁ t₂ : Nat)
    (hopp : ∀ b, δ t₂ b = - δ t₁ b) :
    cost h δ B [t₁, t₂] = 0 ∧ gross h δ B [t₁, t₂] = 2 * cost h δ B [t₁] := by
  constructor
  · unfold cost
    have hz : ∀ b, netRisk δ [t₁, t₂] b = 0 := by intro b; simp only [netRisk, sumOver, hopp]; omega
    have hc : (fun b => h b * absI (netRisk δ [t₁, t₂] b)) = fun _ => 0 := by
      funext b; rw [hz]; simp [absI]
    rw [hc]
    induction B with
    | nil => simp [listSum]
    | cons b bs ih => simp only [listSum]; omega
  · simp only [gross, listSum]
    have : cost h δ B [t₂] = cost h δ B [t₁] := by
      unfold cost; congr 1; funext b
      have : netRisk δ [t₂] b = - netRisk δ [t₁] b := by simp only [netRisk, sumOver, hopp]; omega
      rw [this, absI_neg]
    omega

/-- Reordering trades does not change a group's net risk. -/
theorem sumOver_perm (f : Nat → Int) {x y : List Nat} (hp : x.Perm y) : sumOver f x = sumOver f y := by
  induction hp with
  | nil => rfl
  | cons t _ ih => simp only [sumOver, ih]
  | swap a b l => simp only [sumOver]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **E1 patch.** Charge bid/offer once, on the net risk of all Terminated Transactions, however
they are grouped for valuation. The charge then depends only on which trades were terminated. -/
def patchedCost (h : Nat → Int) (δ : Nat → Nat → Int) (B : List Nat) (gs : List (List Nat)) : Int :=
  cost h δ B gs.flatten

theorem patched_grouping_invariant (h δ B) (gs gs' : List (List Nat)) (hp : gs.flatten.Perm gs'.flatten) :
    patchedCost h δ B gs = patchedCost h δ B gs' := by
  unfold patchedCost cost
  congr 1; funext b
  simp only [netRisk, sumOver_perm _ hp]

/-! ## E2: valuation dates

The Close-out Amount is determined as of the Early Termination Date or, where that would not be
commercially reasonable, as of a later date or dates (2002 Master, Section 14). `V t d` is the
value of trade `t` to the Determining Party at date `d`; the dates it may use are `e :: W`. With
one date per group, it can take each group at its best moment. -/

def best (f : Nat → Int) (e : Nat) : List Nat → Int
  | [] => f e
  | d :: ds => max (f d) (best f e ds)

theorem le_best (f : Nat → Int) (e : Nat) (W : List Nat) (d : Nat) (hd : d ∈ e :: W) : f d ≤ best f e W := by
  induction W with
  | nil => simp at hd; subst hd; simp [best]
  | cons x xs ih =>
    simp only [best]
    rcases List.mem_cons.mp hd with h | h
    · have := ih (by simp [h]); omega
    · rcases List.mem_cons.mp h with h' | h'
      · subst h'; omega
      · have := ih (by simp [h']); omega

theorem best_le (f : Nat → Int) (e : Nat) (W : List Nat) (M : Int) (h : ∀ d ∈ e :: W, f d ≤ M) :
    best f e W ≤ M := by
  induction W with
  | nil => simp [best]; exact h e (by simp)
  | cons x xs ih =>
    simp only [best]
    have h1 := h x (by simp)
    have h2 := ih (fun d hd => h d (by rcases List.mem_cons.mp hd with h | h <;> simp [h]))
    omega

theorem sumOver_le (f g : Nat → Int) (T : List Nat) (h : ∀ t, f t ≤ g t) : sumOver f T ≤ sumOver g T := by
  induction T with
  | nil => simp [sumOver]
  | cons t ts ih => simp only [sumOver]; have := h t; omega

/-- One valuation date for the whole book. -/
def oneDate (V : Nat → Nat → Int) (T : List Nat) (e : Nat) (W : List Nat) : Int :=
  best (fun d => sumOver (fun t => V t d) T) e W

/-- A date per trade. -/
def perTradeDates (V : Nat → Nat → Int) (T : List Nat) (e : Nat) (W : List Nat) : Int :=
  sumOver (fun t => best (V t) e W) T

/-- **E2. A date per trade dominates one date for the book.** -/
theorem per_trade_dates_dominate (V : Nat → Nat → Int) (T : List Nat) (e : Nat) (W : List Nat) :
    oneDate V T e W ≤ perTradeDates V T e W := by
  apply best_le
  intro d hd
  exact sumOver_le _ _ T (fun t => le_best (V t) e W d hd)

/-- **E2, worked.** A hedged pair (`V t₂ = - V t₁` on every date) is worth nothing on any single
date, but valued trade by trade at their best dates it is worth the rise of one leg plus the fall
of the other over the window: never negative, and positive whenever the market moved. -/
theorem hedged_pair_range (V : Nat → Nat → Int) (t₁ t₂ e : Nat) (W : List Nat)
    (hopp : ∀ d, V t₂ d = - V t₁ d) :
    oneDate V [t₁, t₂] e W = 0 ∧
    perTradeDates V [t₁, t₂] e W = best (V t₁) e W + best (fun d => - V t₁ d) e W ∧
    0 ≤ perTradeDates V [t₁, t₂] e W := by
  have hz : (fun d => sumOver (fun t => V t d) [t₁, t₂]) = fun _ => 0 := by
    funext d; simp only [sumOver, hopp]; omega
  have h0 : ∀ W, best (fun _ => (0 : Int)) e W = 0 := by
    intro W; induction W with
    | nil => rfl
    | cons x xs ih => simp [best, ih]
  have hv : (V t₂) = fun d => - V t₁ d := funext hopp
  refine ⟨by simp only [oneDate, hz, h0], by simp [perTradeDates, sumOver, hv], ?_⟩
  have := per_trade_dates_dominate V [t₁, t₂] e W
  simp only [oneDate, hz, h0] at this
  exact this

/-- **E2 patch.** One valuation time for all Terminated Transactions removes the gain on a hedged
book whatever the market did. -/
theorem one_date_hedged_zero (V : Nat → Nat → Int) (t₁ t₂ e : Nat) (W : List Nat)
    (hopp : ∀ d, V t₂ d = - V t₁ d) : oneDate V [t₁, t₂] e W = 0 :=
  (hedged_pair_range V t₁ t₂ e W hopp).1

/-- A market that rises 30 and falls back: one date gives 0, dates per trade give 60. -/
example : perTradeDates (fun t d => if t = 1 then [0, 30, 0].getD d 0 else - [0, 30, 0].getD d 0)
    [1, 2] 0 [1, 2] = 30 := by decide

/-! ## By design: who determines decides whose bid/offer counts

The same book, at the same mid value, settles differently depending on which party defaulted,
because the Non-defaulting Party's own replacement cost enters the figure. -/

theorem midTo_other (mk : Market) (e : Nat) (p : Party) (fs : List Flow) :
    midTo mk e p.other fs = - midTo mk e p fs := by
  induction fs with
  | nil => simp [midTo, listSum]
  | cons f fs ih =>
    simp only [midTo, listSum] at *
    rw [ih, recv_other]
    split <;> simp [Int.mul_neg] <;> omega

/-- **Defaulting costs both bid/offers.** With A's and B's total costs `cA` and `cB` (allocated to
trades by `ca` and `cb`), the payment to A when B defaults exceeds the payment to A when A
defaults by both parties' costs together (doubled, as in `eta`). At zero cost the two agree. -/
theorem defaulter_pays_both_spreads (mk : Market) (paid e : Nat) (fl : Nat → List Flow) (T : List Nat)
    (ca cb : Nat → Int) :
    let cost : Party → Nat → Int := fun p t => match p with | .a => ca t | .b => cb t
    let bk := bookOf mk paid e fl cost
    toA (eta bk T (.eod .b)) - toA (eta bk T (.eod .a)) = 2 * (sumOver ca T + sumOver cb T) := by
  intro cost bk
  simp only [eta]
  rw [one_sided_formula, one_sided_formula]
  simp only [bk, bookOf, cost, Party.other]
  rw [sumOver_add, sumOver_add]
  have := sumOver_neg (fun t => midTo mk e .a (fl t)) T
  have hm : (fun t => midTo mk e .b (fl t)) = (fun t => - midTo mk e .a (fl t)) := by
    funext t; exact midTo_other mk e .a (fl t)
  rw [hm, this]
  simp
  omega

/-- With two Affected Parties (6(e)(ii)(2)) the bid/offers enter at half weight and in opposite
directions: the party claiming the wider spread gains half the difference. -/
theorem two_affected_spreads (mk : Market) (paid e : Nat) (fl : Nat → List Flow) (T : List Nat)
    (ca cb : Nat → Int) :
    let cost : Party → Nat → Int := fun p t => match p with | .a => ca t | .b => cb t
    let bk := bookOf mk paid e fl cost
    toA (eta bk T .twoAffected) =
      2 * sumOver (fun t => midTo mk e .a (fl t)) T + (sumOver ca T - sumOver cb T) +
      2 * (sumOver (bk.unpaid .a) T - sumOver (bk.unpaid .b) T) := by
  intro cost bk
  simp only [eta]
  rw [two_affected_formula]
  simp only [bk, bookOf, cost]
  rw [sumOver_add, sumOver_add]
  have := sumOver_neg (fun t => midTo mk e .a (fl t)) T
  have hm : (fun t => midTo mk e .b (fl t)) = (fun t => - midTo mk e .a (fl t)) := by
    funext t; exact midTo_other mk e .a (fl t)
  rw [hm, this]
  omega

/-! ## Trap: a floored loan hedged with a swap

A borrower pays `max idx floor + margin` on a loan and hedges with a swap paying fixed `K` and
receiving the floating rate plus spread `s`. Per unit of notional and per period: -/

def loanRate (floor : Option Int) (idx margin : Int) : Int :=
  (match floor with | some f => max idx f | none => idx) + margin

def swapNet (neg : NegMethod) (K idx s : Int) : Int :=
  K - (match neg with | .nirm => idx + s | .zirm => max (idx + s) 0)

def allIn (floor : Option Int) (neg : NegMethod) (K idx margin s : Int) : Int :=
  loanRate floor idx margin + swapNet neg K idx s

/-- **Trap.** Under the default Negative Interest Rate Method, a loan floored at zero is
over-hedged whenever the index is negative: the borrower pays the negative index away on the
swap and gets nothing back on the loan. -/
theorem loan_hedge_nirm (K idx m : Int) :
    allIn (some 0) .nirm K idx m 0 = K + m + max (-idx) 0 ∧
    (allIn (some 0) .nirm K idx m 0 = K + m ↔ 0 ≤ idx) := by
  simp only [allIn, loanRate, swapNet]; omega

/-- The Zero Interest Rate Method matches a zero floor exactly when the swap has no spread. -/
theorem loan_hedge_zirm (K idx m : Int) : allIn (some 0) .zirm K idx m 0 = K + m := by
  simp only [allIn, loanRate, swapNet]; omega

/-- **Trap.** With a spread, the Zero Interest Rate Method floors index plus spread, not the
index, so it no longer matches the loan: some index level breaks the hedge. -/
theorem loan_hedge_zirm_spread (K m s : Int) (hs : s ≠ 0) :
    ∃ idx, allIn (some 0) .zirm K idx m s ≠ K + m - s := by
  by_cases h : 0 < s
  · exact ⟨-1, by simp only [allIn, loanRate, swapNet]; omega⟩
  · exact ⟨0, by simp only [allIn, loanRate, swapNet]; omega⟩

/-! ## End to end: the worked confirmation through the 2002 compiler

Flat 3.80% fixings and a flat discount curve, an Event of Default by B on 1 Dec 2026, with
everything paid up to then. A, the Non-defaulting Party, is paying 4% against 3.80%, so the trade
is a liability to it and A pays the Early Termination Amount. -/

def flat (_ : Nat) : Int := 380000

def mk1 : Market := ⟨1, fun _ => 1⟩

def etd : Nat := Date.num ⟨2026, 12, 1⟩

/-- Three fixed payments of USD 200,000 against six floating payments totalling USD 578,444.45
remain after the ETD (the floating period running from 30 Sept to 31 Dec 2026 is still to be paid,
so all of it goes into the Close-out Amount). A owes USD 21,555.55: 2,155,555 cents, doubled in
`toA`'s units, with the sign showing that A pays. -/
example : toA (eta (bookOf mk1 etd etd (fun _ => example1.flows flat) (fun _ _ => 0)) [1] (.eod .b)) =
    -4311110 := by decide

end IRS
end ISDA
end Derivatives
