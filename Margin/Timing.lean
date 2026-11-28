/-!
# When margin first moves, and which days count

Rule side (identical in 17 CFR 23.151 and 12 CFR 45.2 and its four copies):
* "Business day means any day other than a Saturday, Sunday, or legal holiday." No place is named.
* "Day of execution": if a swap is entered into after 4:00 p.m. "in the location of a party", or on a
  day that is not a business day "in the location of a party", it is deemed entered into on "the
  immediately succeeding day that is a business day for both parties".
* 23.153(a), (b) and 45.4: variation margin is collected "on or before the business day after the day of
  execution", then "as calculated each business day".

Contract side: the 2016 VM CSA filed by USO and UNG with The Bank of Nova Scotia (EDGAR, 2024). Its
Paragraph 13 names Toronto for the bank and Walnut Creek, California for the fund as Valuation Date
Locations. A Valuation Date is a day banks are open in at least one location of each party: with one
location each, the intersection of the two calendars. Demands made by the Notification Time (10 a.m.
New York) are met the same Local Business Day.

Days are numbered through 2027: day 1 is Friday 1 January.
-/

namespace Margin.Timing

set_option maxRecDepth 100000

def weekday (d : Nat) : Nat := (d + 3) % 7   -- 0 = Monday
def weekend (d : Nat) : Bool := 5 ≤ weekday d

/-- US bank (Federal Reserve) holidays on weekdays in 2027: New Year, King, Washington, Memorial,
Independence (observed 5 July), Labor, Columbus, Veterans, Thanksgiving. Juneteenth and Christmas fall
on Saturdays, which the Reserve Banks do not move. -/
def usHol : List Nat := [1, 18, 46, 151, 186, 249, 284, 315, 329]

/-- Ontario bank holidays on weekdays in 2027: New Year, Family Day, Good Friday (26 March),
Victoria Day (24 May), Canada Day, Labour Day, Thanksgiving, Christmas and Boxing Day (observed 27 and
28 December). -/
def torHol : List Nat := [1, 46, 85, 144, 182, 249, 284, 361, 362]

def isOpen (hol : List Nat) (d : Nat) : Bool := !weekend d && !hol.contains d
abbrev us := isOpen usHol
abbrev tor := isOpen torHol

/-- First day after `d` (within 40 days) on which `p` holds. -/
def nextAfter (p : Nat → Bool) (d : Nat) : Nat :=
  ((List.range' (d + 1) 40).find? p).getD (d + 41)

def year : List Nat := List.range' 1 365

/-! ## Which days have a Valuation Date -/

def valDate (a b : Nat → Bool) (d : Nat) : Bool := a d && b d

/-- Five US business days in 2027 have no Valuation Date under the filed elections: Good Friday,
Victoria Day, Canada Day, and 27–28 December. On each the rule (read with US holidays) says calculate,
and the contract says there is nothing to calculate. -/
theorem missed_2027 :
    year.filter (fun d => us d && !valDate tor us d) = [85, 144, 182, 361, 362] := by decide

/-- The reverse never happens: every Valuation Date is a US business day. -/
theorem no_extra_2027 : year.all (fun d => !valDate tor us d || us d) = true := by decide

/-! ## When the margin for day t's exposure arrives

Rule: by the next business day. Contract: the exposure is valued at the first Valuation Date on or after
t, and demanded and paid on the following Valuation Date (the demand is a notice, effective on a day
banks are open where the recipient is). -/

def ruleDue (t : Nat) : Nat := nextAfter us t

def csaDue (t : Nat) : Nat :=
  let v := if valDate tor us t then t else nextAfter (valDate tor us) t
  nextAfter (valDate tor us) v

/-- Business days, under a reading `bd` of "business day", on which the contract pays later than the
rule's next-business-day deadline. -/
def lateUnder (bd : Nat → Bool) : List Nat :=
  year.filter (fun d => bd d && decide (nextAfter bd d < csaDue d))

/-- Three readings of "legal holiday", which the definition leaves unplaced. Read with US holidays, the
contract is late nine times in 2027; read with the bank's (Toronto) holidays, ten times; read as a
holiday in either party's location, never. -/
theorem late_us : lateUnder us = [84, 85, 141, 144, 181, 182, 358, 361, 362] := by decide
theorem late_tor : lateUnder tor = [15, 18, 148, 151, 183, 186, 314, 315, 328, 329] := by decide
theorem late_joint : lateUnder (valDate tor us) = [] := by decide

/-- Christmas 2027, US reading. Exposure struck on Friday 24 December is due under the rule on Monday
the 27th; the contract next values on Wednesday the 29th. Monday's exposure, which the contract never
values on its own, arrives on Thursday the 30th, two US business days late. -/
theorem christmas : ruleDue 358 = 361 ∧ csaDue 358 = 363 ∧ ruleDue 361 = 362 ∧ csaDue 361 = 364 := by
  decide

/-! ## Patch: one calendar

Define "business day" by the covered swap entity's location, and have the CSA's Valuation Date follow
the same calendar. Then the contract and the rule coincide by construction: no counterparty election can
add a gap. -/

def csaDuePatched (cse : Nat → Bool) (t : Nat) : Nat := nextAfter cse t
theorem patched_matches (t : Nat) : csaDuePatched us t = ruleDue t := rfl

/-! ## The execution-day deferral

A counterparty controls two inputs the deferral reads: its location and, through it, the clock. A New
York trade at 9 a.m. is 10 p.m. in Shanghai, "after 4:00 p.m. in the location of a party", so the swap
is deemed made on the next day that is a business day for both. If that party's location is closed for a
week, so is the margin. -/

/-- Deemed day of execution: late in some party's location, or not a business day in one, moves the day
to the next day open for both. -/
def deemed (a b : Nat → Bool) (late : Bool) (t : Nat) : Nat :=
  if late || !a t || !b t then nextAfter (fun d => a d && b d) t else t

/-- First variation margin: the business day (US) after the deemed day. -/
def firstVM (a b : Nat → Bool) (late : Bool) (t : Nat) : Nat := nextAfter us (deemed a b late t)

/-- A counterparty location shut Monday 8 to Friday 12 February 2027 (a lunar new year week). -/
def lny : Nat → Bool := isOpen [39, 40, 41, 42, 43]

/-- A trade struck Friday 5 February, 9 a.m. New York. Facing a New York fund, first VM is due Monday
the 8th. Facing a fund located where it is already 10 p.m. and the next week is a holiday, first VM is
due Wednesday the 17th: twelve calendar days, six of them US business days, with no margin at all. -/
theorem lny_gap : firstVM us us false 36 = 39 ∧ firstVM us lny true 36 = 48 ∧
    (year.filter (fun d => us d && 36 < d && d < 48)).length = 6 := by decide

/-- Patch: run both tests in the covered swap entity's location only. The counterparty's calendar is no
longer an input, so the gap is at most two of the entity's business days whatever it elects. -/
def deemedPatched (cse : Nat → Bool) (lateAtCSE : Bool) (t : Nat) : Nat :=
  if lateAtCSE || !cse t then nextAfter cse t else t

def firstVMPatched (cse : Nat → Bool) (lateAtCSE : Bool) (t : Nat) : Nat :=
  nextAfter cse (deemedPatched cse lateAtCSE t)

theorem patched_gap_bounded (cse : Nat → Bool) (late : Bool) (t : Nat) :
    firstVMPatched cse late t = nextAfter cse t ∨
    firstVMPatched cse late t = nextAfter cse (nextAfter cse t) := by
  unfold firstVMPatched deemedPatched; split <;> simp

theorem lny_patched : firstVMPatched us false 36 = 39 := by decide

end Margin.Timing
