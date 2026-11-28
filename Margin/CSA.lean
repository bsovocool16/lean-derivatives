/-!
# The 2016 VM CSA on top of the regulatory minimum transfer amount

Contract side (paraphrased; ISDA text is not reproduced). Under Paragraph 3 of the ISDA 2016 Credit
Support Annex for Variation Margin, the pledgor transfers once the Delivery Amount (VM) "equals or
exceeds" its Minimum Transfer Amount, and the secured party returns once the Return Amount (VM) does,
each amount rounded as Paragraph 13 elects. Initial margin sits under a separate IM CSA with its own
MTA. The Paragraph 13 elections in the 28 VM CSAs found on EDGAR are almost all: MTA $250,000 for
each party, Delivery Amount rounded up and Return Amount rounded down to multiples of $10,000.

Rule side: 12 CFR 45.5(b) / 17 CFR 23.152(b)(3), 23.153(c). Margin is not required "unless and until
the combined amount of initial margin and variation margin ... not yet collected or posted ... is
greater than $500,000". Once that test is met, the text supports two readings of what must move:
* `full`: everything outstanding (45.3 and 45.4 say "equal to" the required amount);
* `residual`: enough that what stays outstanding is no more than $500,000.

Amounts in whole dollars, from the covered swap entity's side, one direction at a time (see `MTA` for
the direction question).
-/

namespace Margin.CSA

def regMTA : Nat := 500000

/-- The contract elections that matter here. -/
structure Elections where
  mtaVM : Nat
  mtaIM : Nat
  /-- rounding increment (Paragraph 13), at least 1 -/
  inc : Nat
  deriving Repr, DecidableEq

def roundDown (inc x : Nat) : Nat := x / inc * inc

/-- What is still outstanding after the CSAs run on one day: a leg below its MTA moves nothing.
A leg that moves is rounded down in the direction where rounding is down (a VM return). An IM leg
moves in full. -/
def leftover (e : Elections) (vm im : Nat) : Nat :=
  (if e.mtaVM ≤ vm then vm - roundDown e.inc vm else vm) + (if e.mtaIM ≤ im then 0 else im)

/-- Residual reading: compliant if, whenever the rule's test is met, what stays outstanding is at
most $500,000. -/
def residualOK (e : Elections) (vm im : Nat) : Prop := vm + im > regMTA → leftover e vm im ≤ regMTA

/-- Full reading: compliant if, whenever the rule's test is met, nothing stays outstanding. -/
def fullOK (e : Elections) (vm im : Nat) : Prop := vm + im > regMTA → leftover e vm im = 0

theorem roundDown_le (inc x : Nat) : roundDown inc x ≤ x := Nat.div_mul_le_self x inc

theorem leftover_round_lt (inc x : Nat) (h : 0 < inc) : x - roundDown inc x < inc := by
  unfold roundDown
  have := Nat.mod_add_div x inc
  have : x % inc < inc := Nat.mod_lt x h
  rw [Nat.mul_comm]; omega

/-- Residual reading: the two CSA MTAs may add up to $500,002 and no more. (The extra two dollars
come from the CSA triggering at "equals or exceeds" and the rule at "greater than".) Assumes the
rounding increment is no larger than the VM MTA, true of every filed CSA we read. -/
theorem residual_iff (e : Elections) (hinc : 0 < e.inc) (hvm : e.inc ≤ e.mtaVM) (him : 1 ≤ e.mtaIM) :
    (∀ vm im, residualOK e vm im) ↔ e.mtaVM + e.mtaIM ≤ regMTA + 2 := by
  constructor
  · intro h
    apply Nat.le_of_not_lt
    intro hc
    have := h (e.mtaVM - 1) (e.mtaIM - 1)
    simp only [residualOK, leftover, regMTA] at this hc
    have h1 : ¬ (e.mtaVM ≤ e.mtaVM - 1) := by omega
    have h2 : ¬ (e.mtaIM ≤ e.mtaIM - 1) := by omega
    simp only [h1, h2, ite_false] at this
    omega
  · intro hs vm im _
    simp only [leftover, regMTA] at *
    have hr := leftover_round_lt e.inc vm hinc
    split <;> split <;> omega

/-- The filed elections ($250k + $250k, $10k rounding) pass under the residual reading. -/
def filed : Elections := ⟨250000, 250000, 10000⟩

theorem filed_residual : ∀ vm im, residualOK filed vm im :=
  (residual_iff filed (by decide) (by decide) (by decide)).2 (by decide)

/-- Under the full reading the same elections fail: VM of $499,999 and IM of $2 meet the rule's test;
the VM moves (rounded down to $490,000), the IM doesn't. -/
theorem filed_full_fails : ¬ fullOK filed 499999 2 := by
  simp [fullOK, leftover, filed, roundDown, regMTA]

/-- And under the full reading no IM MTA above $1 is safe, whatever the VM terms are. -/
theorem full_needs_zero_im_mta (e : Elections) (him : 2 ≤ e.mtaIM) : ¬ fullOK e regMTA 1 := by
  intro h
  have := h (by simp [regMTA])
  simp only [leftover] at this
  have : ¬ (e.mtaIM ≤ 1) := by omega
  simp_all

/-- A single $500,000 VM MTA (one filed CSA elects it for both parties) leaves no room for any IM
MTA under either reading. -/
theorem vm500_breaks (k : Nat) (hk : 3 ≤ k) : ¬ residualOK ⟨500000, k, 10000⟩ 499999 (k - 1) := by
  simp only [residualOK, leftover, regMTA]
  have h1 : ¬ (500000 ≤ 499999) := by decide
  have h2 : ¬ (k ≤ k - 1) := by omega
  simp only [h1, h2, ite_false]
  omega

end Margin.CSA
