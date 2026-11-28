/-!
# Minimum transfer amount

* 12 CFR 45.5(b) (same in 237, 349, 624, 1221): a covered swap entity "is not required to collect or
  post margin ... unless and until the combined amount of initial margin and variation margin that is
  required ... to be collected or posted and that has not yet been collected or posted with respect to
  the counterparty is greater than $500,000."
* 17 CFR 23.152(b)(3), 23.153(c): the same test against the "minimum transfer amount" of 23.151, which
  is $500,000, except that "where a counterparty ... owns two or more separately managed accounts, a
  minimum transfer amount of up to $50,000 may be applied for each separately managed account." The
  bank rules have no separately-managed-account provision.

"Combined amount ... to be collected or posted" mixes two directions. Initial margin cannot be netted
against anything (it goes to a segregated custodian, 23.157, 45.7), so the text admits three readings.
Amounts in whole dollars.
-/

namespace Margin.MTA

/-- What is owed and not yet moved, from the covered swap entity's side. -/
structure Due where
  imCollect : Nat
  imPost : Nat
  vmCollect : Nat
  vmPost : Nat
  deriving Repr, DecidableEq

inductive Reading
  /-- Add every amount, whichever way it moves. -/
  | gross
  /-- Net what moves in to what moves out. -/
  | net
  /-- Test each direction on its own. -/
  | perDirection
  deriving DecidableEq, Repr

def inbound (d : Due) : Nat := d.imCollect + d.vmCollect
def outbound (d : Due) : Nat := d.imPost + d.vmPost

def combined : Reading → Due → Nat
  | .gross, d => inbound d + outbound d
  | .net, d => max (inbound d - outbound d) (outbound d - inbound d)
  | .perDirection, d => max (inbound d) (outbound d)

def mta : Nat := 500000

def mustTransfer (r : Reading) (d : Due) : Bool := decide (combined r d > mta)

/-- The entity must collect $300k of IM and pay $300k of VM. Gross reading: both move. Net reading:
nothing moves (the amounts cancel). Per-direction reading: nothing moves. -/
def split : Due := ⟨300000, 0, 0, 300000⟩

theorem readings_disagree :
    mustTransfer .gross split = true ∧ mustTransfer .net split = false ∧
    mustTransfer .perDirection split = false := by decide

/-- The readings are ordered: net ≤ per-direction ≤ gross. So the gross reading is the strictest,
and whatever must move under the net reading must move under all three. -/
theorem readings_ordered (d : Due) :
    combined .net d ≤ combined .perDirection d ∧ combined .perDirection d ≤ combined .gross d := by
  simp only [combined]; omega

/-- The CFTC separately-managed-account allowance has no cap on the number of accounts. With 11 or
more accounts at $50,000 each, the counterparty can leave more than the $500,000 MTA unmargined. -/
theorem sma_exceeds_mta (n : Nat) (h : 11 ≤ n) : n * 50000 > mta := by
  simp [mta]; omega

end Margin.MTA
