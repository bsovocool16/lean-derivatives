import Derivatives.ISDASpecSearch

/-!
# Witness histories from the spec–compiler comparison

Each history below exposed a difference between the independent spec (`ISDASpec.lean`) and the
compiler before the fix noted. Each theorem checks, by evaluation in the kernel, that the two now
permit the same outcomes. The last one also checks that the new open point, a one-sided same-day
failure, gives two different permitted outcomes.
-/

namespace Derivatives
namespace ISDA
namespace SpecRegress
open Compiler SpecSearch SpecCompare

def agree (t : Terms) (h : Nat) (es : List Dated) : Bool :=
  sameSet (Spec.permitted (toSpec t book (inp h) es)) (compilerOutcomes t book (inp h) es)

/-- Compiler bug 1 (5(c)(ii)): an Illegality that is also an illegality-type Additional Termination
Event, with no failure it caused, is treated as the Termination Event, so no Illegality designation
is valid. -/
theorem w1_5cii_without_failure :
    agree terms3 9 [⟨1, .illegality .b [1, 2, 3]⟩, ⟨1, .ate 0⟩, ⟨5, .designate .b .illegality⟩] = true := by
  decide +kernel

/-- Compiler bug 2 (Unpaid Amounts): amounts held back by 2(a)(iii) are the netted amounts 2(c)
would have required, not the gross flows. -/
theorem w2_unpaid_net :
    agree { ates := [⟨[.b], false⟩], ceum := [.a, .b] } 5 [⟨1, .miss .b false⟩, ⟨1, .notice .b⟩, ⟨3, .designate .a .eod⟩] = true := by
  decide +kernel

/-- Compiler bug 3 (Unpaid Amounts as at the ETD): a cure after the Early Termination Date does not
reduce Unpaid Amounts. -/
theorem w3_cure_after_etd :
    agree {} 7 [⟨1, .miss .b false⟩, ⟨1, .notice .b⟩, ⟨5, .cure .b⟩, ⟨3, .designate .a .eod⟩] = true := by
  decide +kernel

/-- Compiler bug 4 (5(a)(i) timing): the Event of Default exists at the start of the second day after
notice, so it suspends that day's payment even with "Potential Event of Default" deleted. -/
theorem w4_eod_start_of_day :
    agree { noPEoD := true } 7 [⟨1, .miss .b false⟩, ⟨1, .notice .b⟩, ⟨3, .designate .a .eod⟩] = true := by
  decide +kernel

/-- Compiler bug 5 (6(a) "continuing"): once the failure is remedied, the Event of Default no longer
continues and 6(a) gives no right. -/
theorem w5_cure_ends_eod :
    agree {} 7 [⟨1, .miss .b false⟩, ⟨1, .notice .b⟩, ⟨4, .cure .b⟩, ⟨5, .designate .a .eod⟩] = true := by
  decide +kernel

/-- **New open point.** B alone fails on day 1. If the 2(a)(iii) condition counts a failure earlier the
same day, A's day-1 obligation was suspended; if it is tested at the start of the day, A owed and
paid. The spec permits both, and they give different close-out amounts, so the compiler's ambiguity
is real even without a mutual failure. -/
theorem w6_one_sided_same_day :
    agree {} 5 [⟨1, .miss .b false⟩, ⟨1, .notice .b⟩, ⟨3, .designate .a .eod⟩] = true ∧
    (Spec.permitted (toSpec {} book (inp 5) [⟨1, .miss .b false⟩, ⟨1, .notice .b⟩, ⟨3, .designate .a .eod⟩])).length = 2 := by
  decide +kernel

end SpecRegress
end ISDA
end Derivatives
