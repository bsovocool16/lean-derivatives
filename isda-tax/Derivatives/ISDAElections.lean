import Derivatives.ISDATimeline

/-!
# ISDA 2002: running the model on real Schedule elections

`Elections` holds the Part 1 / Part 5 elections that `tools/edgar_extract.py` reads from filed
Schedules (never the text). `hits` runs the model's own functions on them (`designators`,
`hierarchy`, `aetDate`, the timeline game) and lists which findings the election set actually
triggers. The finding codes match `FINDINGS-ISDA.md`.
-/

namespace Derivatives
namespace ISDA
namespace Elections

/-- Which parties an election applies to. `unknown` when the parse was unclear. -/
inductive PSet | none | a | b | both | unknown
deriving DecidableEq, Repr

def PSet.parties : PSet → List Party
  | .a => [.a] | .b => [.b] | .both => [.a, .b] | _ => []

structure Elections where
  aet : PSet
  ceum : PSet
  crossDefault : PSet
  ate : PSet                 -- union of the Affected Parties of the Additional Termination Events
  ateJoint : Bool := false   -- some single ATE has two Affected Parties
  ateRegulatory : Bool       -- an ATE keyed to illegality / change in law / regulatory events
  s2aiiiModified : Bool          -- any modification of 2(a)(iii)
  s2aiiiTimeLimit : Bool := false -- the suspension is time-limited (cures I12)
  s2aiiiNoPEoD : Bool := false    -- Potential Event of Default deleted from (1) (cures I11)
  setOffDisapplied : Bool
  fxDisruption : Bool := false   -- an FX Confirmation using Disruption Events / Fallbacks
deriving DecidableEq, Repr

/-- The findings an election set triggers, computed with the model's functions. -/
def hits (e : Elections) : List String := Id.run do
  let mut out : List String := []
  let ateParties := e.ate.parties
  -- I10 / T1 / T2: one circumstance that is both B's Event of Default and an ATE gives B a
  -- designation right only if B is among the ATE's designators, i.e. a joint (two-Affected-
  -- Party) ATE.
  let joint := if e.ateJoint then [Party.a, .b] else []
  let raceLive := joint.any fun d => (designators (.te .additional joint)).contains d
  if raceLive then out := out ++ ["I10", "T1", "T2"]
  -- T1x: a weaker cross-event race. Under a one-Affected-Party ATE, the Non-affected Party may
  -- designate. If that party is itself in default at the time, it can pre-empt the other side's
  -- 6(a) right and close out on its own valuation.
  if ateParties.any (fun ap => (designators (.te .additional [ap])).contains ap.other) then
    out := out ++ ["T1x"]
  -- I5: an ATE that can coincide with an Event of Default keeps both heads under 5(c).
  let overlap := ateParties.any fun d =>
    (hierarchy .residual false [.eod .misrepresentation d, .te .additional ateParties]).length > 1
  if overlap then out := out ++ ["I5"]
  -- I6: an illegality-type ATE is where the two readings of 5(c)(ii) diverge.
  if e.ateRegulatory && ateParties.any (fun d =>
      hierarchy .exclusive true [.te (.illegality false) [d], .eod .failureToPay d, .te .additional ateParties] !=
      hierarchy .residual true [.te (.illegality false) [d], .eod .failureToPay d, .te .additional ateParties]) then
    out := out ++ ["I6"]
  -- I7: CEUM elected for both parties leaves no designator after a two-party CEUM.
  if e.ceum == .both && designators (.te .creditEventUponMerger [.a, .b]) == [] then out := out ++ ["I7"]
  -- I9 / T3: AET elected: the creditor-petition AET date relates back before the Event of Default.
  if e.aet.parties.length > 0 && aetDate 4 none 0 16 == some 0 then out := out ++ ["I9", "T3"]
  -- I11, I12 and I15 are structural: they hold for every Schedule that leaves 2(a)(iii) and Unpaid
  -- Amounts as printed. Deleting "Potential Event of Default" from 2(a)(iii)(1) removes the
  -- same-day circularity (I11), and a time limit on the suspension cures the flawed asset (I12).
  if !e.s2aiiiNoPEoD then out := out ++ ["I11"]
  if !e.s2aiiiTimeLimit then out := out ++ ["I12"]
  out := out ++ ["I15"]
  -- T4: the race matters for set-off only if 6(f) is left in place.
  if raceLive && !e.setOffDisapplied then out := out ++ ["T4"]
  -- Protocol Annex 5 (I16): FX Confirmations using Disruption Events.
  if e.fxDisruption then out := out ++ ["I16"]
  return out

/-- A two-party ATE triggers the race; a one-party ATE does not (only the Non-affected Party may
designate under it, and it already holds 6(a)). -/
theorem race_needs_two_party_ate :
    (hits { aet := .none, ceum := .none, crossDefault := .none, ate := .both, ateJoint := true, ateRegulatory := false,
            s2aiiiModified := false, setOffDisapplied := false }).contains "T1" = true ∧
    (hits { aet := .none, ceum := .none, crossDefault := .none, ate := .b, ateRegulatory := false,
            s2aiiiModified := false, setOffDisapplied := false }).contains "T1" = false := by decide

end Elections
end ISDA
end Derivatives
