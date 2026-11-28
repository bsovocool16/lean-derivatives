# ISDA 2002 Master Agreement: first formalization findings

Scope: the printed 2002 ISDA Master Agreement and Schedule, plus the 2003 2002 Master Agreement Protocol.
The Lean model is on Ben's Mac (lean/Derivatives/Derivatives/ISDA.lean). It has 33 theorems with no `sorry`.
Paraphrase and section citations only: no ISDA text is reproduced, and the source PDFs stay local and out of git.
Simplifications: two parties, every day a business day, Close-out Amounts taken as inputs, no §9(h) interest, no CSA.
Not reviewed by a lawyer.

## Properties proved
- **Totality of §6(e):** after a single Early Termination Date, §6(e) yields either nothing or exactly one
  positive payment, in one direction. Every scheduled payment is either an Unpaid Amount or inside the Close-out
  Amount, never both and never neither.
- **Two Affected Parties:** when the two parties' figures tie, the labels "X" and "Y" are undefined, but it doesn't
  matter which party gets which. When the valuations mirror each other, the two-party formula reduces to the
  one-party formula.
- **Netting and set-off:** §2(c) netting and §6(f) set-off both preserve the net position.

## Gaps, conflicts and races (most interesting first)
1. **Who moves first decides the measure.** Take one set of facts that is both an Event of Default by B and an
   Additional Termination Event with two Affected Parties. A, as Non-defaulting Party, can close out everything on its
   own valuation. B, as an Affected Party, can designate first on the split-the-difference basis, which also removes
   A's §6(f) set-off. In the worked example B pays 100 if A moves first and 80 if B does. Neither §5(c) nor §6 ranks the
   two routes.
2. **§5(c) is not total.** It resolves only overlaps involving Illegality or Force Majeure. An event that is both an
   Event of Default and another Termination Event keeps both characterizations.
3. **§5(c)(ii) can be read two ways.** Take an Illegality that causes a payment failure and is also an ATE. Under one
   reading the Illegality and the ATE both stand; under the other only the ATE does. The choice changes the Waiting
   Period, who may designate, the mid-market valuation and which Transactions are Affected.
4. **Credit Event Upon Merger with two Affected Parties: nobody can designate.** The right belongs to the
   Non-affected Party, which exists only when there is a single Affected Party. The form handles this case for ATEs
   but not for CEUM.
5. **Automatic Early Termination reaches back about 15 days.** On a creditor's petition, the Early Termination Date
   is fixed at the moment before filing, but the Event of Default arises only once the petition stays undismissed for
   15 days. Performance in between turns out not to have been due, and an ETD designated in that window on other
   grounds has no Transactions left to terminate. Separately, AET never fires on bankruptcy limbs (2), (7) or (9).
6. **Mutual non-payment makes §2(a)(iii) circular.** If both parties fail to pay amounts that aren't netted, reading
   the conditions as simultaneous gives two consistent states and no symmetric one. In each, exactly one party is the
   defaulter, and the text doesn't say which. Testing the conditions at the start of the day resolves this: both are
   then in Potential Event of Default.
7. **The flawed asset (known).** Suspension under §2(a)(iii) has no time limit. Case law and ISDA's later amendment
   on this need citation checking.
8. **An unpaid Early Termination Amount from an Illegality is never folded into a later close-out.** Limb (c) of
   Unpaid Amounts picks it up only when the later close-out follows an Event of Default, a CEUM or an
   all-Transactions ATE.
9. **Protocol interactions.** Annex 5 (1998 FX Definitions) treats an event that is also a Disruption Event as not
   an Illegality. That removes the §5(c)(i) protection, so a payment failure caused by it can again be an Event of
   Default, while the No Fault Termination fallback treats the same event as an Illegality for §6. Annex 10 (bond
   options) treats a failure to deliver as a narrow Termination Event, but the same failure is also a §5(a)(i) Event of
   Default, which lets the other side terminate everything. One exclusion (of §6(b)(iii)) appears to be carried over
   from the 1992 form and has no effect.

Smaller points: the "all Transactions are Affected" qualifier has no effect for CEUM and ATE under the printed
definitions. §6(f) lets the electing party set off against its own good-faith estimate of an obligation that hasn't
yet been ascertained.

## Next
(a) A day-by-day timeline model that runs grace periods, Waiting Periods, AET and §2(a)(iii) together, with an
exhaustive search for schedules that produce two Early Termination Dates. (b) Negotiated Schedules from EDGAR exhibits,
to see which gaps real elections actually hit. Findings 1, 2 and 4 depend on elections.
