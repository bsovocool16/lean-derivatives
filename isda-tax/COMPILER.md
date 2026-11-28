# An ISDA compiler: executing a 2002 Master Agreement from its Schedule

We wanted to see whether a negotiated ISDA relationship could run on its own: take a Schedule's
elections and the trades, feed in what happens day by day, and have a program say at every point
where the parties stand and, at the end, who pays whom. It can, for the computational core. It also
refuses to continue at exactly the points where the printed form gives no answer. On real Schedules
those points come up often enough to matter.

## What the compiler does

`compile terms trades readings` (`Derivatives/ISDACompiler.lean`) turns a Schedule's
elections and a book of trades into a program. The program reads a dated event stream: missed
payments, notices of failure, cures, creditor petitions and voluntary bankruptcy, Additional
Termination Events, Credit Events Upon Merger, Illegalities, and notices designating an Early
Termination Date. Each day it reports:

* who is in Potential Event of Default and who is in Event of Default (5(a)(i) with its notice and
  one-day cure, and 5(a)(vii) with the 15-day rule for creditor petitions);
* whose payments are suspended under 2(a)(iii), honouring a Schedule's time limit or its deletion of
  "Potential Event of Default";
* whether an Illegality Waiting Period is running, and which payments 5(d) defers;
* who may designate, and by which route (6(a), CEUM, Illegality, each Additional Termination Event);
* the Early Termination Date, including Automatic Early Termination and its relation back to the
  petition date.

Payments are netted under 2(c), per trade or across trades where Multiple Transaction Payment Netting
applies. When the run ends, the program computes the 6(e) amount and its direction from each party's
Close-out Amounts (an input) and the Unpaid Amounts it has tracked, and applies 6(f) set-off where it
is available. All of the clause logic is the existing model in `ISDA.lean`, called directly.

Where the form gives no answer, the program does not choose:

| Situation | What the program does | Reading that lets it continue |
|---|---|---|
| Both parties miss unnetted payments on the same day (2(a)(iii) circularity) | halts: `mutualNonPayment` | `mutualReading := startOfDay` (both are in Potential Event of Default) |
| Two valid notices on the same earliest day name different bases | halts: `sameDayConflict`, listing the bases | none: the form has no tie-break |
| An Illegality causes a missed payment while an illegality-type ATE has occurred (5(c)(ii)) | halts: `hierarchy5cii` | `h5cii := exclusive` or `residual` |
| CEUM affects both parties | refuses the designation and records `ceumNoDesignator` | none: the form gives nobody the right |
| An AET date relates back before a designation already made | continues, and warns `superseded` and `lookBackPayments` | not needed: the earliest date wins, and 6(e)(iii) adjusts |

## What is proved

The compiler's theorems are in `ISDACompiler.lean`: 15 of them, no unproved steps, and no axioms
beyond Lean's standard three.

* **Determinism up to listing order** (`run_congr`). The whole report depends only on which events
  happen on which day, not on the order in which they are listed. Each day's events are read only
  through membership tests (`facts_congr`).
* **At most one Early Termination Date** (`resolve_le`, `resolve_conflict`). The chosen date is on or
  before every valid candidate and any earlier date. If the earliest candidates disagree on the
  basis, the program halts instead of choosing one.
* **The close-out is the model's 6(e)** (`closeOut_agrees`), so it inherits totality
  (`closeOut_total`): either nothing is owed, or one positive payment goes one way.
* Worked runs check the behaviour end to end. A default with notice and no cure terminates on the
  first day A may designate. Mutual non-payment halts without a reading and runs with one. Multiple
  Transaction Payment Netting removes the circularity. CEUM for both parties records the gap. AET
  supersedes an earlier designation and flags the payments made in the look-back window.

## Running it on the 199 real Schedules

`tools/compiler_battery.py` compiles each 2002-form Schedule from `edgar/elections.csv` and runs 600
generated event streams against it (`ISDABattery.lean`). Half are random mixes of defaults, notices,
cures, Termination Events, merger events, Illegalities, petitions and designations. Half are
best-response streams, in which every party designates by every route every day and the compiler
accepts only what it has the right to do. Each party is held to its first valid notice of a day. The
book is two swaps on which both parties owe on the same days. That makes cross-trade obligations, and
hence the mutual-non-payment question, common by design. 119,400 runs took about two minutes.

| | Random streams | Best-response streams |
|---|---|---|
| Runs | 59,700 | 59,700 |
| Run clean (no halt, no gap) | 54,345 (91.0%) | 53,652 (89.9%) |
| Halt: mutual non-payment | 4,367 | 3,640 |
| Halt: same-day conflicting notices | 6 | 608 |
| — default route against a one-party Termination Event | 3 | 441 |
| — default route against a two-party Termination Event | 0 | 12 |
| — two Termination Event routes against each other | 3 | 153 |
| Halt: 5(c)(ii) reading | 12 | 0 |
| Gap: CEUM with two Affected Parties | 970 | 1,947 |
| Warning: AET superseded a designation | 26 | 40 |

Across the 199 Schedules, the number on which each outcome can be reached:

| Outcome | Schedules |
|---|---|
| Mutual non-payment halt | 197 (all but the two that delete "Potential Event of Default") |
| Same-day conflict: default against a one-party Termination Event | 124 |
| Same-day conflict: two Termination Event routes | 103 |
| Same-day conflict: default against a two-party Termination Event | 2 |
| CEUM gap | 87 |
| 5(c)(ii) halt | 10 |
| AET supersession | 4 |

With the two available readings supplied (start-of-day for mutual non-payment, residual for
5(c)(ii)), 98.4% of random runs and 95.6% of best-response runs complete. Everything that still stops
is a same-day conflict or the CEUM gap, the two places where the form gives no answer under any
reading.

Two observations from the runs:

* **Under best responses, the race shows up as the halt.** When both parties act on the first day
  they can, the conflict between the default route and a one-party Termination Event occurs on 124
  of 199 Schedules. That is the cross-event race (T1x) in a form a machine cannot get past.
* **The 5(c)(ii) question disappears under best responses.** The party entitled to designate under
  the Termination Event does so on the day it occurs, before the Illegality causes a missed payment.
  So the ambiguity only bites when parties wait.

## What "self-executing" would need beyond this

The compiler executes everything in the form that is arithmetic or a date rule. To run without
people, it would need four more things.

1. **Event oracles.** Feeds for payments made (trivial on a shared ledger), for notices (Section 12
   sets out which delivery methods count and when a notice is effective), for bankruptcy filings and
   dismissals (court dockets), and for ratings (agency feeds). Cross-Default would need the parties'
   other debt and the Threshold Amount, which no public feed provides.
2. **Valuation oracles.** The Close-out Amount is a good-faith, commercially reasonable
   determination by the Determining Party. A machine can only replace it with an agreed price source
   or model. That is a change to the contract, not an execution of it.
3. **Choices that stay with the parties.** Designating an Early Termination Date is an option, not
   an obligation. The program can show who may act and carry out a designation. It cannot decide
   that a party should designate. The same goes for consenting to a transfer under 6(b)(ii).
4. **Judgment calls.** "Materially weaker" (CEUM), "reasonable efforts" (Force Majeure and the transfer
   rules), the materiality of a misrepresentation, and whether an event is an Illegality at all are
   questions of fact and law, not computation.

Two features of the form cut against real-time execution even with all four. AET's relation back
means the termination date can only be known up to 15 days after it occurs, so a self-executing
system must be able to unwind payments (the 6(e)(iii) adjustment). And the ambiguities above must be
settled before the contract can run. The compiler's halts amount to a list of elections a Schedule
would need in order to be executable:

* a reading for mutual non-payment, or Multiple Transaction Payment Netting across all trades, or
  deletion of "Potential Event of Default" from 2(a)(iii)(1);
* a tie-break for notices that take effect on the same day under different bases (for example,
  default route first);
* who may designate when CEUM affects both parties;
* a reading of 5(c)(ii) for any illegality-type Additional Termination Event.

Some real Schedules already contain the first of these. None that we read contains the other three.

## What "compiles" means: the text as a relation (`ISDAExplore.lean`)

For a given history, the form usually fixes a single outcome: the Early Termination Date and the
6(e) payment. At a few points it does not. We therefore model the text as a relation, `Permits`:
an outcome is permitted if some way of resolving the open points, consistent with the text, leads
to it. Each open point gets its set of resolutions from the clause-level results in `ISDA.lean`:

* **Mutual non-payment:** the two static fixed points, A defaulted or B defaulted, plus the
  start-of-day reading in which both are in Potential Event of Default.
* **5(c)(ii):** the exclusive reading and the residual reading.
* **Same-day notices on different bases:** one resolution per basis among the earliest
  candidates.

A Credit Event Upon Merger affecting both parties is not an open point. The text determines the
outcome there: nobody may designate. That is a gap in the bargain, not an ambiguity.

The explorer (`Prog.explore`) follows every resolution and compares the outcomes. Proved, using
only Lean's standard axioms:

* **Sound, unique case** (`explore_unique_sound`). A `unique o` verdict is permitted, and every
  permitted outcome equals `o`.
* **Sound, ambiguous case** (`explore_ambiguous_sound`). An `ambiguous o₁ o₂` verdict comes with two
  permitted outcomes that differ. Every halt is real, and the two witnesses are attached.
* **Complete** (`explore_complete`, `mem_runAll`). Every permitted outcome is one the explorer
  finds. It never returns `empty` (`explore_nonempty`).
* **Total with the four elections** (`explore_total`). Once the Schedule supplies a mutual
  non-payment rule, a 5(c)(ii) reading, a same-day tie-break and a designator for a two-sided CEUM
  (`Elections4`), every day has exactly one resolution, and every history has a unique outcome.
* **Deterministic** (`explore_congr`). The verdict depends only on which events happen on which day.

The main result, restated: for every history, the explorer returns either the unique outcome the
text permits, or two different permitted outcomes. With the four elections it always returns the
unique one.

### Rerun on the 199 Schedules (`EXPLORE=1 tools/compiler_battery.py 300`)

We ran the same 119,400 histories, comparing the first compiler's eager halts with the explorer's
verdicts.

| | Histories |
|---|---|
| Eager halts | 8,633 |
| — real (the explorer finds two different permitted outcomes) | 5,499 |
| — spurious (every resolution ends the same way) | 3,134 |
| Mutual non-payment: real / spurious | 4,875 / 3,132 |
| Same-day notices: real / spurious | 614 / 0 |
| 5(c)(ii): real / spurious | 10 / 2 |
| Ambiguous with no eager halt | 0 |
| Not unique once the four elections take their default values | 0 |

So about a third of the eager halts were premature. Almost all were mutual non-payments that the
parties later cured, or that never led to a termination: who defaulted that day turned out not to
matter. Same-day conflicting notices always matter. With the four elections at their default
values (start-of-day, residual, default route first, either party), every one of the 119,400
histories has a unique outcome, as `explore_total` requires. Real ambiguities still reach every one
of the 199 Schedules (mutual non-payment on 197, same-day notices on 165, 5(c)(ii) on 10).

### What this does not show

The relation and the explorer share the deterministic part of each day (`stepWith`): payments,
cure periods, Events of Default, rights to designate. Only the resolutions at the open points come
from separate clause-level results. So these theorems prove that the compiler halts exactly when
the outcome depends on how the known open points are resolved. They cannot show that our list of
open points is complete. A fifth ambiguity in the text would need a specification written
independently of the compiler. Comparing the two would then turn up any history where they
disagree. That is the natural next step.

## An independent specification, and what comparing it found (`ISDASpec.lean`)

To check whether the list of open points was complete, we wrote a second description of the
default and termination core, separately from the compiler. It shares the input data types and no
functions. It is declarative. A *world* says, day by day, whether each party's obligation is due,
together with a reading of each phrase the text leaves open. Each clause is a predicate the world
must satisfy: 2(a)(iii), 2(c), 5(a)(i), 5(c)(i)–(ii), 5(d), 6(a), 6(b)(iv), 6(c) and 6(e). The
permitted outcomes are those of every world that satisfies them all. The spec contains no list of
ambiguities. Where the text allows several worlds, it keeps them all.

**Comparison.** `ISDASpecSearch.lean` enumerates three spaces of histories in full and compares the
spec's permitted outcomes with the compiler's (`Prog.outcomes`). The book contains a trade on which
both parties owe on the same day, so 2(c) netting matters.

| Space | What varies | Histories | Bound |
|---|---|---|---|
| 1 | each party's failure (day 1–3), notice (same or next day, or none), cure (+1, +2, +4 days, or none); 6(a) notices by each party on days 2–6 | 49,284, with and without "Potential Event of Default" | 7 days |
| 2 | a one-party or joint Additional Termination Event, Credit Event Upon Merger for either or both parties, a default; notices by each party under every route on days 2–4 | 3,600 × 3 term sets | 5 days |
| 3 | an Illegality, failures it causes, an illegality-type Additional Termination Event; notices under every route | 936 | 9 days |

Before the fixes below, the two disagreed on 4,800 histories. After them, they agree on all
110,304. Each difference is classified, and each is pinned by a theorem in `ISDASpecRegress.lean`
that checks agreement on the witness history in the kernel.

| Difference | Witness | Classification |
|---|---|---|
| The compiler let a party designate on an Illegality that is also an illegality-type Additional Termination Event, when no payment had failed. 5(c)(ii) treats it as the Termination Event unless clause (i) is engaged. | Illegality and ATE on day 1, B designates on Illegality on day 5 | compiler bug, fixed |
| The compiler counted amounts held back by 2(a)(iii) at their gross value. Unpaid Amounts are what would have been payable, which 2(c) nets first. | B fails on day 1 with notice, A designates on day 3 | compiler bug, fixed |
| The compiler let a cure after the Early Termination Date reduce Unpaid Amounts, which are measured as at that date. | B fails on day 1, cures on day 5, A designates on day 3 | compiler bug, fixed |
| The compiler recorded the Event of Default after that day's payments. It exists from the start of the second day after notice, so it suspends that day's payment. This shows up only where "Potential Event of Default" is deleted. | the same history with "Potential Event of Default" deleted | compiler bug, fixed |
| The compiler kept an Event of Default alive after the failure was cured. 6(a) requires it to be "continuing". | B fails, notice, cure on day 4, A designates on day 5 | compiler bug, fixed |
| The spec treated a missed payment that 5(d) had deferred as a failure engaging 5(c)(i). Nothing was due, so nothing failed. | Illegality, missed payment and ATE all on day 1 | spec bug, fixed |
| The spec counted 5(d)-deferred amounts gross. Like any required payment, they are netted first. | (found while fixing the row above) | spec bug, fixed |
| **A same-day failure by one party.** If the 2(a)(iii) condition counts a failure earlier the same day, the other party's same-day obligation was suspended. If it is tested at the start of the day, that obligation was due. The two readings give different close-out amounts. | B alone fails on day 1, A designates on day 3: two outcomes (`w6_one_sided_same_day`) | **new open point**, added to the compiler |

The new open point generalizes the mutual non-payment point. That point was the special case in
which both parties fail and the same-day reading has two fixed points. Together they are one
question: does "has occurred" in 2(a)(iii)(1) include a failure earlier the same day? The compiler
now carries that reading once per contract, as the spec does, along with the fixed-point choice when
both fail. The compiler's 5(c)(ii) reading is likewise fixed once per contract.

**After the fixes**, the 199-Schedule battery (119,400 histories) gives these counts:

| | Histories |
|---|---|
| Ambiguous (two different permitted outcomes) | 18,813 |
| — at a point the first compiler also stopped at | 5,079 |
| — at the new same-day point, which the first compiler passed over | 13,734 |
| First-compiler stops that were premature | 3,554 |
| Not unique once the four elections take their default values | 0 |

The same-day reading is the most common open point in practice: it arises whenever a payment is
missed, not only when both parties miss. The elections that close it are the same as before. A
Schedule that fixes the reading of "has occurred", or deletes "Potential Event of Default", removes
it.

**What is proved and what is checked.** Proved in Lean, using only the standard axioms: the
compiler is sound and complete with respect to its own relation over its open points
(`explore_unique_sound`, `explore_ambiguous_sound`, `explore_complete`). It is total and deterministic
once the four elections are made (`explore_total`, `explore_congr`). The six witness histories agree
with the spec (`ISDASpecRegress.lean`). Checked by exhaustive enumeration, not proved: spec and
compiler permit the same outcomes on all 110,304 histories within the bounds above. Not covered by
the spec: Automatic Early Termination and bankruptcy (their 15-day windows exceed the bounds),
Multiple Transaction Payment Netting, 2(a)(iii) time limits, and set-off. The first, eager compiler
(`ISDACompiler.lean`'s `run`) is kept for reference and still has the five compiler bugs above. The
explorer (`Prog`) is the corrected one.

## Correction: 2(c) netting before the 2(a)(iii) suspension (November 2026)

*Lomas v JFB Firth Rixson* [2012] EWCA Civ 419 (paras 72–79, 113) holds that 2(c) nets amounts
"otherwise payable" whether or not the conditions are met, and that the condition then governs only
the net obligation. There is no netting across dates. The clause model (`netWithConditions`), the
spec (`payable`) and the compiler (`owedWith`) now all net first. On a given date, when both parties
owe on the same Transaction, only the net payer owes anything, and only that net amount can be held
back.

* Spec and compiler still agree on all 110,304 histories, including the book's trade with two-way
  same-day flows (space 1 with and without "Potential Event of Default", spaces 2 and 3).
* The six witness theorems still hold (`ISDASpecRegress.lean`).
* The mutual non-payment point narrows. It now arises only when the two parties' failures fall on
  different Transactions, or on the same Transaction on different dates, where 2(c) does not net.
  A same-Transaction, same-date "mutual" failure resolves to the net payer's failure alone (checked
  directly). The 199-Schedule battery's book has no two-way same-day flows on one Transaction, so its
  counts are unchanged: 18,813 ambiguous histories, of which 18,189 turn on "has occurred" (13,734
  one-sided, 4,455 mutual), 614 on same-day notices and 10 on 5(c)(ii), and none once the four
  elections take default values. Pre-fix results are kept in `diff/pre-lomas/`.

## Limits

The book is synthetic: two swaps, one currency, every day a business day. Schedule elections come
from the heuristic parse described in `edgar/README.md`. A 2(a)(iii) time limit is modelled as 30
days, and an Additional Termination Event whose affected party the parser could not read is treated
as affecting Party B. Payments deferred under 5(d) go to close-out as Unpaid Amounts and are not
demanded again. The counts describe what the form, as modelled, does with these streams. They are
not estimates of how often these events happen in practice.
