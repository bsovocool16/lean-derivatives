# The bankruptcy-day payment

The solvent party owes the filing party a net payment on the day the filing party files. Is the
payment still owed?

In a US Chapter 11 case it always is, one way or another. In an English court it depends on
something the 2002 Master Agreement never says: at what moment on the due date the 2(a)(iii)(1)
condition is tested. Under one natural reading, the payer decides the answer by choosing when to
pay. The model is `isda-tax/Derivatives/BankruptcyDay.lean` (11 theorems, no `sorry`).

## The model

`Facts` records the forum, whether AET applies to the filer, whether a 2014-amendment Condition
End Date has been fixed, whether another Event of Default was already continuing, the test reading
(`startOfDay`, `atPayment`, `endOfDay`), the intraday order of petition and payment, and what the
payer does (`prompt` termination, `late` termination, or `wait`). `outcome` applies three layers
in turn.

1. **Contract.** AET puts the Early Termination Date just before the petition, so the amount lands
   in the 6(e) close-out. Otherwise, if the condition holds, the amount is owed.
2. **US.** 365(e)(1)(B) strips a suspension that rests on "a case", and 560 shields only
   termination, liquidation, acceleration and netting. A payer who terminates promptly nets the
   amount in the close-out. A payer who waits must pay, and loses the right to terminate late.
3. **England.** The suspension has no end point. A payer who waits keeps the money for good, unless
   a Condition End Date has been fixed.

## Where the courts split

`split_iff` gives the exact boundary. The estate's receipt differs between the two courts if and
only if there is no AET, the condition fails, the payer waits, and no Condition End Date has been
fixed. Three rules produce that boundary, and the courts take opposite sides on each.

| Rule | New York (Peck J.) | London (Court of Appeal) |
|---|---|---|
| Can a suspension that never ends bind the estate? | No. 365(e)(1)(B), and 560 does not cover suspension. *Metavante*, order of 17 Sept 2009 (ECF 5209, 08-13555) | Yes. The suspension is not uncommercial, and the pari passu rule does not apply because no debt existed. *Lomas* [2012] EWCA Civ 419 [62], [92], [98] |
| Must the payer choose to terminate within a time limit? | Yes. Terminate promptly or perform. A termination a year late does not count. *Metavante* bench ruling, 15 Sept 2009 | No. No such term is implied. *Lomas* [39]–[41] |
| Does the parent's earlier filing count against the subsidiary? | Only as "a case" that protects the subsidiary. *BNY Corporate Trustee*, 422 B.R. 407, 419–20 | Yes, regardless of the subsidiary's position. *Lomas* [93] |

`lbsf_two_courts` runs the facts. Lehman Brothers Special Financing (LBSF) is the debtor in both
cases. Its parent, Lehman Brothers Holdings (LBHI), filed first, and neither counterparty paid or
terminated. Change only the forum and the result flips. New York ordered Metavante to pay
(`paid`), and London let Carlton keep the £2.65m (`never`). *Pioneer v Cosco*, the third appeal
in *Lomas*, had AET and came out `closeOut`. The 2d Circuit's 2020 *Bank of America* decision
(970 F.3d 91) widened 560 to cover distribution priority, but it said nothing about suspension.

## Why no Lehman court decided the filing-day question

`prior_default_moots_clock`: while an earlier Event of Default continues, neither the test
reading nor the intraday order changes the result in either court. For every LBSF payment,
LBHI's 15 September petition was that earlier default. So *Lomas* [21] (a sum due before the
default stays payable) was never put to work within a single day.

## The live gap

`gap_readings` fixes the debtor as a single entity with no earlier default, no AET and no time
limit, in an English court, with a payer who waits. The three readings then give three answers.

* `startOfDay`: owed, whatever the order.
* `atPayment`: owed if the payer pays before the petition, kept for good if the petition comes
  first.
* `endOfDay`: kept for good, whatever the order.

**Exploit E1, the payer's clock (`payer_clock_exploit`).** Under the at-payment reading the payer
sets the order by choosing when to pay. A payer who expects the petition today holds the payment
back until afterwards and keeps the whole amount. The payer controls this input, and it moves
value to the payer every time.

**Patch P1 (`start_of_day_patch`).** Test 2(a)(iii)(1) as at the start of the due date. Whoever
moves first that day, the outcome is the same, and it matches *Lomas* [21]. This is the reading
that also removed the mutual non-payment circularity (finding I11).

**Trap T1, the debtor's calendar (`debtor_calendar_trap`).** Under the end-of-day reading, a debtor
that files on a day when it is due a net payment loses that payment. Filing the next day keeps it.
The debtor's own counsel picks the date.

**Trap T2, waiting in New York (`us_wait_trap`).** A US payer gains nothing from the clock. If it
waits, it pays anyway, as Metavante did, with default interest. Only a prompt termination gets it
close-out netting.

Drafting closes the whole gap. `aet_closes`: with AET, both courts give `closeOut` on any facts.
`time_limit_bounds`: with a Condition End Date, the payer's gain shrinks to time value.
`us_always_reaches`: in Chapter 11 the estate always receives the value.

## How often filed Schedules hit it

The 199 filed 2002 Schedules from EDGAR were matched on the Part 4 governing-law election, reading
the election only. 162 choose New York law, 19 choose English law, and 18 could not be read. Of
the 19 English-law Schedules, one elects AET and none time-limits 2(a)(iii). The remaining 18 sit
inside the gap whenever an English court decides the suspension. The earlier finding that a
same-day bankruptcy widens "has occurred" to all 199 Schedules still holds for the contract text.
For value, it bites only where English insolvency law decides, which here means those 18.

## Sorting

* **Resolvable by drafting:** the clock (P1), and the forum split itself (AET, or the 2014
  amendment with its notice).
* **Irreducible on current authority:** which reading of the test an English court would adopt
  within a single day. *Lomas* [21] fixes the rule for "before the default" but not the clock.
* **By design:** the forum split. Each court applies its own insolvency policy, and both apply it
  consistently.
