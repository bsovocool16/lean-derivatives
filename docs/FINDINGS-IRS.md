# Interest-rate swap confirmations: from trade terms to the close-out payment

`isda-tax/Derivatives/IRS.lean` adds the layer the 2002 model was missing. Until now a trade was
a list of dated cash flows, and each party's Close-out Amount was simply an input. The new module
starts from a plain fixed/floating swap confirmation, generates its flows, values them, and passes
the result through the existing 6(e) function. It has 39 theorems, no `sorry`, and uses only
Lean's standard axioms.

## The pipeline

A `Confirm` holds the economic terms that a confirmation under the 2006 ISDA Definitions sets:
Notional Amount, Fixed Rate Payer, Fixed Rate, Spread, a Day Count Fraction for each leg
(Section 4.16: Actual/360, Actual/365 (Fixed), 30/360, 30E/360), Calculation Periods and Payment
Dates generated from an Effective Date, Termination Date, roll day, calendar and Business Day
Convention (Section 4.12), the negative-rate method (Section 6.4), and the rounding reading
(Section 8.1). `Confirm.trade` turns it, with the fixings, into the `Compiler.Trade` that the 2002
compiler already runs.

The worked example is a USD 10m two-year swap: A pays 4% semiannually on 30/360, B pays the
floating rate quarterly on Actual/360, with a month-end roll and Modified Following. With flat 3.80%
fixings and an Event of Default by B on 1 December 2026, three fixed payments of USD 200,000 remain
against six floating payments totalling USD 578,444.45, and A owes USD 21,555.55. Lean checks the
whole chain, from confirmation to payment, by `decide`.

On the valuation side, `bookOf` builds each Terminated Transaction's Close-out Amount from a
mid-market curve plus whatever cost the Determining Party adds, and fills Unpaid Amounts from the
flows that fell due on or before the Early Termination Date.

## The baseline: termination at mid is value-neutral

`mid_neutral`: with no bid/offer, the 6(e) payment equals the value of every outstanding flow of
every Terminated Transaction, each counted once (past-due flows at face, future flows at mid).
Terminating a swap creates and destroys nothing. So every dollar by which a real close-out departs
from mid comes from a choice the Determining Party made. `eta_shift` shows each such dollar lands
in the Determining Party's favour, one for one. The rest of the module pins down those choices.

## Exploits

**E1. Grouping.** The 2002 Close-out Amount may be determined for each Terminated Transaction or
for any group of them. A replacement trade costs bid/offer on the risk it puts back on, and
charging bid/offer on a group means charging it on the group's net risk. `grouped_between` proves
the total charge for any grouping lies between the charge on the book's net risk and the charge on
every trade taken alone. The Determining Party chooses where in that range to land.
`offsetting_pair` puts a number on it: a pay-fixed and a receive-fixed swap on identical terms have
no net risk and cost nothing to replace together, yet valued one by one they cost twice the
bid/offer of either. This is the shape of the dealer/end-user and bid/offer-versus-mid fights in
the Lehman close-out litigation.

*Patch:* charge bid/offer once, on the net risk of all Terminated Transactions, however they are
grouped for valuation. `patched_grouping_invariant` proves the charge then depends only on which
trades were terminated.

**E2. Valuation dates.** The Close-out Amount is determined as of the Early Termination Date or,
if that would not be commercially reasonable, as of a later date or dates. A date for each group
lets the Determining Party take each group at its best moment. `per_trade_dates_dominate`: dates
per trade never give less than one date for the book. `hedged_pair_range`: for a perfectly hedged
pair, one date gives zero, while dates per trade give the rise of one leg plus the fall of the
other over the window. That is never negative, and it is positive whenever the market moved at all.
In the worked example, a market that rises 30 and falls back turns a flat book into a claim of 30.

*Patch:* one valuation time for all Terminated Transactions (`one_date_hedged_zero`).

Both exploits are policed today only by the commercial-reasonableness standard. The theorems show
how much a standard is being asked to police: anything up to the book's gross bid/offer plus the
market's range over the valuation window.

## By design

**Defaulting costs both bid/offers.** `defaulter_pays_both_spreads`: for the same book at the same
mid value, the payment to A when B defaults exceeds the payment to A when A defaults by both
parties' replacement costs combined. The Non-defaulting Party is made whole for its own cost of
replacing the trades, which is the point of the 2002 measure. One consequence is that the same
swap settles at different amounts depending on whether the survivor is a dealer, which can hedge
near mid, or an end user, which pays the full spread. With two Affected Parties
(`two_affected_spreads`), each party's cost enters at half weight and in opposite directions, so
the party with the wider spread gains half the difference.

## Traps in the confirmation

**A floored loan hedged under the default negative-rate method.** A borrower pays the index,
floored at zero, plus a margin, and hedges by paying fixed on a swap. Under the Negative Interest
Rate Method, which applies unless the confirmation elects otherwise, the borrower pays a negative
floating amount away on the swap and gets no benefit on the loan. `loan_hedge_nirm`: the all-in
cost is fixed plus margin plus the negative part of the index, and equals fixed plus margin exactly
when the index is non-negative. Electing the Zero Interest Rate Method fixes this (`loan_hedge_zirm`)
only when the swap has no spread, because that method floors index plus spread rather than the
index. With any spread, some index level breaks the hedge (`loan_hedge_zirm_spread`).

**30/360 is not additive.** Under 30/360 a 31st at the end of a period becomes the 30th only when
the period began on the 30th or 31st, so the same date counts differently as an end and as a
start. Splitting 31 January to 31 March at 28 February gives 28 + 33 = 61 days, against 60 for the
whole (`thirty360_not_additive`). A stub, a partial termination or a novation that re-cuts a period
changes the accrual. 30E/360 and the Actual bases always telescope (`thirty360E_additive`,
`actual_additive`).

**Rounding below zero.** Section 8.1 rounds half-units up. It predates negative rates, and below
zero "up" means either towards +∞ or away from zero: −2.5 becomes −2 or −3
(`rounding_negative_half`). The readings agree on every non-negative amount. The stakes are a cent
a period, so this is a resolvable ambiguity rather than an exploit.

## Ambiguity, sorted

| Point | Kind | Resolution |
|---|---|---|
| Grouping for bid/offer (E1) | Exploit | Net-risk bid/offer across all Terminated Transactions |
| Valuation dates (E2) | Exploit | One valuation time |
| Whose bid/offer counts | By design | None needed |
| Negative-rate method vs loan floor | Trap | Elect ZIRM, no spread, or match the loan's floor |
| 30/360 splits | Trap | Use 30E/360, or fix accrual on the original periods |
| Rounding of negative halves | Resolvable | Say which direction |

## Limits

The model treats one currency, no compounding, rates set in advance, and no collateral. The
Determining Party's bid/offer is linear in risk per tenor bucket. Sections of the 2006 Definitions
are cited from public descriptions and have not been checked against a licensed copy, so
`ISDA-HASHES.tsv` has no rows for them yet. The 2021 ISDA Interest Rate Derivatives Definitions
replaced the 2006 Definitions for most new trades from October 2021. The concepts carry over, but
the section numbers do not, and compounded overnight rates set in arrears would add a further
question: what the Close-out Amount assumes about fixings that are not yet known on the Early
Termination Date.
