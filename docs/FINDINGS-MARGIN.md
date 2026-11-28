# Margin rules in Lean: where a party can push, and how to stop it

Every bright-line rule has an edge, and someone standing near it gains or loses by stepping across. That is the price of a bright line. What matters is how far a step takes you. A $500,000 minimum transfer amount can leave at most $500,000 uncollected, and a $10,000 rounding increment costs at most $9,999. Those edges are bounded and visible, and the drafters chose them. An edge is a defect when a party can reach it on purpose and the fall has no bound. This round asks of the uncleared-swap margin rules, the 2016 VM CSAs filed on EDGAR and ISDA's CDM: which edges can a party reach, how far is the fall, and what patch bounds it?

The rules come from the CFTC (17 CFR 23.150–161) and five bank regulators with one joint text (12 CFR parts 45, 237, 349, 624, 1221). Lean 4.36, core only: eleven modules, 91 theorems, no `sorry`, standard axioms only. Each exploit below comes with an attack, a proof that it works, a patch, and a proof that the patch closes it. The code is in `margin/lean/` (new this round: `Margin/Exploits.lean`, `Margin/Timing.lean`, `Tax/DividendEquivalent.lean`).

## Exploits

**1. The one-dollar trade.** The standardized schedule sets IM at 0.4·G + 0.6·NGR·G, where G is gross IM and NGR is net over gross replacement cost, with NGR = 1 when gross replacement cost is zero. Take a netting set with $80m of gross IM, a $50m threshold, one swap flat and one $5m in the counterparty's favour. Gross replacement cost is zero, so IM is $80m and the dealer collects $30m. The counterparty then books an off-market trade worth $1 to the dealer. NGR drops to 0 and IM to $32m, which is under the threshold, and the $30m requirement disappears (`Schedule.plusOne_floored`). The trade costs $1.

No better choice of NGR at zero fixes this. Two netting sets one dollar from zero have NGR 1 and NGR 0, so whatever value the rule picks, one of them jumps by at least 30% of gross IM (`Exploits.no_good_convention`, proved for every convention). The defect is in the ratio, and only a different formula removes it. The patch smooths the ratio to (net⁺ + G)/(gross + G). It equals 1 at zero gross replacement cost without a special case, stays in (0, 1], and approaches the Basel ratio as exposure grows. The one-dollar trade now moves IM by less than a dollar (`patched_flat_vs_plusOne`). In general, a trade worth x to the dealer lowers IM by at most 0.6x (`patched_drop_bounded`), so the cliff becomes a slope no steeper than the exposure itself. The constant G is a policy knob: a smaller constant tracks Basel more closely and allows a steeper slope. CDM copied the rule and crashes on the same inputs. Ben has filed that bug with FINOS (text in `FINOS-ISSUE-DRAFT.md`).

**2. Choosing your holidays.** The rules define a business day as any day but a weekend or "legal holiday", and they never say whose holiday. They also defer the day of execution for any trade made after 4 p.m., or on a non-business day, "in the location of a party". The counterparty chooses its location, so it chooses both tests.

The deferral has no cap. A New York trade at 9 a.m. on Friday 5 February 2027 owes first VM on Monday the 8th. Against a fund whose location is shut for a lunar-new-year week, where it is already 10 p.m., the trade is deemed made on the next day open in both places, Tuesday the 16th, and first VM is due on Wednesday the 17th. That leaves twelve calendar days, six of them US business days, with no margin at all (`Timing.lny_gap`). A longer closure gives a longer gap.

The filed contracts show the same problem in daily valuation. The Scotiabank VM CSA filed by USO and UNG in 2024 names Toronto and Walnut Creek as Valuation Date Locations. A Valuation Date needs banks open in both, so the contract runs on the intersection of the two calendars. In 2027 that skips five US business days: Good Friday, Victoria Day, Canada Day, and 27–28 December (`Timing.missed_2027`). Which days count as late depends on whose legal holidays the rule means. Under US holidays the contract misses the rule's next-day deadline nine times, up to two business days late at Christmas (`late_us`, `christmas`). Under Toronto holidays it misses ten times, on US holidays when Toronto is open (`late_tor`). It complies only if a holiday in either party's location counts (`late_joint`). That reading hands the counterparty the calendar, and with it the gap above.

The patch puts both tests on the covered swap entity's own calendar. The counterparty's calendar is then no longer an input, the CSA matches the rule by construction (`patched_matches`), and first margin always arrives within two of the entity's business days (`patched_gap_bounded`).

**3. Netting IM against VM.** Margin need not move until "the combined amount of initial margin and variation margin ... to be collected or posted" exceeds $500,000. Read that as a net figure, and a counterparty that owes $X of IM can leave uncalled $X of VM that the dealer owes it. Nothing moves, for any X (`Exploits.net_reading_unbounded`). The counterparty gives up VM it could reuse to avoid posting IM that must sit with a custodian, and the dealer ends up holding no IM. The patch tests each direction separately, which keeps anything uncollected at or below $500,000 (`per_direction_caps`). IM's segregation already implies this reading; the text should say so.

**4. Splitting into managed accounts.** The CFTC allows "up to $50,000" of minimum transfer amount per separately managed account and sets no limit on the number of accounts. An owner that splits a mandate across n managers leaves almost n × $50,000 unmargined, with no bound (`sma_unbounded`). The bank rules have no such allowance. The patch makes the account amounts share the entity's $500,000 (`sma_patched`).

**5. Window dressing.** The CFTC tests material swaps exposure on three days a year, the month-ends of March, April and May (`MSE.cftc_reads_three_days`). A fund that runs $20bn every day and $7bn on those three days owes no initial margin to CFTC-registered dealers for a year (`MSE.dressed_split`). Its only obstacle is the anti-evasion sentence, which the bright-line test cannot enforce. The bank regulators' daily average catches the same fund (`daily_catches`). Under it, dressing three days barely moves the answer (`daily_resists`), so staying out of scope means actually carrying less exposure. The CFTC moved to month-end in 2020 to save reporting work. The proofs show what that trade-off gave up.

## Dividend equivalents (§871(m))

The same frame applies to the withholding rule for foreign holders of U.S. equity derivatives (Treas. Reg. §1.871-15). The long party is the one who pushes, and the broker is the one who withholds.

**6. One hundredth of delta.** The regulation taxes a contract whose delta is 0.8 or more at issuance, on dividend × shares × delta. Notice 2026-61 says the rules will not apply to any payment on a non-delta-one transaction issued through 2028. That exemption lasts for the contract's whole life. A total return swap with a sliver of optionality, at delta 0.99, written in December 2028 with a ten-year term, keeps 99% of the dividend economics and never attracts withholding (`DE.notice_cliff`). The notice's only backstop is the anti-abuse rule, which it says applies "for the purpose of determining whether a transaction is a delta-one transaction". Under the regulation proper, 0.79 does the same at 79% (`regs_cliff`). For any threshold, stepping one hundredth below it gives up one hundredth of exposure and erases a full threshold's worth of withholding base (`DE.cliff`). As with the NGR, this follows from the form of the rule and not from where the line is drawn. The patch is a ramp: nothing up to 0.5, full withholding from 0.8, linear in between. It matches the regulation from 0.8 up (`ramp_agrees`), never decreases (`ramp_monotone`), and one hundredth of delta moves the base by at most 2.7 hundredths instead of 80 (`ramp_lipschitz`).

**7. Splitting a forward.** Buy an at-the-money call on Monday and sell the matching put on Wednesday, or book it in a second account. Together the two are a forward with delta one, a section 871(m) transaction even under the notice. The long party must combine them. The broker, which does the withholding, need not, for two reasons. Under the regulation it may presume that legs two business days apart, or in separate accounts, are unrelated. Through 2028, Notice 2026-61 goes further: withholding agents combine only over-the-counter transactions "priced, marketed, or sold in connection with each other", and never combine listed ones. A listed call and a listed put are never combined at all. So nothing is withheld (`DE.split_evades`), and the legal duty falls on a foreign party the IRS rarely reaches. The patch has the broker test the long party's net delta in each underlying, across all its accounts, at each calculation time. That figure is a sum, so no split by account or day changes it (`net_ignores_accounts`, `net_ignores_order`, `split_caught`).

**8. An index that concentrates after New Year.** A qualified index is treated as a single security that is not an underlying security, and the regulation tests qualification once a year, on the first business day of January. An index whose predefined rules hold 25 stocks at 4% each in January and move 90.4% into one stock at the first quarterly rebalance is qualified for every swap written on it that year (`DE.concentrates`). Only the purpose clause in (l)(1) stands in the way. The rebalancing rules are already required to be "publicly stated" and "predefined", so the patch checks the concentration limits at every scheduled rebalance. That catches this index (`patched_catches`) and guarantees every scheduled composition passes (`patched_sound`).

One trap sits in the combination rule. Legs are combined to produce "the most transactions with a delta of 0.8 or higher". A short put at 0.5 and calls at 0.5 and 0.35 can be paired two ways, each giving exactly one such transaction, with withholding bases 15% apart (`DE.ordering_tie`). The rule does not say which pairing to use, so the withholding agent picks. The fix is a tie-breaker that maximizes the base.

## Traps

A trap catches a party that reads the text in good faith. None of these is a lever for the other side, but each costs someone who follows the text.

- **CDM** divides by zero on every fresh netting set and fails its own non-negativity check when net replacement cost is below −2/3 of gross (`CDM.cdm_undefined_gross_zero`, `cdm_postcondition_fails`). It has been reported to FINOS.
- **The CFTC counts a currency mismatch twice.** §23.156(a)(3)(i) adds an 8% FX discount, and its table then adds a second 8% row with no termination-currency exception. A 3-year euro sovereign bond posted against a dollar swap takes 18% at the CFTC and 10% at the banks (`Collateral.double_count`, `exception_undone`). The poster over-collateralizes.
- **The MTA "full" reading.** If everything outstanding must move once the test is met, the filed $250k + $250k CSA elections fail with $499,999 of VM and $2 of IM (`CSA.filed_full_fails`), and no IM MTA above $1 is safe (`full_needs_zero_im_mta`). Under the residual reading the market uses, the two MTAs may add up to exactly $500,002 (`CSA.residual_iff`).
- **Filed collateral schedules.** USCI's schedule under-haircuts on the one day a bond has exactly a year left (`usci_unsound_at_one_year`). JPMorgan's excludes a 30-year bond on its auction date (`jpm_excludes_new_30y`).
- **Table A's endpoints.** "0-2 / 2-5 / 5+" assigns exactly 2 and exactly 5 years to two bands (`Schedule.rates_not_functional_at_5y`). Those are the most-traded tenors. For a 5-year credit trade the choice is 5% or 10%, and CDM takes the lower.
- **Threshold release.** Whether threshold "already applied" to a terminated swap comes back decides whether a later $50m swap owes nothing or $50m (`Threshold.release_matters`).
- **Two regulators, two exposure clocks.** A growing fund owes IM to non-bank dealers from September and to bank dealers from January. A shrinking fund gets the reverse (`MSE.growing_lag`, `shrinking_lag`).
- **Six copies have drifted.** Examples: an unfilled "____.3(b)" placeholder in FDIC §349.9(f), the FDIC citing the OCC's §45.3(c), and the 2021 phase-in test dropping security-based swaps in all five bank texts.

## Checked and clean

Some proofs show the absence of a lever, which is worth as much as finding one. Under the floored reading, IM stays between 40% and 100% of gross for any portfolio with positive gross replacement cost (`Schedule.floored_bounds`). The shared $50m threshold leaves the same group-level total whatever order affiliates draw on it (`Threshold.seq_sum`), so leaving the order open is harmless. The JPMorgan and USCF Treasury schedules are sound at every maturity. The §1.1221-2 whipsaw runs only in the government's favour: no facts give capital gain with ordinary loss (`Hedging.no_reverse_whipsaw`).

## The ambiguities, sorted

| Ambiguity | Kind | Why | Fix |
|---|---|---|---|
| NGR at zero gross replacement cost | Irreducible as drafted | No convention avoids a jump of at least 30% of G (`no_good_convention`) | Reformulate (smoothed ratio) |
| Signed or floored net replacement cost | Resolvable | Signed allows negative IM | Floor at zero (Basel) |
| Table A band endpoints; "duration" | Resolvable | Standard tenors sit on the endpoints | Half-open bands; define duration |
| Whose "legal holiday" | Resolvable, exploitable | Compliance flips with the reading; one reading hands over the calendar | Covered swap entity's calendar |
| Deferral of the day of execution | Resolvable, exploitable | Unbounded in the counterparty's closures | Test in the entity's location |
| Direction of the combined MTA | Resolvable, exploitable | The net reading leaves IM uncollected without limit | Per direction |
| Full or residual MTA | Resolvable | Filed CSAs comply only under residual | Say residual |
| Managed-account MTA | Resolvable, exploitable | No limit on the number of accounts | Share the $500k |
| Month-end exposure test | Design choice that admits an exploit | Three sampled days; anti-evasion is the backstop | Daily average |
| §871(m) delta threshold | Irreducible as drafted | Any threshold gives the full base for one hundredth of delta (`DE.cliff`) | Ramp |
| §871(m) broker presumptions | Resolvable, exploitable | Splitting days or accounts defeats withholding | Net position per underlying |
| §871(m) qualified-index test date | Resolvable, exploitable | Tested once a year; rebalancing is predefined | Test every scheduled rebalance |
| §871(m) combination ordering | Resolvable | Ties change the base | Tie-breaker |
| Threshold order among affiliates | By design | Group total is order-invariant | None needed |
| Threshold release on termination | Resolvable | A $50m swing | Say live |
| FX double count; MMF "or"; "between" | Resolvable | Drafting | Delete the row; pick a measure; inclusive |
| "Necessary efforts", "commercially reasonable", "inadvertent error", (g)(2)(ii) "may" | By design | Standards that call for judgment | None |
| MTA and rounding cliffs | By design | Bounded by $500k and $9,999 | None |

Two items are irreducible as drafted: the NGR at zero and the §871(m) threshold. Each is a ratio or a step whose fall no choice of constant can bound, and each needs a different formula.

## Next

- Raise the §23.156 double count with the CFTC (needs Ben).
- Run the calendar check across all the filed CSAs: most name New York for both parties and are clean, so look for the ones that don't.
- Link `Tax/Hedging.lean` to the §1256(e) and §1092 modules on the Mac.
