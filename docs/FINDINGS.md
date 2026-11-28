# Derivatives formalization pilot: findings so far

Corpus: IRC §§1092, 1256, 1259, 871(m) and Treas. Reg. §§1.1092(b)-1T…-5T, 1.1092(c)-1…-4, 1.871-15, 1.446-3, 1.988-*
(eCFR amended through 18 Nov 2026; statute from govinfo). None of this has been reviewed by a lawyer or CPA.

## A. Drafting faults (mechanical, confirmed against the official text)
See `step1-drafting-faults.md` for the table. Ten in the derivatives regulations:
§1.988-1(e) cites "§ 1.98B-5"; §1.1221-2(i) redirects to a §1.1221-2T that no longer exists; §1.1092(b)-4T(f)(3)(ii)
and §1.1374-1A cite the removed §§1.1256(h)-1T/-2T and §1.6081-1T; §1.988-5(a)(9)(i)(B) cites a nonexistent
(a)(5)(vii); §1.1012-1(f) cites a removed §1.421-5; §1.446-3T is printed although it says its rules expired 7 May 2018;
§1.871-15(r)(3)'s heading and body name different paragraphs; §1.871-15(r)(2) refers to itself as "(r)(3)";
§1.988-2(d)(2)(iv) calls itself "(d)(1) and (2)". Whole title: ~1,700 unreviewed candidates.

## B. Gaps and ambiguities found by formalizing

1. **No allocation rule when several losses share limited unrecognized gain (§1092(a)(1), §1.1092(b)-1T(a)(2)).**
   The rule defers "loss ... to the extent" of unrecognized gain in offsetting/successor positions, and the examples
   (Ex. 6, 26, 27) aggregate several losses against one pool of gain. Nothing says which loss is deferred when the pool
   is smaller than the losses. That choice changes character (a §1256 loss carries 60/40 under -1T(c)(2); a forward's
   loss may be short-term) and which loss is released first in later years. Surfaced by the order-invariance test:
   the model's answer depended on the order positions were listed until a tie-break rule was imposed.
   **How much gain counts, not just who gets it.** The text tests each loss against the gain in *its own* successor
   and offsetting positions. It doesn't say whether one position's gain can defer two losses. Three readings fit the
   words: (a) each loss tested independently, so gain can be counted twice; (b) losses pooled when they share gain
   positions; (c) each dollar of gain defers at most one dollar of loss, and only a loss it actually offsets (a max-flow
   problem). Readings (b) and (c) pass all 33 regulation examples; (a) fails Examples 6 and 23, so the examples rule out
   double counting. Across 3,000 random scenarios (573 with any deferral), (a) gives a different total from (c) in 56,
   and (b) differs from (c) in 1. The Lean model originally used a broader pooling rule, under which a loss could be
   deferred by gain in a position that doesn't offset it. Differential testing caught this in 3 of 600 shared
   scenarios. Both models now use (c).
   *Taxpayer angle:* both losses are eventually allowed with their own character, so the choice is mainly about
   which loss is deducted now. Taking the short-term loss now (worth 37% to a top-bracket individual) rather than the
   60/40 loss (blended 0.6×20% + 0.4×37% = 26.8%) is worth the time value of about 10 cents per dollar, more if rates or the
   taxpayer's mix of gains change between years. Not yet sized on real portfolios.

2. **Qualified covered calls: does the $25/$150 test use the adjusted or the unadjusted stock price?**
   §1.1092(c)-1(b)(2) lets options of 12–33 months qualify if "the lowest qualified bench mark is determined using the
   adjusted applicable stock price". It doesn't say whether the §1092(c)(4)(D)(iii)–(iv) thresholds ("applicable stock price is $25 or less", "$150 or less") test the adjusted
   price. The sweep over stock prices $2–$500, standard strike grids and terms finds the answer flips for a 32-month
   $25-strike call on a stock at $24.55–$25.00. Read with the unadjusted price, an **at-the-money call is "deep in the
   money"** (LQB = 85% × $30 = $25.50 > $25), so stock + call is a straddle; read with the adjusted price it is a
   qualified covered call. The regulation's Example 2 applies the 85% to the adjusted price but labels it "85% of the
   applicable stock price", so the text points both ways.

3. **Covered calls: 'deep in the money' can mean out of the money (intended, but worth stating).** Under the adjusted
   price, a 21-month $102.50 call on a $100 stock is "deep-in-the-money" (Example 1: lowest qualifying strike $105).
   No non-monotonicity found: across the full sweep, a rising stock price never turns a disqualified strike into a
   qualified one.

4. **§871(m): the CFR text overstates the law in force.** §1.871-15(r)(2) applies the 0.8-delta test to non-delta-one
   transactions issued from 1 Jan 2018. IRS Notices (most recently 2024-44) defer that to 1 Jan 2027, so for 2017–2026
   only delta-one contracts are in scope. Anyone reading the CFR alone gets the wrong answer, the same kind of gap
   Lexifina found between Schedule 8812 and §24. The calculation-time rule (g)(2)(ii) (pricing date if within 14 days of
   issuance) also lets the long party pick the earlier of two deltas within that window.

5. **§1.1092(b)-6 Example 4 contradicts the rule it illustrates** (found by the Lean model). It treats a Note's $3 of
   straddle-period gain as part of a "$5 long-term loss"; -3T(b)(7), which -6 applies, makes that $3 short-term.
   Same totals, different character.

6. **§1.1092(b)-1T Examples 24–26 rest on a stipulation that contradicts (a)(1)** (Lean). They require that a call on Z
   stock is "not an option to acquire" substantially identical stock, but (a)(1) reaches any "contract or option so to
   acquire". Read literally, the call triggers the wash-sale component and the stated answers change.

7. **Identified straddles can strand a loss permanently (§1092(a)(2)(A)(ii)–(iv)), found by the Lean proof attempt.**
   For an identified straddle, a loss is never deducted. It goes into the basis of "the offsetting positions in the
   identified straddle", and (iv) bars it "otherwise". If the gain leg has already been closed, and its gain taxed,
   before the loss leg closes, there is no remaining position whose basis can absorb the loss. Read literally, the loss
   is never taken into account. Example: year 1 the gain leg closes at a $370.30 gain (taxed); year 2 the other leg closes
   at a $5,000 loss, which never counts. In 250 random identified straddles, about 91 stranded a loss this way. The
   (a)(2)(D) regulations that could supply ordering rules have not been issued. The "deferral is timing only" theorem is
   provable for ordinary straddles and false for identified ones. This is a trap for taxpayers more than a loophole. We
   have not yet checked practitioner commentary or the 2011 proposed regulations for whether it is already known.

8. **Mixed straddle accounts: -4T Example 6 nets long-term against short-term**, which the rule text doesn't
   provide for (Lean). Also: §1.1092(c)-4(a)(2) is cut off mid-definition, and every example still uses the 1984–87
   six-month long-term holding period.

9. **§1.446-3 (swaps):** Example 3 of (h)(5) nets an unamortized fee (ordinary) against a termination payment (capital
   under §1234A) into one "$1,595,393 loss"; Example 2 cites (g)(1) where it means (g)(4).

10. **§1.871-15(n)(6)** combines a sold put with a purchased call, which sits awkwardly with (n)(1)(i)'s requirement
    that the taxpayer be the long party on each transaction combined.

Finding 1 and the QCC wording point in finding 2 were found independently by both models. The Lean model proved the
QCC flip (`qcc_threshold_flips`) for every stock price from $24.52 to $25.00, with strikes every $5.

## C. Model status
- Implementation B (Python): §1256 marking/60-40, §1.1092(b)-1T deferral incl. wash-sale component and carryover,
  §1.1092(b)-2T holding period and loss character, §1092(c)(4) QCC, §871(m) delta test and amount, §1259 core.
  Passes all 33 worked examples in §1.1092(b)-1T and -2T and both §1.1092(c)-1 examples.
- Randomized invariants on 1,500 scenarios (timing-only, monotonicity, split, irrelevance, order): all hold after the
  allocation tie-break in B1.
- Implementation A (Lean 4, on Ben's Mac): all six modules (§1256, §1092 incl. -3T/-4T/-6, §263(g), §1259, §1.871-15,
  §1.446-3). 121 tests pass, with one regulation example flagged (finding 5). 29 theorems proved with no `sorry`: 60/40 exactness,
  deferral = min(loss, unrecognized gain), timing-only for ordinary straddles, 1256 marks telescope, and the
  mixed-straddle-account limits. Statute citations checked against govinfo text.
- Differential testing A vs B on 600 shared random scenarios: after fixing one bug in each model, **600/600 agree
  exactly** (short-term, long-term, deferred). B's bug: it counted year-end-marked §1256 contracts as holding
  unrecognized gain, contrary to §1092(a)(3)(A)(i). A's bug: its pooling rule let a loss be deferred by gain in a position that
  doesn't offset it. Both now use the max-flow reading with deferral allocated in event order.
