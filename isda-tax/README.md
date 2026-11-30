# isda-tax

A separate Lean package (Lean 4.36.0, no Mathlib) with two models:

- **ISDA 2002 default and termination core.** Events of Default and Termination Events (5(a), 5(b)),
  the 5(c) hierarchy, 5(d) deferral, 2(a)(iii) conditions, 2(c) netting, designation under 6(a) and
  6(b)(iv) (including Automatic Early Termination), 6(c), the 6(e) payment cases, 6(f) set-off, and
  the Protocol's Annex 5 rule for FX Disruption Events.
  - `ISDA.lean` is the clause-level model, and `ISDATimeline.lean` puts it on a day-by-day timeline.
  - `ISDACompiler.lean` turns a Schedule's elections and a book of trades into a program that steps
    through dated events (see [COMPILER.md](COMPILER.md)).
  - `ISDAExplore.lean` models the text as a relation over the readings it leaves open, and proves
    the compiler sound and complete against it.
  - `BankruptcyDay.lean` asks whether a payment due on the day a party files is still owed, under
    2(a)(iii), the US Bankruptcy Code safe harbors and English law (see
    [../docs/FINDINGS-BANKRUPTCY-DAY.md](../docs/FINDINGS-BANKRUPTCY-DAY.md)).
  - `IRS.lean` turns a plain interest-rate swap confirmation (2006 ISDA Definitions terms) into
    dated cash flows, values them at mid plus the Determining Party's bid/offer, and feeds the
    result to 6(e). It proves that termination at mid is value-neutral and isolates what the
    Determining Party controls (see [../docs/FINDINGS-IRS.md](../docs/FINDINGS-IRS.md)).
  - `ISDASpec.lean` is an independent specification. `ISDASpecSearch.lean` and
    `ISDASpecRegress.lean` compare the two and pin the disagreements that were found.
- **US tax treatment of derivatives for one taxpayer-year.** `Engine.lean` and its modules cover
  §1256, §1092 straddles (including mixed straddles and §1.1092(b)-1T loss deferral), §263(g),
  §1259, §871(m) and §1.446-3 notional principal contracts. `Main.lean` builds the `derivtax`
  executable, which reads a scenario as JSON and writes the result as JSON. `Theorems.lean` proves
  properties of the engine's core functions.

The package is named `Derivatives`. It is independent of the root `Margin`/`Tax` package and
builds on its own.

## Build

```
cd isda-tax
lake build                    # library + derivtax executable
lake env lean Axioms.lean     # axioms behind every theorem in the package
```

## Results (Lean 4.36.0, Apple M-series, clean build)

- `lake build`: 74 jobs, about 13 s wall clock.
- 178 theorems. None uses `sorryAx` or any axiom of its own. 18 use no axioms. The rest use only
  Lean's standard `propext`, `Quot.sound` and `Classical.choice`.
- No `sorry`, `admit` or `native_decide` anywhere in the package.

## ISDA text

ISDA's documents are copyrighted, so no clause text is reproduced here. The models paraphrase each
clause and cite its section. To show which edition and wording the models follow,
[ISDA-HASHES.md](ISDA-HASHES.md) publishes a SHA-256 hash of each modelled clause, with a script
(`tools/isda_hash.py`, which contains no ISDA text) that anyone with a licensed copy can run to
check those hashes.

## Not included

Comments and COMPILER.md mention files from the working tree this code came from that are not
published here: the ISDA source PDFs (`isda-source/`), the eCFR and EDGAR data (`data/`, `edgar/`),
and the Python test and extraction harness (`tools/*.py` other than `isda_hash.py`). The findings
documents they cite (`FINDINGS.md`, `FINDINGS-ISDA.md`) go in `docs/` at the repository root, in the
margin/tax pull request.
