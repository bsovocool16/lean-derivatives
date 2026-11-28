# lean-derivatives

Lean 4 models of US derivatives law: the uncleared-swap margin rules (CFTC 17 CFR 23.150–161 and the
prudential regulators' parallel rules), ISDA CDM's standardized initial-margin schedule, and two tax
regimes (hedge character under §1.1221-2 and dividend equivalents under §871(m)).

The aim is defensive. Each module looks for exploits (inputs a party controls that reliably move value its
way), proves them, proposes a patch, and proves the patch closes the hole. Ambiguities are sorted as
resolvable, irreducible, or there by design.

## Build

```
lake build                              # Lean 4.36.0, no Mathlib
lake env lean Axioms.lean               # axioms behind the headline theorems
lake env lean readings/AltHedgingReading.lean
```

## Layout

- `Margin/` — schedule, thresholds, MTA, MSE, CDM, filed CSAs, collateral haircuts, timing, exploits
- `Tax/` — `Hedging` (§1.1221-2), `DividendEquivalent` (§871(m))
- `readings/` — alternative readings checked against the main model
- `docs/` — findings write-ups, schema, axiom report, checksums

ISDA documents are copyrighted; the models paraphrase and cite them and reproduce no ISDA text.
