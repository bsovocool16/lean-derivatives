# Shared I/O schema for the derivatives tax model (v0.1)

Both implementations (A: Lean on Ben's Mac, B: Python/Z3 in the cloud) read the same
scenario JSON and emit the same result JSON, so they can be compared on random inputs.
Money is integer cents. Dates are ISO strings. One taxable year (calendar) per run, plus carryovers in/out.

## Scenario (input)
```json
{
  "year": 2026,
  "taxpayer": {"kind": "individual" | "corporation", "dealer_in_securities": false, "us_person": true},
  "positions": [{
    "id": "P1",
    "kind": "stock" | "short_stock" | "equity_option" | "nonequity_option" | "dealer_equity_option" |
            "regulated_futures_contract" | "foreign_currency_contract" | "forward" | "npc" | "debt",
    "underlying": "XYZ",
    "side": "long" | "short",
    "option_type": "call" | "put" | null,
    "strike": 0, "expiry": "2027-01-15" | null,
    "listed": true,
    "qty": 100,
    "open_date": "2026-02-01",
    "close_date": "2026-11-01" | null,
    "basis": 0,               // cost (long) or premium received / short-sale proceeds (short), cents
    "amount_realized": 0 | null,
    "fmv_year_end": 0,        // value of the position at 31 Dec (signed from the holder's view)
    "delta": 0.0 | null,      // for 871(m)
    "identified_hedge": false,          // §1256(e)/§1221(a)(7) identification
    "mixed_straddle_election": "none" | "1256d" | "identified_mixed_straddle" | "mixed_straddle_account"
  }],
  "straddles": [["P1","P2"]],          // groups the user declares as offsetting (§1092(c)); presumption rules optional
  "identified_straddles": [["P1","P2"]],// §1092(a)(2) identified straddles
  "carryover_in": {"deferred_losses": [{"position_id": "P0", "amount": 0, "character": "st"|"lt"}],
                   "prior_1256_mtm": {"P3": 0}},
  "dividends": [{"underlying": "XYZ", "ex_date": "2026-06-01", "per_share": 0}]
}
```

## Result (output)
```json
{
  "recognized": {"ordinary": 0, "short_term": 0, "long_term": 0},
  "by_position": [{"id": "P1", "realized": 0, "recognized": 0, "deferred": 0, "character": "st"|"lt"|"ordinary"|"60/40",
                   "rule_trace": ["1256(a)(1) mtm", "1092(a)(1)(A) deferral 1,234"]}],
  "carryover_out": {"deferred_losses": [...], "holding_period_reset": ["P1"]},
  "constructive_sales": [{"position_id": "P1", "date": "2026-05-01", "gain": 0, "rule": "1259(c)(1)(A)"}],
  "dividend_equivalents": [{"position_id": "P2", "amount": 0, "rule": "1.871-15(d)(2) delta>=0.8"}],
  "capitalized_263g": 0
}
```

Rule-trace strings cite the provision that fired, so a disagreement between A and B can be traced to a provision.
