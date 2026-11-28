import Lean.Data.Json
import Derivatives.Basic

/-! # Reading a `Scenario` from JSON (see SCHEMA.md) -/

namespace Derivatives
open Lean

abbrev P := Except String

def field? (j : Json) (k : String) : Option Json :=
  match j.getObjVal? k with
  | .ok v => if v.isNull then none else some v
  | .error _ => none

def field (j : Json) (k : String) : P Json :=
  match field? j k with
  | some v => pure v
  | none => throw s!"missing field '{k}'"

def getStr (j : Json) (k : String) : P String := do (← field j k).getStr?
def getStrD (j : Json) (k : String) (d : String) : P String :=
  match field? j k with | some v => v.getStr? | none => pure d
def getIntD (j : Json) (k : String) (d : Int) : P Int :=
  match field? j k with | some v => v.getInt? | none => pure d
def getInt? (j : Json) (k : String) : P (Option Int) :=
  match field? j k with | some v => some <$> v.getInt? | none => pure none
def getBoolD (j : Json) (k : String) (d : Bool) : P Bool :=
  match field? j k with | some v => v.getBool? | none => pure d
def getBool? (j : Json) (k : String) : P (Option Bool) :=
  match field? j k with | some v => some <$> v.getBool? | none => pure none
def getArrD (j : Json) (k : String) : P (List Json) :=
  match field? j k with | some v => (·.toList) <$> v.getArr? | none => pure []

def toDate (s : String) : P Int :=
  match parseDate s with | some d => pure d | none => throw s!"bad date '{s}'"
def getDate (j : Json) (k : String) : P Int := do toDate (← getStr j k)
def getDate? (j : Json) (k : String) : P (Option Int) :=
  match field? j k with | some v => do some <$> toDate (← v.getStr?) | none => pure none

/-- A JSON number read exactly as a rational, or a string `"p/q"`. -/
def toRat (j : Json) : P Rat :=
  match j with
  | .num n => pure ((n.mantissa : Rat) / ((10 : Rat) ^ n.exponent))
  | .str s =>
    match s.splitOn "/" with
    | [a, b] => match a.toInt?, b.toInt? with
      | some p, some q => if q == 0 then throw "zero denominator" else pure ((p : Rat) / q)
      | _, _ => throw s!"bad rational '{s}'"
    | [a] => match a.toInt? with
      | some p => pure p
      | none => throw s!"bad rational '{s}'"
    | _ => throw s!"bad rational '{s}'"
  | _ => throw "expected number or rational string"

def parseKind : String → P Kind
  | "stock" => pure .stock | "short_stock" => pure .shortStock
  | "equity_option" => pure .equityOption | "nonequity_option" => pure .nonequityOption
  | "dealer_equity_option" => pure .dealerEquityOption
  | "regulated_futures_contract" => pure .rfc | "foreign_currency_contract" => pure .fcc
  | "forward" => pure .forward | "npc" => pure .npc | "debt" => pure .debt
  | s => throw s!"unknown kind '{s}'"

def parseElection : String → P MSElection
  | "none" => pure .none | "1256d" => pure .e1256d
  | "identified_mixed_straddle" => pure .identified | "mixed_straddle_account" => pure .account
  | s => throw s!"unknown mixed_straddle_election '{s}'"

def parseCharacter : String → P Character
  | "ordinary" => pure .ordinary | "short_term" => pure .shortTerm
  | "long_term" => pure .longTerm | "60/40" => pure .sixtyForty
  | s => throw s!"unknown character '{s}'"

def parsePayKind : String → P PayKind
  | "periodic" => pure .periodic | "nonperiodic" => pure .nonperiodic
  | "termination" => pure .termination | "loan" => pure .loan
  | s => throw s!"unknown payment kind '{s}'"

def parseMethod : String → P NpMethod
  | "allocation" => pure .allocation | "level_payment" => pure .levelPayment
  | "installments" => pure .installments | "deferred" => pure .deferred
  | s => throw s!"unknown nonperiodic method '{s}'"

def parseAlloc (j : Json) : P Alloc := do
  pure { periodStart := ← getDate j "period_start", periodEnd := ← getDate j "period_end",
         amount := ← getIntD j "amount" 0 }

def parsePayment (j : Json) : P Payment := do
  let rate ← match field? j "rate" with | some v => some <$> toRat v | none => pure none
  pure { date := ← getDate j "date", amount := ← getIntD j "amount" 0,
         kind := ← parsePayKind (← getStr j "kind"),
         periodStart := ← getDate? j "period_start", periodEnd := ← getDate? j "period_end",
         dayCount := ← getStrD j "day_count" "actual", priorEstimate := ← getInt? j "prior_estimate",
         method := ← parseMethod (← getStrD j "method" "allocation"), rate,
         allocation := ← (← getArrD j "allocation").mapM parseAlloc,
         periods := ← (← getArrD j "periods").mapM parseAlloc }

def parseNpc (j : Json) : P NpcTerms := do
  pure { termStart := ← getDate j "term_start", termEnd := ← getDate j "term_end",
         payments := ← (← getArrD j "payments").mapM parsePayment,
         hedged := ← getBoolD j "hedged" false, dealer := ← getBoolD j "dealer" false }

def parsePosition (j : Json) : P Position := do
  let side ← match ← getStr j "side" with
    | "long" => pure Side.long | "short" => pure Side.short | s => throw s!"bad side '{s}'"
  let optType ← match field? j "option_type" with
    | some v => match ← v.getStr? with
      | "call" => pure (some OptType.call) | "put" => pure (some OptType.put)
      | s => throw s!"bad option_type '{s}'"
    | none => pure none
  let marks ← (← getArrD j "marks").mapM fun m => do
    pure ({ date := ← getDate m "date", fmv := ← getIntD m "fmv" 0 } : Mark)
  let strikes ← (← getArrD j "available_strikes").mapM (·.getInt?)
  let delta ← match field? j "delta" with | some v => some <$> toRat v | none => pure none
  let npc ← match field? j "npc" with | some v => some <$> parseNpc v | none => pure none
  pure {
    id := ← getStr j "id", kind := ← parseKind (← getStr j "kind"),
    underlying := ← getStrD j "underlying" "", side, optType,
    strike := ← getInt? j "strike", expiry := ← getDate? j "expiry",
    listed := ← getBoolD j "listed" false, qty := ← getIntD j "qty" 1,
    openDate := ← getDate j "open_date", closeDate := ← getDate? j "close_date",
    basis := ← getIntD j "basis" 0, amountRealized := ← getInt? j "amount_realized",
    fmvYearEnd := ← getInt? j "fmv_year_end", delta,
    identifiedHedge := ← getBoolD j "identified_hedge" false,
    election := ← parseElection (← getStrD j "mixed_straddle_election" "none"),
    marks, washRepl := ← getBool? j "wash_sale_replacement",
    applicableStockPrice := ← getInt? j "applicable_stock_price",
    availableStrikes := strikes,
    carryingCharges := ← getIntD j "carrying_charges" 0,
    incomeOffsets := ← getIntD j "income_offsets" 0,
    securitiesFutures := ← getBoolD j "securities_futures_contract" false,
    capitalAsset := ← getBool? j "capital_asset", npc,
    complexContract := ← getBoolD j "complex_contract" false }

def parseIdLists (j : Json) (k : String) : P (List (List String)) := do
  (← getArrD j k).mapM fun g => do (← g.getArr?).toList.mapM (·.getStr?)

def parseScenario (j : Json) : P Scenario := do
  let tj ← field j "taxpayer"
  let kind ← match ← getStrD tj "kind" "individual" with
    | "individual" => pure TaxpayerKind.individual | "corporation" => pure TaxpayerKind.corporation
    | s => throw s!"bad taxpayer kind '{s}'"
  let tp : Taxpayer := { kind, dealerInSecurities := ← getBoolD tj "dealer_in_securities" false,
                         usPerson := ← getBoolD tj "us_person" true,
                         optionsDealer := ← getBool? tj "options_dealer" }
  let positions ← (← getArrD j "positions").mapM parsePosition
  let (deferredIn, priorMtm) ← match field? j "carryover_in" with
    | none => pure ([], [])
    | some c => do
      let dl ← (← getArrD c "deferred_losses").mapM fun d => do
        pure ({ positionId := ← getStr d "position_id", amount := ← getIntD d "amount" 0,
                character := ← parseCharacter (← getStrD d "character" "short_term"),
                rule := ← getStrD d "rule" "1092a" } : DeferredLoss)
      let pm ← match field? c "prior_1256_mtm" with
        | some (.obj kvs) => kvs.toList.mapM fun (k, v) => do pure (k, ← v.getInt?)
        | _ => pure []
      pure (dl, pm)
  let dividends ← (← getArrD j "dividends").mapM fun d => do
    pure ({ underlying := ← getStr d "underlying", exDate := ← getDate d "ex_date",
            perShare := ← getIntD d "per_share" 0 } : Dividend)
  let msa ← (← getArrD j "mixed_straddle_accounts").mapM fun a => do
    pure ({ account := ← getStr a "account", carryingCharges := ← getIntD a "carrying_charges" 0 } : MsaInfo)
  let qccU ← match field? j "options" with
    | some o => do
      match ← getStrD o "qcc_threshold_price" "adjusted" with
      | "adjusted" => pure false | "unadjusted" => pure true
      | s => throw s!"bad qcc_threshold_price '{s}'"
    | none => pure false
  let dgo ← match field? j "options" with
    | some o => getBoolD o "declared_groups_offset" false
    | none => pure false
  let pooled ← match field? j "options" with
    | some o => do
      match ← getStrD o "loss_deferral" "flow" with
      | "flow" => pure false | "pooled" => pure true
      | s => throw s!"bad loss_deferral '{s}'"
    | none => pure false
  pure { qccThresholdUnadjusted := qccU, declaredGroupsOffset := dgo, pooledDeferral := pooled, year := ← getIntD j "year" 0, taxpayer := tp, positions,
         straddles := ← parseIdLists j "straddles",
         identifiedStraddles := ← parseIdLists j "identified_straddles",
         deferredIn, priorMtm, dividends,
         combinations := ← parseIdLists j "combinations", msaInfo := msa }

end Derivatives
