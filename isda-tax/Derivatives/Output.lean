import Lean.Data.Json
import Derivatives.Engine
import Derivatives.Input

/-! # Writing a `Result` as JSON (see SCHEMA.md) -/

namespace Derivatives
open Lean

def splitJson (s : Split) : Json :=
  Json.mkObj [("ordinary", toJson s.ordinary), ("short_term", toJson s.shortTerm), ("long_term", toJson s.longTerm)]

def charName (r : PosResult) : String :=
  let cs := (r.recognized.map (·.character)).eraseDups
  if r.direct != {} then "mixed"
  else match cs with
    | [] => "none"
    | [c] => c.toString
    | _ => "mixed"

def Result.render (r : Result) : Json :=
  let byPos := r.byPosition.map fun p => Json.mkObj [
    ("id", toJson p.id), ("realized", toJson p.realized),
    ("recognized", toJson p.split.total), ("deferred", toJson p.deferred),
    ("character", toJson (charName p)), ("recognized_split", splitJson p.split),
    ("rule_trace", toJson p.trace)]
  let carry := Json.mkObj [
    ("deferred_losses", Json.arr (r.carryLosses.map fun l => Json.mkObj [
        ("position_id", toJson l.positionId), ("amount", toJson l.amount),
        ("character", toJson l.character.toString), ("rule", toJson l.rule)]).toArray),
    ("holding_period_reset", Json.arr (r.hpReset.map fun (id, d, rule) => Json.mkObj [
        ("position_id", toJson id), ("holding_period_start", match d with | some t => toJson (showDate t) | none => Json.null),
        ("rule", toJson rule)]).toArray),
    ("basis_adjustments", Json.arr (r.basisAdj.map fun (id, a, rule) => Json.mkObj [
        ("position_id", toJson id), ("amount", toJson a), ("rule", toJson rule)]).toArray),
    ("prior_1256_mtm", Json.mkObj (r.mtmOut.map fun (id, v) => (id, toJson v)))]
  let tot := r.total
  Json.mkObj [
    ("recognized", splitJson tot),
    ("by_position", Json.arr byPos.toArray),
    ("carryover_out", carry),
    ("constructive_sales", Json.arr (r.constructiveSales.map fun s => Json.mkObj [
        ("position_id", toJson s.positionId), ("date", toJson (showDate s.date)), ("gain", toJson s.gain), ("rule", toJson s.rule)]).toArray),
    ("dividend_equivalents", Json.arr (r.dividendEquivalents.map fun d => Json.mkObj [
        ("position_id", toJson d.positionId), ("amount", toJson d.amount), ("rule", toJson d.rule)]).toArray),
    ("capitalized_263g", toJson r.capitalized263g)]

/-- Read a scenario, run the engine, render the result. -/
def runJson (input : String) : Except String Json := do
  let j ← Json.parse input
  let sc ← parseScenario j
  let c : Ctx := ⟨sc⟩
  pure c.run.render

end Derivatives
