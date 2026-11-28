import Tax
open Tax.Hedging
/-- Alternative reading of (g)(1)(ii): "as if not identified" means (f) is treated as failed. -/
def permitted' (f : Facts) (s : Sign) (c : Character) : Bool :=
  if f.idSameDay && !f.hedge && f.inadvertent && f.consistent && s == .gain then g2 f true s c
  else permitted f s c
theorem alt_item_id_irrelevant : allFacts.all (fun f => f.idSameDay → [Sign.gain, .loss].all (fun s =>
    [Character.ordinary, .capital].all (fun c =>
      permitted' f s c == permitted' { f with idItem := !f.idItem } s c))) = true := by decide
theorem alt_relief :
    permitted' ⟨false, true, false, true, true, true⟩ .gain .capital = false ∧
    permitted' ⟨false, true, true, true, true, true⟩ .gain .capital = false := by decide
theorem alt_no_reverse : allFacts.all (fun f =>
    !(permitted' f .gain .capital && !permitted' f .gain .ordinary &&
      permitted' f .loss .ordinary && !permitted' f .loss .capital)) = true := by decide
