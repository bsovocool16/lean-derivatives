/-!
# Hedging transactions: character of gain and loss under Treas. Reg. §1.1221-2

Source: 26 CFR 1.1221-2 (eCFR through 18 Nov 2026), paragraphs (a), (f) and (g), and
§1.1256(e)-1(c). Single taxpayer, no consolidated group.

The rules, as modelled:
* (a)(1)–(2): property in a hedging transaction (as defined in (b)) is not a capital asset, so gain and
  loss are ordinary, "except as provided in paragraph (g)(2)".
* (f)(1): the hedge must be identified before the close of the day it is entered into.
  (f)(2): the hedged item must be identified within 35 days.
* (g)(1)(i): a same-day identification is binding as to gain "whether or not all of the requirements of
  paragraph (f) ... are satisfied". If the transaction is not in fact a hedge, loss is capital.
* (g)(1)(ii): an identification made by inadvertent error on a non-hedge, by a taxpayer that treats
  all its transactions consistently, makes the gain's character "as if the transaction had not been
  identified". The model routes that case through (g)(2).
* (g)(2)(i): with no (f)(1) identification, the transaction is not a hedging transaction.
* (g)(2)(ii): with no identification satisfying all of (f), a real hedge, inadvertent error and
  consistent treatment of all hedges, the taxpayer "may" treat gain or loss as ordinary.
* (g)(2)(iii): with no identification satisfying all of (f) and "no reasonable grounds" for treating
  the transaction as anything but a hedge, gain is ordinary.

Because (g)(2)(ii) says "may", the model is a relation: `permitted f s c` says character `c` is allowed
for a result of sign `s` on facts `f`.
-/

namespace Tax.Hedging

structure Facts where
  /-- a hedging transaction as defined in (b) -/
  hedge : Bool
  /-- (f)(1) same-day identification -/
  idSameDay : Bool
  /-- (f)(2) hedged item identified within 35 days (with (f)(3)–(4) content) -/
  idItem : Bool
  /-- the identification, or failure to identify, was inadvertent error -/
  inadvertent : Bool
  /-- (g)(1)(ii)(C) / (g)(2)(ii)(C): consistent treatment in all open years -/
  consistent : Bool
  /-- (g)(2)(iii): no reasonable grounds to treat as other than a hedge -/
  noGrounds : Bool
  deriving DecidableEq, Repr

inductive Sign | gain | loss deriving DecidableEq, Repr
inductive Character | ordinary | capital deriving DecidableEq, Repr

def allOfF (f : Facts) : Bool := f.idSameDay && f.idItem

/-- (g)(2), for a transaction treated as unidentified. `fFailed` says whether (f) as a whole was
unmet, which is what (ii) and (iii) key on. -/
def g2 (f : Facts) (fFailed : Bool) : Sign → Character → Bool
  | .gain, c =>
    if fFailed && f.noGrounds then c == .ordinary                       -- (iii)
    else if fFailed && f.hedge && f.inadvertent && f.consistent then true -- (ii): either
    else c == .capital                                                   -- (i)
  | .loss, c =>
    if fFailed && f.hedge && f.inadvertent && f.consistent then true
    else c == .capital

def permitted (f : Facts) (s : Sign) (c : Character) : Bool :=
  if f.idSameDay then
    -- (g)(1)
    if !f.hedge && f.inadvertent && f.consistent && s == .gain then
      g2 f (!allOfF f) s c                                   -- (g)(1)(ii): as if not identified
    else match s with
      | .gain =>
        -- (g)(1)(i) binding as to gain; (g)(2)(ii)–(iii) can only add "ordinary" again
        c == .ordinary
      | .loss =>
        if f.hedge then c == .ordinary                        -- (a): a real hedge
        else
          -- not a hedge: capital under (g)(1)(i), unless (g)(2)(ii) relief applies (it needs a hedge)
          c == .capital
  else
    g2 f true s c

def allFacts : List Facts := Id.run do
  let bs := [true, false]
  let mut out := []
  for a in bs do for b in bs do for c in bs do for d in bs do for e in bs do for g in bs do
    out := ⟨a, b, c, d, e, g⟩ :: out
  return out

theorem allFacts_complete (f : Facts) : f ∈ allFacts := by
  cases f with
  | mk a b c d e g => cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> decide

/-- Totality: every set of facts allows at least one character for gain and for loss. -/
theorem total : allFacts.all (fun f => [Sign.gain, .loss].all (fun s =>
    permitted f s .ordinary || permitted f s .capital)) = true := by decide

/-- Once (f)(1) is met, (f)(2) matters in exactly one corner: a non-hedge identified by inadvertent
error, by a consistent taxpayer with no reasonable grounds to treat it as anything but a hedge
(`relief_needs_item_id`). Everywhere else, identifying the hedged item late or never changes nothing. -/
def corner (f : Facts) : Bool := !f.hedge && f.inadvertent && f.consistent && f.noGrounds

theorem item_id_irrelevant : allFacts.all (fun f => (f.idSameDay && !corner f) → [Sign.gain, .loss].all (fun s =>
    [Character.ordinary, .capital].all (fun c =>
      permitted f s c == permitted { f with idItem := !f.idItem } s c))) = true := by decide

/-- The rules can whipsaw a taxpayer: ordinary gain with capital loss on the same transaction. -/
theorem whipsaw_exists : ∃ f ∈ allFacts,
    permitted f .gain .ordinary && !permitted f .gain .capital &&
    permitted f .loss .capital && !permitted f .loss .ordinary := by
  exact ⟨⟨false, true, true, false, false, false⟩, by decide, by decide⟩

/-- But never in the taxpayer's favour: no facts force capital gain together with ordinary loss. -/
theorem no_reverse_whipsaw : allFacts.all (fun f =>
    !(permitted f .gain .capital && !permitted f .gain .ordinary &&
      permitted f .loss .ordinary && !permitted f .loss .capital)) = true := by decide

/-- A real hedge identified on the day is ordinary both ways, whatever else is true. -/
theorem identified_hedge_ordinary : allFacts.all (fun f => (f.hedge && f.idSameDay) →
    (permitted f .gain .ordinary && !permitted f .gain .capital &&
     permitted f .loss .ordinary && !permitted f .loss .capital)) = true := by decide

/-- (g)(1)(ii) relief is undone by (g)(2)(iii): an inadvertent identification of a non-hedge, where the
taxpayer also lacks reasonable grounds and skipped the hedged-item identification, still gives
ordinary gain. Inadvertent-identification relief works only for a taxpayer who completed (f)(2),
the step the rules otherwise never enforce. -/
theorem relief_needs_item_id :
    permitted ⟨false, true, false, true, true, true⟩ .gain .capital = false ∧
    permitted ⟨false, true, true, true, true, true⟩ .gain .capital = true := by decide

end Tax.Hedging
