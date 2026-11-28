import Derivatives.Basic

/-!
# Module 1 — IRC §1256: section 1256 contracts marked to market

Statute text is cited by subsection from the Internal Revenue Code (26 U.S.C.); regulation
text from the eCFR Title 26 bulk XML in `data/`.
-/

namespace Derivatives

/-- The taxpayer-year under analysis. -/
structure Ctx where
  sc : Scenario
deriving Inhabited

namespace Ctx
def ys (c : Ctx) : Int := yearStart c.sc.year
def ye (c : Ctx) : Int := yearEnd c.sc.year
def tp (c : Ctx) : Taxpayer := c.sc.taxpayer
def find? (c : Ctx) (id : String) : Option Position := c.sc.positions.find? (·.id == id)
def priorMtm (c : Ctx) (id : String) : Int :=
  match c.sc.priorMtm.find? (·.1 == id) with | some (_, v) => v | none => 0
end Ctx

/-- Categories of §1256(b)(1). -/
inductive C1256 where
  | rfc | fcc | nonequityOption | dealerEquityOption | dealerSecuritiesFutures
deriving Repr, BEq, DecidableEq

def C1256.toString : C1256 → String
  | .rfc => "regulated futures contract (§1256(b)(1)(A), (g)(1))"
  | .fcc => "foreign currency contract (§1256(b)(1)(B), (g)(2))"
  | .nonequityOption => "nonequity option (§1256(b)(1)(C), (g)(3))"
  | .dealerEquityOption => "dealer equity option (§1256(b)(1)(D), (g)(4))"
  | .dealerSecuritiesFutures => "dealer securities futures contract (§1256(b)(1)(E), (g)(9))"

/-- §1256(b): is `p` a section 1256 contract, and of which category?

* (b)(1)(A) / (g)(1) regulated futures contract: marked-to-market margining and traded on or
  subject to the rules of a qualified board or exchange (`listed`).
* (b)(1)(B) / (g)(2) foreign currency contract: the schema's `foreign_currency_contract` kind is
  taken to assert the (g)(2)(A)(i)–(iii) interbank-market conditions.
* (b)(1)(C) / (g)(3) nonequity option: any *listed* option that is not an equity option.
* (b)(1)(D) / (g)(4) dealer equity option: a listed equity option of an options dealer
  ((g)(8)) bought or granted in the normal course of dealing.
* (b)(1)(E) / (g)(9) dealer securities futures contract.
* (b)(2)(A) excludes non-dealer securities futures contracts; (b)(2)(B) excludes swaps,
  caps, floors and similar agreements, so an `npc` is never a section 1256 contract. -/
def classify1256 (tp : Taxpayer) (p : Position) : Option C1256 :=
  match p.kind with
  | .rfc =>
    if !p.listed then none
    else if p.securitiesFutures then
      (if tp.isOptionsDealer then some .dealerSecuritiesFutures else none)
    else some .rfc
  | .fcc => some .fcc
  | .nonequityOption => if p.listed then some .nonequityOption else none
  | .dealerEquityOption => if p.listed && tp.isOptionsDealer then some .dealerEquityOption else none
  | _ => none

/-- Positions declared in the same straddle group as `p`. -/
def Ctx.groupmates (c : Ctx) (p : Position) : List Position :=
  let ids := (c.sc.straddles.filter (·.contains p.id)).flatten.eraseDups
  c.sc.positions.filter fun q => ids.contains q.id && q.id != p.id

/-- §1256(d)(1): a mixed-straddle election for a straddle takes its 1256 contracts out of §1256.
The election is read off any position of a declared straddle group containing `p`. -/
def Ctx.elected1256d (c : Ctx) (p : Position) : Bool :=
  p.election == .e1256d || (c.groupmates p).any (·.election == .e1256d)

/-- §1256(e)(1): subsection (a) does not apply to a hedging transaction, defined in (e)(2) as
one identified as such (§1.1256(e)-1(a): before the close of the day entered into). Under
(e)(3)(A) the exception is unavailable to a syndicate; the schema has no syndicate taxpayer, so
see `isSyndicate` for the (e)(3)(B) / §1.1256(e)-2 test. -/
def isHedge (p : Position) : Bool := p.identifiedHedge

/-- A section 1256 contract to which §1256(a) applies this year: classified under (b), not a
hedging transaction (e)(1), and not in a straddle with a (d) election. -/
def Ctx.isEff1256 (c : Ctx) (p : Position) : Bool :=
  (classify1256 c.tp p).isSome && !isHedge p && !c.elected1256d p

/-- §1256(e)(3)(B), §1.1256(e)-2(a): an entity (other than a C corporation) is a syndicate if more
than 35 percent of its losses for the year are allocable to limited partners or limited
entrepreneurs (§461(k)(4)); §1.1256(e)-2(b): losses are computed without regard to §163(j). Arguments: total loss for the year, and the part allocated to
limited owners (both as positive cents). -/
def isSyndicate (totalLoss allocatedToLimited : Int) : Bool :=
  totalLoss > 0 && allocatedToLimited * 100 > totalLoss * 35

/-- §1.1256(e)-2(c) example: gross receipts $5,000,000, non-interest expenses $4,500,000,
interest $600,000 (§163(j) disregarded, (b)), net loss $100,000, half allocated to B, a
limited owner. The entity is a syndicate. -/
example :
    let netLoss : Int := (4_500_000_00 + 600_000_00) - 5_000_000_00
    isSyndicate netLoss (netLoss / 2) = true := by decide

/-- Does the position's gain or loss have capital character? A foreign currency contract is a
§988 transaction, so its gain is ordinary under §988(a)(1)(A) (the schema carries no
§988(a)(1)(B) election), and §1256(f)(2) keeps §1256(a)(3) from applying to ordinary gain; a
hedge is ordinary (§1221(a)(7); §1256(f)(1) denies capital gain treatment to property identified
as part of a hedging transaction); otherwise capital unless `capital_asset: false` (a trader's
1256 contracts are capital under §1256(f)(3)). -/
def isCapital (tp : Taxpayer) (p : Position) : Bool :=
  if isHedge p then false
  else if classify1256 tp p == some .fcc then p.capitalAsset.getD false
  else p.capitalAsset.getD true

/-- §1256(a)(1)–(2) and (c)(1): gain or loss on a section 1256 contract for the year. A
contract held at year end is treated as sold for its fair market value on the last business
day (`fmv_year_end`); one terminated or transferred during the year (offset, delivery,
exercise, assignment, lapse) is treated as sold at its value then (`amount_realized`).
(a)(2): gain or loss taken into account in prior years is subtracted. -/
def Ctx.mtmGain (c : Ctx) (p : Position) : Option Int :=
  if p.openDate > c.ye then none
  else match p.closeDate with
    | some d =>
      if d < c.ys then none
      else if d ≤ c.ye then some (p.gainAt (p.amountRealized.getD p.basis) - c.priorMtm p.id)
      else some (p.gainAt (p.fmvYearEnd.getD p.basis) - c.priorMtm p.id)
    | none => some (p.gainAt (p.fmvYearEnd.getD p.basis) - c.priorMtm p.id)

/-- §1256(a)(3): gain or loss on a section 1256 contract is 40 percent short-term and 60 percent
long-term capital gain or loss, without regard to holding period; §1256(f)(2): not if it would
otherwise be ordinary. -/
def char1256 (tp : Taxpayer) (p : Position) : Character :=
  if isCapital tp p then .sixtyForty else .ordinary

end Derivatives
