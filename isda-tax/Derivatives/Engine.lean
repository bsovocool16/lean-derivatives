import Derivatives.S263g
import Derivatives.Extensions

/-!
# Engine: one taxpayer-year

Order of application:
1. §1.1092(b)-4T mixed straddle accounts.
2. §1.1092(b)-3T identified mixed straddles (applied before §1.1092(b)-1T, -3T(c)).
3. Every other position: §1256 (Module 1), §263(g) (Module 3), §1.1092(b)-2T character,
   §1092(a)(2) identified straddles.
4. §1.1092(b)-1T loss deferral over the year's losses and the losses carried in.
5. §1259 constructive sales, §1.871-15 dividend equivalents, §1.446-3 NPC timing
   (`Extensions`).
-/

namespace Derivatives

structure CarryLoss where
  positionId : String
  amount : Int
  character : Character
  rule : String

structure Result where
  byPosition : List PosResult
  carryLosses : List CarryLoss
  hpReset : List (String × Option Int × String)
  basisAdj : List (String × Int × String)
  mtmOut : List (String × Int)
  constructiveSales : List ConstructiveSale
  dividendEquivalents : List DividendEquivalent
  capitalized263g : Int

def Result.total (r : Result) : Split := r.byPosition.foldl (fun a p => a + p.split) {}

namespace Ctx

/-- Base treatment of a position outside the mixed-straddle elections. -/
def baseOut (c : Ctx) (p : Position) : PosOut := Id.run do
  let (cap, capTr) := c.capitalized263g p
  let idStr := c.inIdentifiedStraddle p
  let rules := c.straddleRulesApply p
  let disposedNow := c.closedInYear p
  let date := if disposedNow then p.closeDate.getD c.ye else c.ye
  if p.kind == .npc then
    return { id := p.id, date, trace := ["§1.446-3: notional principal contract; see npc_* entries"] }
  if c.isEff1256 p then
    match c.mtmGain p with
    | none => return { id := p.id }
    | some g0 =>
      let g := g0 - cap
      let cat := (classify1256 c.tp p).map C1256.toString |>.getD ""
      let how := if disposedNow then "§1256(c)(1): terminated or transferred during the year; treated as sold at fair market value"
                 else "§1256(a)(1): held at year end; treated as sold for fair market value on the last business day"
      let mut ch := char1256 c.tp p
      let mut tr := [s!"§1256(b): {cat}", how] ++ (if c.priorMtm p.id != 0 then [s!"§1256(a)(2): {c.priorMtm p.id} taken into account in prior years"] else []) ++ capTr
      if ch == .ordinary then
        tr := tr ++ ["§988(a)(1)(A): foreign currency gain or loss is ordinary (§1256(a)(3) applies only to capital gain or loss)"]
      else
        tr := tr ++ ["§1256(a)(3): 60 percent long-term, 40 percent short-term"]
      -- §1.1092(b)-2T(b)(1): loss on a straddle position entered into while an offsetting
      -- long-term non-1256 position is held is long-term.
      if g < 0 && rules && !idStr && ch == .sixtyForty then
        let lt := (c.offsetters p).find? fun q =>
          !c.isEff1256 q && q.openDate ≤ p.openDate && heldOn q p.openDate && c.wouldBeLT q p.openDate true
        match lt with
        | some q =>
          ch := .longTerm
          tr := tr ++ [s!"§1.1092(b)-2T(b)(1): offsetting position {q.id} held for the long-term period when this position was entered into; loss is long-term"]
        | none => pure ()
      let mtmOut := if c.heldAtYE p then some (c.priorMtm p.id + g0) else none
      return { id := p.id, realized := g, chunks := [⟨g, ch⟩].filter (·.amount != 0), date, deferrable := rules && !idStr,
               trace := tr, mtmOut }
  if isHedge p then
    if disposedNow then
      let g := p.gainAt (p.amountRealized.getD p.basis)
      return { id := p.id, realized := g, chunks := [⟨g, .ordinary⟩].filter (·.amount != 0), date,
               trace := ["§1256(e)(1)–(2): identified hedging transaction; §1256(a) does not apply", "§1221(a)(7): hedging gain or loss is ordinary", "§1092(e): straddle rules do not apply to hedging transactions"] }
    else return { id := p.id, trace := ["§1256(e)(1): identified hedging transaction held at year end; not marked"] }
  if !disposedNow then
    return { id := p.id, trace := capTr, basisAdjOut := cap }
  let g := p.gainAt (p.amountRealized.getD p.basis) - cap
  if !isCapital c.tp p then
    return { id := p.id, realized := g, chunks := [⟨g, .ordinary⟩].filter (·.amount != 0), date, deferrable := rules && !idStr, trace := capTr ++ ["ordinary: not a capital asset"] }
  let d := date
  let (s, hpTr) := c.hpStart p d
  -- §1092(f)(2): the stock's holding period excludes any period during which the taxpayer is the
  -- grantor of a qualified covered call with a strike below the applicable stock price.
  let itmDays : Int := if p.kind == .stock && p.side == .long then
      ((c.groupmates p).filter fun q => c.isQCC q && (q.strike.getD 0) < (q.applicableStockPrice.getD 0)).foldl
        (fun a q => a + max 0 (min d (q.closeDate.getD d) - max s q.openDate)) 0
    else 0
  let mut ch : Character := if isLT p.openDate (s + itmDays) d then .longTerm else .shortTerm
  let mut tr := capTr ++ hpTr ++ (if itmDays > 0 then [s!"§1092(f)(2): {itmDays} days as grantor of an in-the-money qualified covered call excluded from the holding period"] else []) ++
    [s!"§1222: holding period from {showDate s} to {showDate d}: {ch.toString}"]
  if g < 0 && rules && !idStr then
    let offs := c.offsetters p
    let mixed := c.inMixedStraddle p && (p :: offs).all (fun q => q.election == .none)
    let noNonLT := (p :: offs).all fun q => c.isEff1256 q || !c.wouldBeLT q d
    if mixed && noNonLT then
      ch := .sixtyForty
      tr := tr ++ ["§1.1092(b)-2T(b)(2): loss on non-1256 position of a mixed straddle with no long-term non-1256 position and no election: 60/40"]
    else
      let lt := offs.find? fun q =>
        !c.isEff1256 q && q.openDate ≤ p.openDate && heldOn q p.openDate && c.wouldBeLT q p.openDate true
      match lt with
      | some q =>
        ch := .longTerm
        tr := tr ++ [s!"§1.1092(b)-2T(b)(1): offsetting position {q.id} held for the long-term period when this position was entered into; loss is long-term"]
      | none => pure ()
  -- §1092(f)(1): loss on a qualified covered call with a strike below the applicable stock price
  -- is long-term if gain on the stock would be long-term.
  if g < 0 && c.isQCC p && (p.strike.getD 0) < (p.applicableStockPrice.getD 0) then
    let stockLT := (c.groupmates p).any fun q => q.kind == .stock && q.side == .long && heldOn q d && isLT q.openDate q.openDate d
    if stockLT then
      ch := .longTerm
      tr := tr ++ ["§1092(f)(1): loss on a qualified covered call with strike below the applicable stock price; optioned stock long-term; loss long-term"]
  if (c.groupmates p).any (fun q => c.qccPair p q) then
    tr := tr ++ ["§1092(c)(4)(A): stock and qualified covered call; not treated as a straddle"]
  return { id := p.id, realized := g, chunks := [⟨g, ch⟩].filter (·.amount != 0), date, deferrable := rules && !idStr, trace := tr }

def run (c : Ctx) : Result := Id.run do
  let (msaPos, msaAcct, _) := c.runAccounts
  let ims := c.identifiedMixedStraddles
  let imIds := ims.flatten.map (·.id)
  let imOuts := ims.flatMap c.runIdentified
  let others := c.sc.positions.filter fun p => p.election != .account && !imIds.contains p.id && p.openDate ≤ c.ye
  let baseOuts := others.map c.baseOut
  let mut outs : List PosOut := baseOuts ++ imOuts
  let mut basisAdj : List (String × Int × String) := []
  -- §1092(a)(2) identified straddles: losses go to basis of offsetting identified positions
  let mut extraChunks : List (String × Chunk) := []
  let mut idTrace : List (String × String) := []
  let mut lossOnId : List String := []
  for o in outs do
    match c.find? o.id with
    | some p =>
      if c.inIdentifiedStraddle p then
        let loss := -(o.chunks.filter (·.amount < 0) |>.foldl (fun a ch => a + ch.amount) 0)
        if loss > 0 then
          lossOnId := lossOnId ++ [p.id]
          let (alloc, tr) := c.identifiedStraddleLoss p loss
          idTrace := idTrace ++ [(p.id, tr.headD "")]
          for (qid, a) in alloc do
            match c.find? qid with
            | some q =>
              if c.closedInYear q && !c.heldAtYE q then
                let qch := (outs.find? (·.id == qid)).bind (·.chunks.head?) |>.map (·.character) |>.getD .shortTerm
                extraChunks := extraChunks ++ [(qid, ⟨-a, qch⟩)]
              else if c.heldAtYE q then basisAdj := basisAdj ++ [(qid, a, "§1092(a)(2)(A)(ii)")]
              else
                idTrace := idTrace ++ [(p.id, s!"GAP: offsetting identified position {qid} was disposed of in an earlier year; there is no basis left to increase, and §1092(a)(2)(A)(iv) bars the loss from being taken into account otherwise — {a} is lost permanently on a literal reading (FINDINGS.md)")]
            | none => pure ()
    | none => pure ()
  outs := outs.map fun o =>
    let o := if lossOnId.contains o.id then { o with chunks := o.chunks.filter (·.amount ≥ 0), trace := o.trace ++ ((idTrace.filter (·.1 == o.id)).map (·.2)) } else o
    let ex := (extraChunks.filter (·.1 == o.id)).map (·.2)
    if ex.isEmpty then o else { o with chunks := o.chunks ++ ex, trace := o.trace ++ [s!"§1092(a)(2)(A)(ii): basis increased by losses on offsetting identified positions: {ex.map (·.amount)}"] }
  -- §1.1092(b)-1T: loss events
  let ugAdj : String → Int := fun id => (outs.find? (·.id == id)).map (·.ugAdj) |>.getD 0
  let mut evs : List LossEvent := []
  let mut kept : List (String × Chunk) := []
  let mut trace1091 : List (String × String) := []
  for o in outs do
    match c.find? o.id with
    | some p =>
      for ch in o.chunks do
        if ch.amount < 0 && o.deferrable then
          evs := evs ++ [{ pos := p, amount := -ch.amount, character := ch.character, date := o.date, carried := false }]
        else if ch.amount < 0 && !o.deferrable && (p.kind == .stock || p.kind == .debt) && p.side == .long && !c.straddleRulesApply p then
          let (dis, adjs, tr) := c.washSale1091 p o.date (-ch.amount)
          if dis > 0 then
            kept := kept ++ [(p.id, ⟨ch.amount + dis, ch.character⟩)]
            trace1091 := trace1091 ++ (tr.map (p.id, ·))
            for (rid, a) in adjs do basisAdj := basisAdj ++ [(rid, a, "§1091(d)")]
            evs := evs  -- not a §1092 deferral
          else kept := kept ++ [(p.id, ch)]
        else kept := kept ++ [(p.id, ch)]
    | none => pure ()
  for dl in c.sc.deferredIn do
    if dl.rule == "1092a" then
      let p := (c.find? dl.positionId).getD { id := dl.positionId, kind := .forward, underlying := "", side := .long, openDate := c.ys }
      evs := evs ++ [{ pos := p, amount := dl.amount, character := dl.character, date := p.closeDate.getD c.ys, carried := true }]
  let lres := c.deferLosses ugAdj evs
  -- assemble per-position results
  let ids := (outs.map (·.id) ++ c.sc.deferredIn.map (·.positionId)).eraseDups
  let mut res : List PosResult := []
  for id in ids do
    let o? := outs.find? (·.id == id)
    let mine := lres.filter (·.ev.pos.id == id)
    let recd := (kept.filter (·.1 == id)).map (·.2) ++
      (mine.filter (·.allowed != 0)).map (fun r => ⟨-r.allowed, r.ev.character⟩)
    let deferred := mine.foldl (fun a r => a + r.deferred) 0
    let tr := (o?.map (·.trace)).getD [] ++ ((trace1091.filter (·.1 == id)).map (·.2)) ++
      mine.flatMap (fun r => (if r.ev.carried then [s!"§1.1092(b)-1T(b): {r.ev.amount} ({r.ev.character.toString}) carried in, treated as sustained this year"] else []) ++ r.trace ++
        (if r.ev.carried && r.allowed > 0 then [s!"§1.1092(b)-1T(c): released loss keeps its character ({r.ev.character.toString})"] else []))
    res := res ++ [{ id, realized := (o?.map (·.realized)).getD 0, recognized := recd, direct := {}, deferred, trace := tr }]
  for o in msaPos do
    res := res ++ [{ id := o.id, realized := o.realized, recognized := [], direct := {}, deferred := 0, trace := o.trace }]
  for o in msaAcct do
    res := res ++ [{ id := o.id, realized := o.directSplit.total, recognized := [], direct := o.directSplit, deferred := 0, trace := o.trace }]
  let carry := lres.filter (·.deferred > 0) |>.map fun r =>
    ({ positionId := r.ev.pos.id, amount := r.deferred, character := r.ev.character, rule := "1092a" } : CarryLoss)
  let hp := (c.sc.positions.filter fun p => c.heldAtYE p && c.straddleRulesApply p && !c.isEff1256 p &&
      (c.offsetters p).any (c.heldAtYE ·) && (p.election == .identified || !isLT p.openDate p.openDate (((c.offsetters p).map (·.openDate)).foldl min c.ye))).map
    fun p => (p.id, (none : Option Int), "§1.1092(b)-2T(a)(1): holding period suspended while an offsetting position is held")
  for o in outs do
    if o.basisAdjOut != 0 then basisAdj := basisAdj ++ [(o.id, o.basisAdjOut, "§263(g)(1) / §1.1092(b)-3T")]
  let mtm := (outs ++ msaPos).filterMap fun o => o.mtmOut.map (o.id, ·)
  let cap := others.foldl (fun a p => a + (c.capitalized263g p).1) 0
  -- Modules 4–6
  let ext := c.extensions
  res := res ++ ext.extraResults
  return { byPosition := res, carryLosses := carry, hpReset := hp ++ ext.hpReset, basisAdj := basisAdj ++ ext.basisAdj,
           mtmOut := mtm, constructiveSales := ext.constructiveSales, dividendEquivalents := ext.dividendEquivalents,
           capitalized263g := cap }

end Ctx
end Derivatives
