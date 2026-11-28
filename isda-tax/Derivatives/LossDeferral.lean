import Derivatives.MixedStraddle

/-!
# Module 2c — §1092(a) loss deferral

* §1092(a)(1)(A): a loss is taken into account only to the extent it exceeds unrecognized gain
  in offsetting positions; (a)(1)(B) the excess carries to the next year; (a)(3)(A)
  unrecognized gain is measured at the close of the year.
* §1.1092(b)-1T: wash-sale rule (a)(1) applied before the deferral rule (a)(2), which also
  counts successor positions and positions offsetting them; (b) carryover; (c) character.
* §1092(a)(2): identified straddles — the loss increases the basis of the offsetting
  identified positions instead.
* §1091 for a stock loss on a position not in a straddle (§1.1092(b)-1T(e), Example 18).
-/

namespace Derivatives

structure LossEvent where
  pos : Position
  amount : Int          -- positive
  character : Character
  date : Int
  carried : Bool
  rule : String := "1092a"
deriving Inhabited

structure LossResult where
  ev : LossEvent
  washDisallowed : Int
  straddleDeferred : Int
  trace : List String
deriving Inhabited

def LossResult.deferred (r : LossResult) : Int := r.washDisallowed + r.straddleDeferred
def LossResult.allowed (r : LossResult) : Int := r.ev.amount - r.deferred

/-- The arithmetic of §1092(a)(1)(A) / §1.1092(b)-1T(a)(2) for one group of losses sharing a pool
of unrecognized gain: each loss, in order, is deferred to the extent of the pool left. -/
def deferCore : Int → List Int → List Int
  | _, [] => []
  | pool, l :: ls => let d := max 0 (min l pool); d :: deferCore (pool - d) ls

/-! ## Deferral as a flow (default)

§1.1092(b)-1T(a)(2) limits each loss by the unrecognized gain in *its own* successor positions,
positions offsetting it, and positions offsetting its successors. Several losses can share
a gain position, and each dollar of gain can absorb only one dollar of loss. Read that way,
the most loss the rule defers is a maximum flow in a bipartite network: each loss is a source
with capacity equal to its amount, each gain position is a sink with capacity equal to its
unrecognized gain, and a loss connects only to its own (a)(2) positions. The (a)(1)
disallowance is applied "before" (a)(2) ((a), Examples 23–24) and uses up gain first. So the
network has a node for each loss's (a)(1) amount, connected to the same positions plus the loss's
wash replacements, and the flow is maximized for those nodes first. Then augmenting paths start
only from the (a)(2) nodes, and an augmenting path from the source never lowers the flow already
leaving another source. The result is a flow that is maximal overall *and* leaves the (a)(1)
flow at its maximum.

Nodes `0 … k-1` are the sources; `adj[i]` lists the sinks of source `i`. Edges between sources
and sinks have unbounded capacity. `phases` lists which sources may begin an augmenting path in
each phase. Returns the flow matrix (source × sink). Breadth-first augmenting paths
(Edmonds–Karp), with fuel as a bound on the number of augmentations. -/
def maxFlowPhased (srcCap : Array Int) (sinkCap : Array Int) (adj : Array (List Nat))
    (phases : List (List Nat)) : Array (Array Int) := Id.run do
  let k := srcCap.size
  let m := sinkCap.size
  let mut f : Array (Array Int) := Array.replicate k (Array.replicate m 0)
  let fuel := 4 * (k + m + 1) * (k + m + 1) * (k + 1) + 16
  for starts in phases do
    for _ in List.range fuel do
      let srcRes := (List.range k).toArray.map fun i => srcCap[i]! - (f[i]!).foldl (· + ·) 0
      let sinkRes := (List.range m).toArray.map fun j => sinkCap[j]! - (List.range k).foldl (fun a i => a + f[i]![j]!) 0
      let mut seenS : Array Bool := Array.replicate k false
      let mut seenT : Array Bool := Array.replicate m false
      let mut prevS : Array Nat := Array.replicate m 0
      let mut prevT : Array (Option Nat) := Array.replicate k none
      let mut queue : List Nat := []
      for i in starts do
        if i < k && srcRes[i]! > 0 && !seenS[i]! then
          seenS := seenS.set! i true
          queue := queue ++ [i]
      let mut found : Option Nat := none
      let mut steps := 0
      while !queue.isEmpty && found.isNone && steps < (k + m + 1) * (k + m + 1) do
        steps := steps + 1
        let i := queue.head!
        queue := queue.tail!
        for j in adj[i]! do
          if j < m && !seenT[j]! && found.isNone then
            seenT := seenT.set! j true
            prevS := prevS.set! j i
            if sinkRes[j]! > 0 then
              found := some j
            else
              for i2 in List.range k do
                if f[i2]![j]! > 0 && !seenS[i2]! then
                  seenS := seenS.set! i2 true
                  prevT := prevT.set! i2 (some j)
                  queue := queue ++ [i2]
      match found with
      | none => break
      | some jEnd =>
        let mut path : List (Nat × Nat × Bool) := []
        let mut j := jEnd
        let mut start := 0
        for _ in List.range (k + m + 1) do
          let i := prevS[j]!
          path := (i, j, true) :: path
          match prevT[i]! with
          | some j0 =>
            path := (i, j0, false) :: path
            j := j0
          | none =>
            start := i
            break
        let mut b := min srcRes[start]! sinkRes[jEnd]!
        for (i, j', fwd) in path do
          if !fwd then b := min b f[i]![j']!
        if b ≤ 0 then break
        for (i, j', fwd) in path do
          let row := f[i]!
          f := f.set! i (row.set! j' (if fwd then row[j']! + b else row[j']! - b))
  return f

/-! ### Soundness of the flow the engine uses

`maxFlowPhased` is imperative, so its loops carry no proof. The engine therefore does not use its
output directly. It goes through `flowChecked`, which tests the output against `flowSound` and
falls back to deferring nothing if the test fails. `flowChecked_sound` proves that whatever
`flowChecked` returns is sound. The two properties asked for are exactly the clauses of
`flowSound`:

* **own positions only:** a loss sends flow only to its own (a)(2) positions (the edge clause),
  and its total deferral is at most the total gain in those positions (the own-gain clause);
* **no gain used twice:** the flow into each position, summed over all losses, is at most that
  position's unrecognized gain (the column clause).

The theorem does not show the flow is *maximal*. That rests on Edmonds–Karp and on the tests.
It does show that the engine never defers more than the regulation allows. In every test, and in
all 600 differential seeds, the check never fails (the trace would say so). -/

def isum : List Int → Int
  | [] => 0
  | x :: xs => x + isum xs

def flowSound (srcCap sinkCap : List Int) (adj : List (List Nat)) (f : List (List Int)) : Bool :=
  f.length == srcCap.length &&
  (List.range srcCap.length).all (fun i =>
    let row := f.getD i []
    row.length == sinkCap.length &&
    (List.range sinkCap.length).all (fun j =>
      decide (0 ≤ row.getD j 0) && (row.getD j 0 == 0 || (adj.getD i []).contains j)) &&
    decide (isum row ≤ srcCap.getD i 0) &&
    decide (isum row ≤ isum (((adj.getD i []).eraseDups).map (sinkCap.getD · 0)))) &&
  (List.range sinkCap.length).all (fun j =>
    decide (isum (f.map (·.getD j 0)) ≤ sinkCap.getD j 0))

def zeroFlow (k m : Nat) : List (List Int) := List.replicate k (List.replicate m 0)

def flowChecked (srcCap sinkCap : List Int) (adj : List (List Nat)) (phases : List (List Nat)) :
    List (List Int) :=
  let f := (maxFlowPhased srcCap.toArray sinkCap.toArray adj.toArray phases).toList.map (·.toList)
  if flowSound srcCap sinkCap adj f then f else zeroFlow srcCap.length sinkCap.length

theorem isum_replicate_zero (m : Nat) : isum (List.replicate m 0) = 0 := by
  induction m with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, isum, ih]

theorem isum_nonneg (l : List Int) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ isum l := by
  induction l with
  | nil => simp [isum]
  | cons x xs ih =>
    have hx := h x (by simp)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [isum]; omega

theorem getD_replicate_zero (m j : Nat) : (List.replicate m (0 : Int)).getD j 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

/-- Deferring nothing is sound whenever the capacities are nonnegative. -/
theorem zeroFlow_sound (srcCap sinkCap : List Int) (adj : List (List Nat))
    (hs : ∀ i, 0 ≤ srcCap.getD i 0) (ht : ∀ j, 0 ≤ sinkCap.getD j 0) :
    flowSound srcCap sinkCap adj (zeroFlow srcCap.length sinkCap.length) = true := by
  have hrow : ∀ i, (zeroFlow srcCap.length sinkCap.length).getD i [] =
      if i < srcCap.length then List.replicate sinkCap.length 0 else [] := by
    intro i
    simp [zeroFlow, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    split <;> rfl
  have hcol : ∀ j, (zeroFlow srcCap.length sinkCap.length).map (·.getD j 0) =
      List.replicate srcCap.length 0 := by
    intro j; simp only [zeroFlow, List.map_replicate, getD_replicate_zero]
  simp only [flowSound, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range,
    decide_eq_true_eq]
  refine ⟨⟨by simp [zeroFlow], ?_⟩, ?_⟩
  · intro i hi
    rw [hrow i]; simp only [hi, ite_true]
    refine ⟨⟨⟨by simp, ?_⟩, ?_⟩, ?_⟩
    · intro j _; rw [getD_replicate_zero]; simp
    · rw [isum_replicate_zero]; exact hs i
    · rw [isum_replicate_zero]
      apply isum_nonneg
      intro x hx
      simp only [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      exact ht j
  · intro j _
    rw [hcol j, isum_replicate_zero]; exact ht j

/-- **Flow soundness.** With nonnegative capacities, the flow the engine uses defers each loss
only against its own (a)(2) positions, by at most their total gain, and never uses any
position's gain twice. -/
theorem flowChecked_sound (srcCap sinkCap : List Int) (adj : List (List Nat)) (phases : List (List Nat))
    (hs : ∀ i, 0 ≤ srcCap.getD i 0) (ht : ∀ j, 0 ≤ sinkCap.getD j 0) :
    flowSound srcCap sinkCap adj (flowChecked srcCap sinkCap adj phases) = true := by
  dsimp only [flowChecked]
  split
  · assumption
  · exact zeroFlow_sound srcCap sinkCap adj hs ht

namespace Ctx

/-- §1.1092(b)-1T(a)(1) / §1091(a): is `q` substantially identical stock or securities (or a
contract or option to acquire them) relative to the loss position `lp`? Default: long stock or
debt of the same kind on the same underlying; overridable per position. -/
def isWashReplacement (lp q : Position) : Bool :=
  q.id != lp.id &&
  match q.washRepl with
  | some b => b && q.underlying == lp.underlying
  | none => q.side == .long && q.kind == lp.kind && q.underlying == lp.underlying &&
            (lp.kind == .stock || lp.kind == .debt) && lp.side == .long

/-- Replacements acquired within 30 days before or after the disposition on day `d`. -/
def washReplacements (c : Ctx) (lp : Position) (d : Int) : List Position :=
  c.sc.positions.filter fun q =>
    isWashReplacement lp q && d - 30 ≤ q.openDate && q.openDate ≤ d + 30

/-- Positions whose unrecognized gain limits a loss on `lp` disposed of on day `d`
(§1.1092(b)-1T(a)(2)(i)–(iii)): successor positions, positions offsetting the loss position,
and positions offsetting any successor position. -/
def relevantPositions (c : Ctx) (lp : Position) (d : Int) : List Position :=
  let succ := c.successors lp d
  let all := succ ++ c.offsetters lp ++ succ.flatMap c.offsetters
  (all.filter (·.id != lp.id)).foldl (fun acc q => if acc.any (·.id == q.id) then acc else acc ++ [q]) []

/-- §1092(a)(3)(A): unrecognized gain at the close of the year — the excess of fair market
value over basis for a position still held, zero if the position has a loss. A section 1256
contract held at year end has no unrecognized gain (it is marked to market, §1256(a)(1)).
`adj` subtracts gain already recognized (e.g. §1.1092(b)-3T(b)(6) deemed sales). -/
def unrecognizedGain (c : Ctx) (adj : String → Int) (q : Position) : Int :=
  if !c.heldAtYE q then 0
  else if c.isEff1256 q || q.election == .account then 0
  else max 0 (q.gainAt (q.fmvYearEnd.getD q.basis) - adj q.id)

/-- Legacy pooling (`options.loss_deferral = "pooled"`): losses whose (a)(2) position sets overlap
are merged into one pool, and each loss is deferred in order against the whole pool. This
over-defers: a loss can be absorbed by gain in a position that is not one of its own (a)(2)
positions (differential testing, seeds 265, 409, 447). Kept for comparison. -/
def deferPooled (c : Ctx) (adj : String → Int) (evs : List LossEvent) (rel : List (List String))
    (wash : List Int) (washTr : List (List String)) : List LossResult := Id.run do
  -- components of loss events linked through shared relevant positions
  let n := evs.length
  let mut comp : Array Nat := (List.range n).toArray
  for i in List.range n do
    for j in List.range n do
      if i < j then
        let ri := rel[i]!
        let rj := rel[j]!
        let link := ri.any rj.contains || ri.contains (evs[j]!.pos.id) || rj.contains (evs[i]!.pos.id) ||
                    evs[i]!.pos.id == evs[j]!.pos.id
        if link then
          let a := comp[i]!
          let b := comp[j]!
          if a != b then
            comp := comp.map fun x => if x == b then a else x
  let mut results : List LossResult := []
  let mut pools : List (Nat × Int) := []
  -- pool of unrecognized gain per component, net of wash-sale disallowance ((a)(2) "exceeds")
  for k in (comp.toList.eraseDups) do
    let idxs := (List.range n).filter (comp[·]! == k)
    let posIds := (idxs.flatMap (rel[·]!)).eraseDups
    let ug : Int := posIds.foldl (fun (a : Int) id => a + match c.find? id with | some q => c.unrecognizedGain adj q | none => 0) 0
    let washTot : Int := idxs.foldl (fun (a : Int) i => a + wash[i]!) 0
    pools := pools ++ [(k, max 0 (ug - washTot))]
  -- (a)(2): within each component, losses (net of (a)(1)) are deferred against the pool in order
  let mut d2s : Array Int := Array.replicate n 0
  for (k, pool) in pools do
    let idxs := (List.range n).filter (comp[·]! == k)
    let ds := deferCore pool (idxs.map fun i => evs[i]!.amount - wash[i]!)
    for (i, d) in idxs.zip ds do
      d2s := d2s.set! i d
  for i in List.range n do
    let e := evs[i]!
    let k := comp[i]!
    let pool := (pools.find? (·.1 == k)).map (·.2) |>.getD 0
    let rem := e.amount - wash[i]!
    let d2 := d2s[i]!
    let relIds := rel[i]!
    let tr := washTr[i]! ++
      (if relIds.isEmpty then ["§1.1092(b)-1T(a)(2): no successor or offsetting position; nothing to defer against"]
       else [s!"§1.1092(b)-1T(a)(2): successor/offsetting positions {relIds}; unrecognized gain in excess of (a)(1) disallowance {pool}; {d2} of {rem} deferred"])
    results := results ++ [{ ev := e, washDisallowed := wash[i]!, straddleDeferred := d2, trace := tr }]
  return results

/-- Apply §1.1092(b)-1T to all loss events of the year. -/
def deferLosses (c : Ctx) (adj : String → Int) (evs : List LossEvent) : List LossResult := Id.run do
  let evs := evs.mergeSort fun a b =>
    if a.carried != b.carried then a.carried else if a.date != b.date then a.date < b.date else a.pos.id ≤ b.pos.id
  -- (a)(1) wash-sale disallowance: replacement still held at year end (§1.1092(b)-1T(b)).
  let mut avail : List (String × Int) := []
  let mut wash : List Int := []
  let mut washTr : List (List String) := []
  for e in evs do
    let reps := (c.washReplacements e.pos e.date).filter c.heldAtYE
    if c.tp.dealerInSecurities || reps.isEmpty || e.pos.qty ≤ 0 then
      wash := wash ++ [0]
      washTr := washTr ++ [if c.tp.dealerInSecurities && !reps.isEmpty then ["§1.1092(b)-1T(d)(2): dealer in securities; (a)(1) does not apply"] else []]
    else
      let mut need := e.pos.qty
      let mut got : Int := 0
      for r in reps do
        let used := getAssoc avail r.id
        let hv := r.qty - used
        let take := min hv need
        if take > 0 then
          avail := updAssoc avail r.id (· + take)
          need := need - take
          got := got + take
      let dis := e.amount * got / e.pos.qty
      wash := wash ++ [dis]
      washTr := washTr ++ [[s!"§1.1092(b)-1T(a)(1): substantially identical property ({got} of {e.pos.qty} units, {reps.map (·.id)}) acquired within 30 days of {showDate e.date} and held at year end; {dis} disallowed"]]
  let rel := evs.map fun e => (c.relevantPositions e.pos e.date).map (·.id)
  if c.sc.pooledDeferral then
    return c.deferPooled adj evs rel wash washTr
  let n := evs.length
  let washIds := evs.map fun e => ((c.washReplacements e.pos e.date).filter c.heldAtYE).map (·.id)
  let sinks : List String := (rel.flatten ++ washIds.flatten).eraseDups
  let sinkIdx := fun (id : String) => sinks.findIdx (· == id)
  let sinkCap := sinks.toArray.map fun id => match c.find? id with | some q => c.unrecognizedGain adj q | none => 0
  let srcCap := (wash ++ (List.range n).map (fun i => evs[i]!.amount - wash[i]!)).toArray
  let adjW := (List.range n).map fun i => ((rel[i]! ++ washIds[i]!).eraseDups).map sinkIdx
  let adjL := (List.range n).map fun i => rel[i]!.map sinkIdx
  let adjAll := adjW ++ adjL
  let phases := [List.range n, (List.range n).map (n + ·)]
  let raw := (maxFlowPhased srcCap sinkCap adjAll.toArray phases).toList.map (·.toList)
  let checkOk := flowSound srcCap.toList sinkCap.toList adjAll raw
  let f := (flowChecked srcCap.toList sinkCap.toList adjAll phases).toArray.map (·.toArray)
  let mut results : List LossResult := []
  for i in List.range n do
    let e := evs[i]!
    let row := f[n + i]!
    let d2 := row.foldl (· + ·) 0
    let rem := e.amount - wash[i]!
    let relIds := rel[i]!
    let used := (List.range sinks.length).filterMap fun (j : Nat) =>
      let x : Int := row[j]!
      if x > 0 then some s!"{sinks[j]!} {x}" else none
    let tr := washTr[i]! ++ (if checkOk then [] else ["FLOW CHECK FAILED: no (a)(2) deferral applied (flowChecked fallback)"]) ++
      (if relIds.isEmpty then ["§1.1092(b)-1T(a)(2): no successor or offsetting position; nothing to defer against"]
       else [s!"§1.1092(b)-1T(a)(2): successor/offsetting positions {relIds}; {d2} of {rem} deferred against their unrecognized gain left after (a)(1)" ++
             (if used.isEmpty then "" else s!" ({String.intercalate ", " used})")])
    results := results ++ [{ ev := e, washDisallowed := wash[i]!, straddleDeferred := d2, trace := tr }]
  return results

/-- §1091(a) for a loss on stock or securities that is not a straddle position: disallowed to
the extent of substantially identical property acquired within the 61-day window; the
disallowed loss is added to the replacement's basis (§1091(d)). -/
def washSale1091 (c : Ctx) (p : Position) (d : Int) (loss : Int) : Int × List (String × Int) × List String :=
  if c.tp.dealerInSecurities || loss ≤ 0 || p.qty ≤ 0 then (0, [], [])
  else
    let reps := c.washReplacements p d
    if reps.isEmpty then (0, [], [])
    else
      let got := min p.qty (reps.foldl (fun a r => a + r.qty) 0)
      let dis := loss * got / p.qty
      let adjs := allocate (reps.map fun r => (r.id, r.qty)) dis
      (dis, adjs, [s!"§1091(a): not part of a straddle (§1.1092(b)-1T(e)); substantially identical stock acquired within 30 days of {showDate d} ({reps.map (·.id)}); {dis} disallowed and added to replacement basis (§1091(d))"])

/-- §1092(a)(2)(A)(ii)–(iv): a loss on a position of an identified straddle increases the basis
of each offsetting position in the identified straddle in proportion to its unrecognized gain,
and (iv) is not otherwise taken into account. §1092(a)(3)(B): that unrecognized gain is the
excess of fair market value at the time of determination over fair market value when the position
was identified (taken as the day the last position of the straddle was entered into; the mark on
that day, or cost for a position entered into that day). (iii): if (ii) increases no basis, the
increase must be made in a reasonable, consistently applied manner totalling the loss; the model
splits it equally. -/
def identifiedStraddleLoss (c : Ctx) (p : Position) (loss : Int) : List (String × Int) × List String :=
  let grp := (c.sc.identifiedStraddles.filter (·.contains p.id)).flatten
  let members := c.sc.positions.filter (fun q => grp.contains q.id)
  let idDay := members.foldl (fun a q => max a q.openDate) p.openDate
  let offs := (c.offsetters p).filter (fun q => grp.contains q.id)
  let ug := offs.map fun q =>
    let now := if c.heldAtYE q then q.fmvYearEnd.getD q.basis else q.amountRealized.getD q.basis
    let atId := if q.openDate == idDay then (match q.side with | .long => q.basis | .short => q.basis)
                else (c.markOn q idDay).getD q.basis
    (q.id, max 0 (q.gainAt now - q.gainAt atId))
  let tot := ug.foldl (fun a (_, x) => a + x) 0
  let alloc := allocate ug loss
  (alloc, [s!"§1092(a)(2)(A)(ii), (iv): loss {loss} on identified straddle position not taken into account; added to basis of offsetting positions {alloc} (unrecognized gain measured from identification, §1092(a)(3)(B))" ++
           (if tot == 0 then " — §1092(a)(2)(A)(iii): no unrecognized gain; split equally as a reasonable method" else "")])

end Ctx
end Derivatives
