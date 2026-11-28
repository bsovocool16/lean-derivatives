import Derivatives.Straddle

/-!
# Module 2b — mixed straddles

* §1.1092(b)-3T: straddle-by-straddle identification (§1092(b)(2)(A)(i)(I)), with
  §1.1092(b)-3T(b)(6) (straddles established on or before August 18, 2014) and §1.1092(b)-6
  (after that date) for gain accrued before the straddle.
* §1.1092(b)-4T: mixed straddle accounts (§1092(b)(2)(A)(i)(II)).
-/

namespace Derivatives

/-- Per-position output before loss deferral. -/
structure PosOut where
  id : String
  realized : Int := 0
  /-- recognized before §1092(a) deferral, with character -/
  chunks : List Chunk := []
  /-- day of the (deemed) disposition, for §1.1092(b)-1T -/
  date : Int := 0
  /-- losses here are subject to §1092(a) / §1.1092(b)-1T -/
  deferrable : Bool := false
  trace : List String := []
  /-- basis adjustment carried to the next year -/
  basisAdjOut : Int := 0
  /-- gain already recognized, excluded from unrecognized gain -/
  ugAdj : Int := 0
  /-- `prior_1256_mtm` for next year, if this is a 1256 contract held at year end -/
  mtmOut : Option Int := none
  /-- the mixed straddle account split, for account pseudo-positions -/
  directSplit : Split := {}
deriving Inhabited

def sgn (x : Int) : Int := if x > 0 then 1 else if x < 0 then -1 else 0
def opp (a b : Int) : Bool := a * b < 0

/-- "Attributable to": net `n` (non-1256) against `s` (1256). If they have opposite signs the
net takes the character of the larger side (short-term for non-1256, 60/40 for 1256); if not,
each keeps its own (§1.1092(b)-3T(b)(2)–(3), -4T(c)(1)). Ties go to the 1256 side. -/
def attrib (n s : Int) : List Chunk :=
  let cs := if opp n s then
      (if s.natAbs ≥ n.natAbs then [⟨n + s, .sixtyForty⟩] else [⟨n + s, .shortTerm⟩])
    else [⟨n, .shortTerm⟩, ⟨s, .sixtyForty⟩]
  cs.filter (·.amount != 0)

def updAssoc (l : List (String × Int)) (k : String) (f : Int → Int) : List (String × Int) :=
  if l.any (·.1 == k) then l.map (fun (k', v) => if k' == k then (k', f v) else (k', v)) else (k, f 0) :: l
def getAssoc (l : List (String × Int)) (k : String) : Int :=
  match l.find? (·.1 == k) with | some (_, v) => v | none => 0

namespace Ctx

/-- Identified mixed straddles: declared straddle groups whose positions carry the
`identified_mixed_straddle` election. -/
def identifiedMixedStraddles (c : Ctx) : List (List Position) :=
  (c.sc.straddles.map fun g => c.sc.positions.filter fun p => g.contains p.id && p.election == .identified)
    |>.filter (fun s => s.length ≥ 2)
    |>.foldl (fun acc s => if acc.any (fun a => a.map (·.id) == s.map (·.id)) then acc else acc ++ [s]) []

/-- Allocate `x` across positions proportionally to weights (remainder to the last). -/
def allocate (ws : List (String × Int)) (x : Int) : List (String × Int) :=
  let tot := ws.foldl (fun a (_, w) => a + w) 0
  if ws.isEmpty then []
  else if tot == 0 then
    let n : Int := ws.length
    let each := x / n
    ws.mapIdx fun i (k, _) => (k, if i + 1 == ws.length then x - each * (n - 1) else each)
  else
    let parts := ws.map fun (k, w) => (k, x * w / tot)
    let used := parts.foldl (fun a (_, v) => a + v) 0
    match parts.reverse with
    | [] => []
    | (k, v) :: rest => (rest.reverse) ++ [(k, v + (x - used))]

/-- §1.1092(b)-3T for one identified mixed straddle `S`. -/
def runIdentified (c : Ctx) (S : List Position) : List PosOut := Id.run do
  let cut2014 := daysFromCivil 2014 8 18
  let est := S.foldl (fun a p => max a p.openDate) (S.head!.openDate)
  let pre2014 := est ≤ cut2014
  let is1256 := fun (p : Position) => c.isEff1256 p
  let tr0 := s!"§1.1092(b)-3T: part of a section 1092(b)(2) identified mixed straddle established {showDate est}"
  let mut outs : List PosOut := S.map fun p => ({ id := p.id, date := c.ye, deferrable := true, trace := [tr0] } : PosOut)
  let addTo := fun (outs : List PosOut) (id : String) (f : PosOut → PosOut) =>
    outs.map fun o => if o.id == id then f o else o
  -- adjustments: gain already accounted for (pre-straddle accrual and offsets used)
  let mut adj : List (String × Int) := []
  -- pre-straddle accrued gain: (b)(6) for est ≤ 2014-08-18, §1.1092(b)-6 after
  for p in S do
    if p.openDate < est then
      match c.markOn p (est - 1) with
      | none =>
        outs := addTo outs p.id fun o => { o with trace := o.trace ++ [s!"no mark on {showDate (est - 1)}: pre-straddle accrual taken as zero"] }
      | some v =>
        let g := p.gainAt v - (if is1256 p then c.priorMtm p.id else 0)
        adj := updAssoc adj p.id (· + g)
        let ch : Character := if is1256 p then char1256 c.tp p
          else if isLT p.openDate p.openDate (est - 1) then .longTerm else .shortTerm
        if pre2014 then
          if c.ys ≤ est - 1 && est - 1 ≤ c.ye then
            outs := addTo outs p.id fun o => { o with realized := o.realized + g, chunks := o.chunks ++ [⟨g, ch⟩], ugAdj := o.ugAdj + g, trace := o.trace ++ [s!"§1.1092(b)-3T(b)(6): deemed sold {showDate (est - 1)} for {v}; {g} recognized ({ch.toString})"] }
          else
            outs := addTo outs p.id fun o => { o with ugAdj := o.ugAdj + g }
        else
          -- §1.1092(b)-6(a): taken into account when the Code would otherwise take it into
          -- account, with that character; for a 1256 contract no later than year end.
          let disposedNow := match p.closeDate with | some d => c.ys ≤ d && d ≤ c.ye | none => false
          let now := if is1256 p then (c.ys ≤ est && est ≤ c.ye) else disposedNow
          if now then
            outs := addTo outs p.id fun o => { o with realized := o.realized + g, chunks := o.chunks ++ [⟨g, ch⟩], trace := o.trace ++ [s!"§1.1092(b)-6(a): pre-straddle {ch.toString} gain {g} (value {v} on {showDate (est - 1)}) taken into account"] }
  -- event days in this year
  let closeDays := S.filterMap fun p => p.closeDate.filter (fun d => c.ys ≤ d && d ≤ c.ye)
  let yeDeemed := S.any (fun p => is1256 p && c.heldAtYE p)
  let days := (closeDays ++ (if yeDeemed then [c.ye] else [])).eraseDups.mergeSort (· ≤ ·)
  for t in days do
    let heldBefore := S.filter fun p => p.openDate ≤ t && (match p.closeDate with | some d => d ≥ t | none => true)
    let D := heldBefore.filter fun p => p.closeDate == some t || (t == c.ye && is1256 p && c.heldAtYE p)
    let R := heldBefore.filter fun p => !(D.any (·.id == p.id))
    let value := fun (p : Position) =>
      if p.closeDate == some t then p.amountRealized.getD p.basis
      else match c.markOn p t with | some v => v | none => p.basis
    let g := fun (p : Position) =>
      if p.closeDate != some t && !(t == c.ye && is1256 p) && (c.markOn p t).isNone then 0
      else p.gainAt (value p) - getAssoc adj p.id - (if is1256 p then c.priorMtm p.id else 0)
    let sum := fun (l : List Position) => l.foldl (fun a p => a + g p) 0
    let nonD := D.filter (!is1256 ·)
    let sD := D.filter is1256
    let nonR := R.filter (!is1256 ·)
    let sR := R.filter is1256
    let hasNon := heldBefore.any (!is1256 ·)
    let has1256 := heldBefore.any is1256
    -- record realized amounts
    for p in D do
      outs := addTo outs p.id fun o => { o with realized := o.realized + g p, date := t }
    let lead := fun (l : List Position) (fallback : List Position) => (l ++ fallback).head?.map (·.id)
    let give := fun (outs : List PosOut) (id? : Option String) (cs : List Chunk) (tr : String) =>
      match id? with
      | some id => addTo outs id fun o => { o with chunks := o.chunks ++ cs, date := t, trace := o.trace ++ [tr] }
      | none => outs
    let applyB4 := fun (outs : List PosOut) (rD : Int) (v : Int) (para : String) =>
      let cs : List Chunk := if opp rD v then
          let st := sgn rD * min rD.natAbs v.natAbs
          [⟨st, .shortTerm⟩, ⟨rD - st, .sixtyForty⟩].filter (·.amount != 0)
        else [⟨rD, .sixtyForty⟩].filter (·.amount != 0)
      give outs (lead sD []) cs s!"§1.1092(b)-3T(b)(4){para} on {showDate t}: realized 1256 net {rD} against non-1256 realized and unrealized net {v}: {cs.map (fun ch => (ch.amount, ch.character.toString))}"
    let nonGainsST := fun (outs : List PosOut) (para : String) =>
      nonD.foldl (fun o p => give o (some p.id) ([⟨g p, .shortTerm⟩].filter (·.amount != 0))
        s!"§1.1092(b)-3T(b)(4){para}: non-1256 position disposed of; {g p} short-term") outs
    if !has1256 then
      -- (b)(7): all 1256 contracts already disposed of
      let term := S.filter is1256 |>.filterMap (·.closeDate) |>.foldl max est
      for p in nonD do
        let total := g p
        let straddlePart := match c.markOn p term with
          | some v => p.gainAt v - getAssoc adj p.id
          | none => total
        let post := total - straddlePart
        let postCh : Character := if isLT p.openDate term t then .longTerm else .shortTerm
        outs := give outs (some p.id) ([⟨straddlePart, .shortTerm⟩, ⟨post, postCh⟩].filter (·.amount != 0))
          s!"§1.1092(b)-3T(b)(7): {straddlePart} attributable to the straddle period (to {showDate term}) is short-term; {post} after it is {postCh.toString} (§1.1092(b)-2T(a)(1), §1.1092(b)-6(b))"
    else if !hasNon then
      for p in sD do
        outs := give outs (some p.id) ([⟨g p, char1256 c.tp p⟩].filter (·.amount != 0)) "§1256(a)(3): no non-1256 position remains in the identified mixed straddle"
    else if nonR.isEmpty && sR.isEmpty then
      let n := sum nonD
      let r := sum sD
      let cs := attrib n r
      let tgt := if cs.any (·.character == .sixtyForty) && !(cs.any (·.character == .shortTerm)) then lead sD nonD else lead nonD sD
      if cs.length == 2 then
        outs := give outs (lead nonD []) (cs.filter (·.character == .shortTerm)) s!"§1.1092(b)-3T(b)(2) on {showDate t}: all positions disposed of; non-1256 net {n} short-term"
        outs := give outs (lead sD []) (cs.filter (·.character == .sixtyForty)) s!"§1.1092(b)-3T(b)(2): 1256 net {r} 60/40"
      else
        outs := give outs tgt cs s!"§1.1092(b)-3T(b)(2) on {showDate t}: all positions disposed of; non-1256 net {n}, 1256 net {r}, straddle net {n + r} {cs.map (fun ch => ch.character.toString)}"
    else
      let nD := sum nonD
      let rD := sum sD
      let caseB3 := nonR.isEmpty || (!sR.isEmpty && !nonR.isEmpty && !nonD.isEmpty &&
                      (if opp nD rD then nD.natAbs > rD.natAbs else rD == 0))
      let caseB4 := sR.isEmpty || (!sR.isEmpty && !nonR.isEmpty && !sD.isEmpty &&
                      (if opp nD rD then rD.natAbs ≥ nD.natAbs else nD == 0))
      let para := if nonR.isEmpty || sR.isEmpty then "" else " via (b)(5)"
      if caseB3 then
        let u := sum sR
        let x1 := if opp rD u then sgn u * min u.natAbs rD.natAbs else 0
        let r' := rD + x1
        let u' := u - x1
        let m := nD + r'
        let x2 := if opp m u' then sgn u' * min u'.natAbs m.natAbs else 0
        let cs := attrib nD (r' + x2)
        let x := x1 + x2
        let alloc := allocate (sR.map fun p => (p.id, g p)) x
        for (id, a) in alloc do
          adj := updAssoc adj id (· + a)
          outs := addTo outs id fun o => { o with trace := o.trace ++ [s!"§1.1092(b)-3T(b)(3): {a} of unrealized gain or loss on {showDate t} used in the offset; later gain or loss adjusted"] }
        let tgt := if cs.any (·.character == .sixtyForty) && !(cs.any (·.character == .shortTerm)) then lead sD nonD else lead nonD sD
        outs := give outs tgt cs s!"§1.1092(b)-3T(b)(3){para} on {showDate t}: non-1256 realized net {nD}; 1256 realized {rD}, unrealized {u}; offset used {x}; recognized {cs.map (fun ch => (ch.amount, ch.character.toString))}"
      else if caseB4 then
        let v := sum (heldBefore.filter (!is1256 ·))
        outs := applyB4 outs rD v para
        outs := nonGainsST outs para
      else
        -- (b)(5), both nets gains or both losses: (b)(3) for the non-1256 net, (b)(4) for 1256
        let u := sum sR
        let m := rD + u
        let x := if opp nD m then sgn m * min nD.natAbs m.natAbs else 0
        let alloc := allocate (sR.map fun p => (p.id, g p)) x
        for (id, a) in alloc do
          adj := updAssoc adj id (· + a)
        outs := give outs (lead nonD []) ([⟨nD + x, .shortTerm⟩].filter (·.amount != 0))
          s!"§1.1092(b)-3T(b)(5)/(b)(3) on {showDate t}: both nets of one sign; non-1256 net {nD} against 1256 net {m}: {nD + x} short-term"
        let v := sum (heldBefore.filter (!is1256 ·))
        outs := applyB4 outs rD v " via (b)(5)"
  -- carry adjustments on retained positions; 1256 contracts held at year end
  outs := outs.map fun o =>
    match S.find? (·.id == o.id) with
    | some p =>
      if is1256 p && c.heldAtYE p then
        let total := p.gainAt (p.fmvYearEnd.getD p.basis)
        { o with mtmOut := some total }
      else if c.heldAtYE p then { o with basisAdjOut := getAssoc adj p.id }
      else o
    | none => o
  return outs

/-! ## §1.1092(b)-4T mixed straddle accounts -/

/-- Net a (short-term, long-term) pair: if one is a gain and the other a loss, the net takes
the character of the larger (§1.1092(b)-4T(c)(6) Example 6). -/
def netPair (st lt : Int) : Int × Int :=
  if opp st lt then (if st.natAbs ≥ lt.natAbs then (st + lt, 0) else (0, st + lt)) else (st, lt)

/-- §1.1092(b)-4T(c)(4): at most 50 percent of total annual account net gain is long-term;
at most 40 percent of total annual account net loss is short-term. -/
def msaLimit (st lt : Int) : Int × Int :=
  if st + lt > 0 ∧ lt * 2 > st + lt then (st + lt - (st + lt) / 2, (st + lt) / 2)
  else if st + lt < 0 ∧ (-st) * 5 > (-(st + lt)) * 2 then
    (-((-(st + lt)) * 2 / 5), st + lt + ((-(st + lt)) * 2 / 5))
  else (st, lt)

/-- Run every mixed straddle account. Returns per-position outputs (realized only) and one
pseudo-output per account carrying the account's characterized result. -/
def runAccounts (c : Ctx) : List PosOut × List PosOut × List String := Id.run do
  let ps := c.sc.positions.filter (·.election == .account)
  let accounts := (ps.map (·.underlying)).eraseDups
  let mut perPos : List PosOut := []
  let mut perAcct : List (String × Int × Int × List String) := []
  for a in accounts do
    let aps := ps.filter (·.underlying == a)
    let days := (aps.flatMap fun p =>
        (p.marks.map (·.date)) ++ (p.closeDate.toList) ++ [c.ye]).filter (fun d => c.ys ≤ d && d ≤ c.ye)
      |>.eraseDups |>.mergeSort (· ≤ ·)
    let mut last : List (String × Int) := aps.map fun p => (p.id, c.priorMtm p.id)
    let mut st : Int := 0
    let mut lt : Int := 0
    let mut tr : List String := []
    let mut realized : List (String × Int) := []
    for t in days do
      let mut n : Int := 0
      let mut s : Int := 0
      for p in aps do
        if p.openDate ≤ t && (match p.closeDate with | some d => d ≥ t | none => true) then
          let v? : Option Int := if p.closeDate == some t then some (p.amountRealized.getD p.basis) else c.markOn p t
          match v? with
          | some v =>
            let tot := p.gainAt v
            let gn := tot - getAssoc last p.id
            last := updAssoc last p.id (fun _ => tot)
            realized := updAssoc realized p.id (· + gn)
            if (classify1256 c.tp p).isSome && !isHedge p then s := s + gn else n := n + gn
          | none => pure ()
      if n != 0 || s != 0 then
        let cs := attrib n s
        let sp := chunksSplit cs
        st := st + sp.shortTerm
        lt := lt + sp.longTerm
        tr := tr ++ [s!"§1.1092(b)-4T(c)(1) {showDate t}: non-1256 {n}, 1256 {s}, daily account net {n + s} → LT {sp.longTerm}, ST {sp.shortTerm}"]
    let (st1, lt1) := netPair st lt
    let charges := (c.sc.msaInfo.find? (·.account == a)).map (·.carryingCharges) |>.getD 0
    let (st2, lt2, tr2) :=
      if charges == 0 then (st1, lt1, [])
      else
        let denom := st1.natAbs + lt1.natAbs
        let ltShare : Int := if denom == 0 then 0 else charges * lt1.natAbs / denom
        let stShare := charges - ltShare
        (st1 - stShare, lt1 - ltShare,
         [s!"§1.1092(b)-4T(c)(3): {charges} interest and carrying charges capitalized, allocated pro rata: LT {-ltShare}, ST {-stShare}"])
    perAcct := perAcct ++ [(a, st2, lt2, tr ++ [s!"§1.1092(b)-4T(c)(2): annual account net LT {lt1}, ST {st1}"] ++ tr2)]
    for p in aps do
      let trA := s!"§1.1092(b)-4T: in mixed straddle account '{a}'; gain or loss reported through the account"
      let mo : Option Int := if c.heldAtYE p then some (getAssoc last p.id) else none
      perPos := perPos ++ [({ id := p.id, realized := getAssoc realized p.id, trace := [trA], mtmOut := mo } : PosOut)]
  let totST := perAcct.foldl (fun x (_, s, _, _) => x + s) 0
  let totLT := perAcct.foldl (fun x (_, _, l, _) => x + l) 0
  let (nst, nlt) := netPair totST totLT
  let (fst, flt) := msaLimit nst nlt
  let lim := if (fst, flt) != (nst, nlt)
    then [s!"§1.1092(b)-4T(c)(4): total annual account net LT {nlt}, ST {nst} limited to LT {flt}, ST {fst}"] else []
  -- distribute the final total over accounts: first account carries the limitation adjustment
  let outs := perAcct.mapIdx fun i (a, s, l, tr) =>
    let (s', l') := if i == 0 then (s + (fst - totST), l + (flt - totLT)) else (s, l)
    ({ id := s!"MSA:{a}", directSplit := { shortTerm := s', longTerm := l' }, trace := tr ++ (if i == 0 then lim else []) } : PosOut)
  return (perPos, outs, [])

end Ctx
end Derivatives
