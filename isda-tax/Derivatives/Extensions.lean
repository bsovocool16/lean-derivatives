import Derivatives.S263g

/-!
# Modules 4–6

* Module 4 — IRC §1259 constructive sales of appreciated financial positions.
* Module 5 — Treas. Reg. §1.871-15 dividend equivalents (IRC §871(m)).
* Module 6 — Treas. Reg. §1.446-3 notional principal contracts: timing of periodic,
  nonperiodic and termination payments.
-/

namespace Derivatives

structure PosResult where
  id : String
  realized : Int
  recognized : List Chunk
  direct : Split
  deferred : Int
  trace : List String
deriving Inhabited

def PosResult.split (r : PosResult) : Split := chunksSplit r.recognized + r.direct

structure ConstructiveSale where
  positionId : String
  date : Int
  gain : Int
  rule : String

structure DividendEquivalent where
  positionId : String
  amount : Int
  rule : String

structure ExtOut where
  extraResults : List PosResult := []
  constructiveSales : List ConstructiveSale := []
  dividendEquivalents : List DividendEquivalent := []
  hpReset : List (String × Option Int × String) := []
  basisAdj : List (String × Int × String) := []

/-- Round a rational number of cents to the nearest cent (halves up). -/
def roundRat (q : Rat) : Int := (q + 1/2).floor

namespace Ctx

/-! ## Module 4: §1259 -/

/-- §1259(b): an appreciated financial position is a position in stock, a debt instrument or a
partnership interest with built-in gain; (b)(2)(A)–(B) exclude straight debt and its hedges
(the schema cannot tell straight debt from convertible debt, so `debt` is treated as straight
debt and excluded), (b)(2)(C) excludes positions marked to market. The position kinds that can be
one here: long stock, a short sale, a forward or futures contract, an NPC. -/
def afpCandidate (c : Ctx) (p : Position) : Bool :=
  !c.isEff1256 p && p.election != .account &&
  (match p.kind, p.side with
   | .stock, .long | .shortStock, _ => true
   | .forward, _ | .npc, _ | .rfc, _ => true
   | _, _ => false)

/-- §1259(c)(1)(A)–(D): does entering into `h` constructively sell `a`? -/
def constructiveSaleBy (a h : Position) : Option String :=
  if a.id == h.id || a.underlying != h.underlying then none
  else
    let aLongProp := (a.kind == .stock || a.kind == .debt) && a.side == .long
    if aLongProp && h.kind == .shortStock then some "§1259(c)(1)(A): short sale of the same or substantially identical property"
    else if aLongProp && h.kind == .npc && h.side == .short then some "§1259(c)(1)(B): offsetting notional principal contract (§1259(d)(2))"
    else if aLongProp && (h.kind == .forward || h.kind == .rfc) && h.side == .short then some "§1259(c)(1)(C): futures or forward contract to deliver the same or substantially identical property"
    else if (a.kind == .shortStock || ((a.kind == .forward || a.kind == .rfc || a.kind == .npc) && a.side == .short)) &&
            (h.kind == .stock || h.kind == .debt) && h.side == .long
    then some "§1259(c)(1)(D): acquisition of the same or substantially identical property while holding a short sale, offsetting NPC or forward"
    else none

/-- Fair market value of `a` on day `t`: a mark, or (for a short sale entering into the
constructive sale) the hedge's price per unit scaled to `a`'s quantity. -/
def fmvOn (c : Ctx) (a h : Position) (t : Int) : Option Int :=
  match c.markOn a t with
  | some v => some v
  | none =>
    if h.openDate == t && h.kind == .shortStock && h.qty > 0 then some (h.basis * a.qty / h.qty)
    else if h.openDate == t && a.kind == .shortStock && (h.kind == .stock) && h.qty > 0 then some (h.basis * a.qty / h.qty)
    else none

/-- §1259(c)(3)(A): the transaction is disregarded if closed by the 30th day after year end, the
position is held throughout the 60 days from the closing, and its risk of loss is not reduced
during those 60 days (approximated: no other position offsetting it is held then). -/
def closedTransactionException (c : Ctx) (a h : Position) : Option String :=
  match h.closeDate with
  | some hc =>
    if hc ≤ c.ye + 30 &&
       (match a.closeDate with | some ac => ac ≥ hc + 59 | none => true) &&
       !(c.sc.positions.any fun q => q.id != h.id && q.id != a.id && q.underlying == a.underlying &&
            q.direction != a.direction && q.openDate < hc + 60 && (q.closeDate.getD (hc + 60)) ≥ hc && q.openDate ≤ hc + 59 &&
            (q.closeDate.getD (hc + 60)) > hc)
    then some s!"§1259(c)(3)(A): transaction closed {showDate hc} (on or before the 30th day after year end) and the position held unhedged for 60 days after; disregarded"
    else none
  | none => none

def module1259 (c : Ctx) : ExtOut := Id.run do
  let mut out : ExtOut := {}
  for a in c.sc.positions.filter c.afpCandidate do
    for h in c.sc.positions do
      match constructiveSaleBy a h with
      | none => pure ()
      | some rule =>
        let t := h.openDate
        if c.ys ≤ t && t ≤ c.ye && a.openDate < t && heldOn a t then
          match c.closedTransactionException a h with
          | some tr =>
            out := { out with extraResults := out.extraResults ++ [{ id := s!"1259:{a.id}", realized := 0, recognized := [], direct := {}, deferred := 0, trace := [rule, tr] }] }
          | none =>
            match c.fmvOn a h t with
            | none =>
              out := { out with extraResults := out.extraResults ++ [{ id := s!"1259:{a.id}", realized := 0, recognized := [], direct := {}, deferred := 0, trace := [rule, s!"fair market value of {a.id} on {showDate t} not given (marks); constructive sale not computed"] }] }
            | some v =>
              let frac := min a.qty.natAbs h.qty.natAbs
              let g0 := a.gainAt v
              let g := if a.qty == 0 then 0 else g0 * frac / a.qty.natAbs
              if g > 0 then
                let ch : Character := if c.wouldBeLT a t true then .longTerm else .shortTerm
                let ruleA := "§1259(a)(1): gain recognized as if sold at fair market value on the date of the constructive sale"
                let mut chunks : List Chunk := [⟨g, ch⟩]
                let mut tr := [rule, ruleA, s!"{a.id}: value {v} on {showDate t}; gain {g} ({ch.toString})"]
                if c.closedInYear a then
                  -- the later actual sale this year already recognizes the whole gain under its own
                  -- character: take the constructive-sale gain out of it, and (a)(2)(B) restart
                  -- the holding period at the constructive sale for the rest.
                  let total := a.gainAt (a.amountRealized.getD a.basis)
                  let d := a.closeDate.getD c.ye
                  let (s, _) := c.hpStart a d
                  let dispCh : Character := if isLT a.openDate s d then .longTerm else .shortTerm
                  let restCh : Character := if isLT a.openDate t d then .longTerm else .shortTerm
                  chunks := chunks ++ [⟨-total, dispCh⟩, ⟨total - g, restCh⟩]
                  tr := tr ++ [s!"§1259(a)(2): later disposition on {showDate d}; {total - g} of its gain is measured from the constructive sale, holding period from {showDate t}"]
                else
                  out := { out with basisAdj := out.basisAdj ++ [(a.id, g, "§1259(a)(2)(A)")], hpReset := out.hpReset ++ [(a.id, some t, "§1259(a)(2)(B)")] }
                out := { out with
                  constructiveSales := out.constructiveSales ++ [{ positionId := a.id, date := t, gain := g, rule }],
                  extraResults := out.extraResults ++ [{ id := s!"1259:{a.id}", realized := g, recognized := chunks.filter (·.amount != 0), direct := {}, deferred := 0, trace := tr }] }
  return out

/-! ## Module 5: §1.871-15 -/

/-- A potential section 871(m) transaction (§1.871-15(a)(12)): an NPC ((a)(7)) or an
equity-linked instrument ((a)(4): futures, forwards, options, debt) that references an
underlying security. Stock itself is not one. -/
def potential871m (p : Position) : Bool :=
  match p.kind with
  | .npc | .forward | .rfc | .equityOption | .dealerEquityOption | .debt => true
  | _ => false

/-- §1.871-15(d)(2), (e): a simple contract with delta of 0.8 or greater at the calculation time
is a specified NPC / specified ELI. `delta` is the taxpayer's own (signed) delta. -/
def deltaTest (d : Rat) : Bool := d ≥ 4/5

/-- §1.871-15(r)(2): (d)(2) and (e) apply to payments on or after January 1, 2017 for delta-one
transactions issued on or after that date, and on or after January 1, 2018 for other
transactions issued on or after January 1, 2018. -/
def phaseIn (issued paid : Int) (d : Rat) : Bool :=
  if d == 1 then issued ≥ daysFromCivil 2017 1 1 && paid ≥ daysFromCivil 2017 1 1
  else issued ≥ daysFromCivil 2018 1 1 && paid ≥ daysFromCivil 2018 1 1

/-- One evaluated (possibly combined) transaction: ids, shares, delta. -/
structure Txn where
  ids : List String
  underlying : String
  openDate : Int
  closeDate : Option Int
  shares : Int
  delta : Rat
  complex : Bool

/-- §1.871-15(n)(1), (6): transactions declared as entered into in connection with each other are
combined; where more than two could be combined, combine so as to give the most transactions with
delta 0.8 or more — a purchased call with a sold put, share for share, the rest standing alone. -/
def combine (ps : List Position) : List Txn := Id.run do
  let mk := fun (p : Position) (q : Int) => ({ ids := [p.id], underlying := p.underlying, openDate := p.openDate, closeDate := p.closeDate, shares := q, delta := p.delta.getD 0, complex := p.complexContract } : Txn)
  let ups := ps.filter fun p => p.side == .long && p.optType == some .call
  let downs := ps.filter fun p => p.side == .short && p.optType == some .put
  let others := ps.filter fun p => !(ups.any (·.id == p.id)) && !(downs.any (·.id == p.id))
  let mut rem : List (String × Int) := (ups ++ downs).map fun p => (p.id, p.qty)
  let mut out : List Txn := others.map fun p => mk p p.qty
  for u in ups do
    for d in downs do
      let ru := getAssoc rem u.id
      let rd := getAssoc rem d.id
      let k := min ru rd
      let dc := u.delta.getD 0 + d.delta.getD 0
      if k > 0 && u.underlying == d.underlying && deltaTest dc then
        rem := updAssoc (updAssoc rem u.id (· - k)) d.id (· - k)
        out := out ++ [{ ids := [u.id, d.id], underlying := u.underlying, openDate := max u.openDate d.openDate, closeDate := u.closeDate, shares := k, delta := dc, complex := u.complexContract || d.complexContract }]
  for p in ups ++ downs do
    let r := getAssoc rem p.id
    if r > 0 then out := out ++ [mk p r]
  return out

def module871 (c : Ctx) : ExtOut := Id.run do
  if c.tp.usPerson then return {}
  let cands := c.sc.positions.filter potential871m
  let grouped := c.sc.combinations.map fun g => cands.filter (fun p => g.contains p.id)
  let inGroup := fun (p : Position) => c.sc.combinations.any (·.contains p.id)
  let txns := (grouped.flatMap combine) ++ ((cands.filter (!inGroup ·)).map fun p =>
    ({ ids := [p.id], underlying := p.underlying, openDate := p.openDate, closeDate := p.closeDate, shares := p.qty, delta := p.delta.getD 0, complex := p.complexContract } : Txn))
  let mut out : ExtOut := {}
  for t in txns do
    let lead := t.ids.headD ""
    let label := String.intercalate "+" t.ids
    for dv in c.sc.dividends.filter (·.underlying == t.underlying) do
      let det := dv.exDate - 1
      if c.ys ≤ dv.exDate && dv.exDate ≤ c.ye && t.openDate ≤ det && (match t.closeDate with | some e => det ≤ e | none => true) then
        if t.complex then
          out := { out with extraResults := out.extraResults ++ [{ id := s!"871m:{label}", realized := 0, recognized := [], direct := {}, deferred := 0, trace := ["§1.871-15(d)(2)(ii), (e)(2), (h): complex contract; the substantial equivalence test needs testing-price data the schema does not carry; not evaluated"] }] }
        else if !(deltaTest t.delta) then
          pure ()
        else if !(phaseIn t.openDate dv.exDate t.delta) then
          out := { out with extraResults := out.extraResults ++ [{ id := s!"871m:{label}", realized := 0, recognized := [], direct := {}, deferred := 0, trace := [s!"§1.871-15(r)(2): delta {t.delta} transaction issued {showDate t.openDate}: (d)(2)/(e) not yet applicable"] }] }
        else
          let amt := roundRat ((dv.perShare : Rat) * t.shares * t.delta)
          let rule := s!"§1.871-15(e)(1)/(d)(2)(i): simple contract with delta {t.delta} ≥ 0.8" ++
            (if t.ids.length > 1 then " (combined under §1.871-15(n))" else "") ++
            s!"; §1.871-15(j)(1)(ii): {dv.perShare} per share × {t.shares} shares × delta = {amt}, determined {showDate det} ((j)(2))"
          out := { out with dividendEquivalents := out.dividendEquivalents ++ [{ positionId := if t.ids.length > 1 then label else lead, amount := amt, rule }] }
  return out

/-! ## Module 6: §1.446-3 -/

/-- 30/360 day count between two days. -/
def days360 (a b : Int) : Int :=
  let (y1, m1, d1) := civilFromDays a
  let (y2, m2, d2) := civilFromDays b
  let d1' : Int := min d1 30
  let d2' : Int := if d2 == 31 && d1' == 30 then 30 else d2
  360 * (y2 - y1) + 30 * ((m2 : Int) - m1) + (d2' - d1')

def dayCount (conv : String) (a b : Int) : Int := if conv == "30/360" then days360 a b else b - a

/-- §1.446-3(e)(2)(i), (f)(2)(i): the ratable daily portion of `amt` for period [ps, pe) that
falls in [lo, hi). -/
def ratable (conv : String) (ps pe lo hi : Int) (amt : Rat) : Rat :=
  let a := max ps lo
  let b := min pe hi
  let tot := dayCount conv ps pe
  if b ≤ a || tot ≤ 0 then 0 else amt * (dayCount conv a b : Rat) / (tot : Rat)

/-- Slices of a nonperiodic payment under its §1.446-3(f) method. -/
def npSlices (n : NpcTerms) (pay : Payment) : List (Int × Int × Rat) × List String := Id.run do
  let alt := pay.method == .levelPayment || pay.method == .deferred
  let blocked := alt && (n.hedged || n.dealer)
  let method := if blocked then NpMethod.allocation else pay.method
  let blockTr := if blocked then [s!"§1.446-3(" ++ (if n.hedged then "g)(2)" else "f)(2)(iii), (v)") ++ ": alternative methods not available; general rule schedule used"] else []
  let r : Rat := pay.rate.getD 0
  let P : Rat := pay.amount
  match method with
  | .allocation =>
    return (pay.allocation.map fun a => (a.periodStart, a.periodEnd, (a.amount : Rat)), blockTr ++ ["§1.446-3(f)(2)(ii)/(iv): allocated by the schedule given (forward or option prices)"])
  | .installments =>
    let mut b := P
    let mut out := []
    for a in pay.periods do
      let tv := b * r
      let pr := (a.amount : Rat) - tv
      b := b - pr
      out := out ++ [(a.periodStart, a.periodEnd, pr)]
    return (out, [s!"§1.446-3(f)(2)(ii), (f)(4) Ex. 7: treated as a loan repaid in the expected installments at {r}; principal components recognized"])
  | .levelPayment =>
    let k := pay.periods.length
    let lvl := if r == 0 then P / k else P * r / (1 - 1 / (1 + r) ^ k)
    let mut b := P
    let mut out := []
    for a in pay.periods do
      let tv := b * r
      let pr := lvl - tv
      b := b - pr
      out := out ++ [(a.periodStart, a.periodEnd, pr)]
    return (out, [s!"§1.446-3(f)(2)(iii)(A)/(v)(A): level payment method at {r}; principal components recognized"])
  | .deferred =>
    let k := (pay.periods.findIdx? (fun a => a.periodEnd ≥ pay.date)).map (· + 1) |>.getD pay.periods.length
    let pv := P / (1 + r) ^ k
    let n := pay.periods.length
    let lvl := if r == 0 then pv / n else pv * r / (1 - 1 / (1 + r) ^ n)
    let mut b := pv
    let mut loan := pv
    let mut out := []
    let mut i := 0
    for a in pay.periods do
      i := i + 1
      let tv := b * r
      let pr := lvl - tv
      b := b - pr
      let ltv := if i ≤ k then loan * r else 0
      loan := loan + ltv
      out := out ++ [(a.periodStart, a.periodEnd, pr + ltv)]
    return (out, [s!"§1.446-3(f)(2)(iii)(B)/(v)(B): deemed upfront payment {roundRat pv} (present value at {r}) amortized by level payments plus the deemed loan's time value"])

def module446 (c : Ctx) : ExtOut := Id.run do
  let lo := c.ys
  let hi := c.ye + 1
  let mut out : ExtOut := {}
  for p in c.sc.positions.filter (·.kind == .npc) do
    match p.npc with
    | none => pure ()
    | some n =>
      let term := n.payments.find? fun q => q.kind == .termination && c.ys ≤ q.date && q.date ≤ c.ye
      let hiP := match term with | some t => t.date | none => hi
      let mut ord : Rat := 0
      let mut tr : List String := ["§1.446-3(d): net income or deduction from the notional principal contract is the year's recognized periodic and nonperiodic payments"]
      for pay in n.payments do
        match pay.kind with
        | .periodic =>
          let ps := pay.periodStart.getD pay.date
          let pe := pay.periodEnd.getD pay.date
          let x := ratable pay.dayCount ps pe lo hiP pay.amount
          let adj := match pay.priorEstimate with
            | some est => ratable pay.dayCount ps pe (ps - 100000) lo ((pay.amount - est : Int) : Rat)
            | none => 0
          ord := ord + x + adj
          tr := tr ++ [s!"§1.446-3(e)(2)(i): periodic payment {pay.amount} for {showDate ps}–{showDate pe}: ratable daily portion {roundRat x} ({pay.dayCount})"] ++
            (if adj != 0 then [s!"§1.446-3(e)(2)(ii): adjustment for the estimate used last year: {roundRat adj}"] else [])
        | .nonperiodic =>
          let (sl, t0) := npSlices n pay
          let x := sl.foldl (fun a (s, e, amt) => a + ratable "actual" s e lo hiP amt) 0
          ord := ord + x
          tr := tr ++ t0 ++ [s!"§1.446-3(f)(2)(i): nonperiodic payment {pay.amount}: ratable daily portion this year {roundRat x}"]
          if term.isSome then
            let rest := sl.foldl (fun a (s, e, amt) => a + ratable "actual" s e hiP (hi + 100000) amt) 0
            if rest != 0 then
              ord := ord + rest
              tr := tr ++ [s!"§1.446-3(h)(2): unrecognized portion {roundRat rest} of the nonperiodic payment recognized on termination"]
        | .loan =>
          tr := tr ++ [s!"§1.446-3(h)(4)(i): payment {pay.amount} for assigning one leg while the other remains unperformed is a loan, not a termination payment"]
        | .termination => pure ()
      let mut chunks : List Chunk := [⟨roundRat ord, .ordinary⟩]
      match term with
      | some t =>
        let ch : Character := if isLT p.openDate p.openDate t.date then .longTerm else .shortTerm
        chunks := chunks ++ [⟨t.amount, ch⟩]
        tr := tr ++ [s!"§1.446-3(h)(2): termination payment {t.amount} recognized in the year the contract is extinguished or assigned ({showDate t.date})",
                     s!"character: §1234A treats gain or loss on termination of a right with respect to a capital asset as from a sale ({ch.toString}); §1.446-3 itself governs only timing"]
      | none => pure ()
      out := { out with extraResults := out.extraResults ++ [{ id := s!"NPC:{p.id}", realized := chunksTotal chunks, recognized := chunks.filter (·.amount != 0), direct := {}, deferred := 0, trace := tr }] }
  return out

/-- Modules 4–6 together. -/
def extensions (c : Ctx) : ExtOut :=
  let a := c.module1259
  let b := c.module871
  let d := c.module446
  { extraResults := a.extraResults ++ b.extraResults ++ d.extraResults, constructiveSales := a.constructiveSales, dividendEquivalents := b.dividendEquivalents, hpReset := a.hpReset, basisAdj := a.basisAdj }

end Ctx
end Derivatives
