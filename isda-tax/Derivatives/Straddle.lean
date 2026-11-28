import Derivatives.S1256

/-!
# Module 2a — straddles: offsetting positions, qualified covered calls, holding periods

* §1092(c)(1)–(2): a straddle is offsetting positions in personal property; positions offset
  when holding one substantially diminishes the risk of loss from holding the other.
* §1092(c)(4) and §§1.1092(c)-1 to -4: qualified covered calls are not straddles.
* §1.1092(b)-5T(n): successor positions.
* §1.1092(b)-2T: holding period suspension and the long-term loss rule.
-/

namespace Derivatives
namespace Ctx

/-- Is `p` held on day `t` (closed interval [open, close])? -/
def heldOn (p : Position) (t : Int) : Bool :=
  p.openDate ≤ t && (match p.closeDate with | some d => t ≤ d | none => true)

/-- Held through the close of the taxable year. -/
def heldAtYE (c : Ctx) (p : Position) : Bool :=
  p.openDate ≤ c.ye && (match p.closeDate with | some d => d > c.ye | none => true)

def closedInYear (c : Ctx) (p : Position) : Bool :=
  match p.closeDate with | some d => c.ys ≤ d && d ≤ c.ye | none => false

def overlap (p q : Position) : Bool :=
  p.openDate ≤ (q.closeDate.getD (p.openDate + 1000000)) &&
  q.openDate ≤ (p.closeDate.getD (q.openDate + 1000000))

/-- Value of `p` on day `t` from the marks extension, or `fmv_year_end` on the last day. -/
def markOn (c : Ctx) (p : Position) (t : Int) : Option Int :=
  match p.marks.find? (·.date == t) with
  | some m => some m.fmv
  | none => if t == c.ye then p.fmvYearEnd else none

/-! ## §1222 holding periods -/

/-- Long-term holding period in months: "more than 1 year" (§1222(3)), but "more than 6 months"
for property acquired after June 22, 1984 and before January 1, 1988 (Deficit Reduction Act of
1984 §1001; the §1.1092(b)-1T to -4T examples, written in 1985–86, use 6 months). -/
def ltMonths (acquired : Int) : Int :=
  if daysFromCivil 1984 6 23 ≤ acquired && acquired ≤ daysFromCivil 1987 12 31 then 6 else 12

/-- Held "for more than" the long-term period: holding period starting `start` (excluded)
through disposition date `d` (included). `acq` fixes which period applies. -/
def isLT (acq start d : Int) : Bool := d > addMonths start (ltMonths acq)

/-! ## §1092(c)(4) qualified covered calls -/

/-- §1.1092(c)-4(e) adjustment factor (in hundredths) for an option term of more than 12 and
not more than 33 months; `none` if the term is outside the table. -/
def adjFactor (openD expiry : Int) : Option Int :=
  let brackets : List (Int × Int × Int) :=
    [(12, 15, 108), (15, 18, 110), (18, 21, 112), (21, 24, 114), (24, 27, 116), (27, 30, 118), (30, 33, 120)]
  (brackets.find? fun (lo, hi, _) => expiry > addMonths openD lo && expiry ≤ addMonths openD hi).map (·.2.2)

/-- Which price the dollar thresholds of §1092(c)(4)(D)(iii) ("$25 or less") and (iv) ("$150 or
less") test when §1.1092(c)-1(b)(2) substitutes the adjusted applicable stock price for an option
with a term over 12 months. The regulation says only that the bench mark "is determined using the
adjusted applicable stock price"; it does not say whether the thresholds move too. `adjusted`
(the default) reads the substitution as total; `unadjusted` keeps the statutory thresholds on the
statutory price. The 85 percent and $10 amounts themselves are computed on the adjusted price,
as §1.1092(c)-1(b)(2)(ii) Example 2 does. See `Theorems.lean` for a case where the choice matters. -/
inductive ThresholdPrice where
  | adjusted | unadjusted
deriving Repr, BEq, DecidableEq, Inhabited

/-- 85 percent of `x`, to the nearest cent (§1.1092(c)-1 Ex. 2 rounds 12.614 to 12.61,
§1.1092(c)-2 Ex. 2 rounds 12.5375 to 12.54). -/
def pct85 (x : Int) : Int := (x * 85 + 50) / 100

/-- §1092(c)(4)(D) lowest qualified bench mark, as a pure function.
* `asp`: applicable stock price ((c)(4)(G)); `factor`: §1.1092(c)-4(e) adjustment factor in
  hundredths for a term over 12 months (`none` otherwise); `strike`: the option's strike;
  `over90`: granted more than 90 days before expiry; `strikes`: available strike prices.
* (D)(i): highest available strike below the (adjusted) price.
* (D)(ii): if granted more than 90 days before expiry and the strike is more than $50, the second
  highest available strike below the price.
* (D)(iii): if the price is $25 or less and the bench mark would be below 85 percent of it, it is
  treated as equal to 85 percent.
* (D)(iv): if the price is $150 or less and the bench mark would be below the price less $10, it
  is treated as equal to the price less $10. -/
def lqbCore (tp : ThresholdPrice) (asp strike : Int) (factor : Option Int) (over90 : Bool)
    (strikes : List Int) : Int :=
  let price := match factor with | some f => asp * f / 100 | none => asp
  let tprice := if tp == .adjusted then price else asp
  let below := strikes.filter (· < price)
  let highest := below.foldl max 0
  let second := (below.filter (· < highest)).foldl max 0
  let base := if over90 && strike > 5000 then second else highest
  let l3 := if tprice ≤ 2500 && base < pct85 price then pct85 price else base
  let l4 := if tprice ≤ 15000 && l3 < price - 1000 then price - 1000 else l3
  l4

/-- Lowest qualified bench mark for a written call, with a trace. `none` when the applicable stock
price or expiry is missing or the term is outside §1.1092(c)-4(e)'s table. -/
def lowestQualifiedBenchmark (call : Position) (tp : ThresholdPrice := .adjusted) : Option (Int × List String) := do
  let asp ← call.applicableStockPrice
  let exp ← call.expiry
  let k := call.strike.getD 0
  let termOver12 := exp > addMonths call.openDate 12
  let factor ← if termOver12 then (adjFactor call.openDate exp).map some else some none
  let over90 := exp > call.openDate + 90
  let lqb := lqbCore tp asp k factor over90 call.availableStrikes
  let t0 := match factor with
    | some f => [s!"§1.1092(c)-1(b)(2): term over 12 months; adjusted applicable stock price {asp}×{f}/100 = {asp * f / 100} (§1.1092(c)-4(e))"]
    | none => []
  let t1 := if over90 && k > 5000
    then "§1092(c)(4)(D)(ii): granted more than 90 days before expiry and strike over $50: second highest available strike below the price"
    else "§1092(c)(4)(D)(i): highest available strike below the applicable stock price"
  pure (lqb, t0 ++ [t1, s!"§1092(c)(4)(D)(iii)–(iv) applied (thresholds on {if tp == .adjusted then "adjusted" else "unadjusted"} price): lowest qualified bench mark {lqb}"])

/-- §1092(c)(4)(B): is a written call a qualified covered call option? Returns the reasons. -/
def qccTest (c : Ctx) (call : Position) : Bool × List String :=
  if !(call.kind == .equityOption && call.side == .short && call.optType == some .call) then (false, [])
  else
    let exp := call.expiry.getD call.openDate
    let checks : List (Bool × String) := [
      (call.listed, "§1092(c)(4)(B)(i): traded on a national securities exchange (or qualifying OTC option, §1.1092(c)-3)"),
      (exp > call.openDate + 30, "§1092(c)(4)(B)(ii): granted more than 30 days before expiry"),
      (exp ≤ addMonths call.openDate 33, "§1.1092(c)-1(b): term not more than 12 months (33 with adjusted price)"),
      (!c.tp.isOptionsDealer, "§1092(c)(4)(B)(iv): not granted by an options dealer in its dealing activity"),
      (isCapital c.tp call, "§1092(c)(4)(B)(v): gain or loss would be capital")]
    let tp := if c.sc.qccThresholdUnadjusted then ThresholdPrice.unadjusted else ThresholdPrice.adjusted
    let deep := match lowestQualifiedBenchmark call tp, call.strike with
      | some (lqb, tr), some k => (decide (k < lqb), tr ++ [s!"§1092(c)(4)(C): strike {k} vs lowest qualified bench mark {lqb}"])
      | _, _ => (true, ["§1092(c)(4)(C)–(D): applicable stock price, strike or term missing; cannot show the call is not deep in the money"])
    let ok := checks.all (·.1) && !deep.1
    let failed := (checks.filter (!·.1)).map (fun (_, s) => "fails " ++ s)
    (ok, failed ++ deep.2 ++ (if deep.1 then ["§1092(c)(4)(B)(iii): deep in the money"] else []))

def isQCC (c : Ctx) (q : Position) : Bool := (c.qccTest q).1

/-- §1092(c)(4)(E) year-end rule: for purposes of §1092(a) the exception is lost if the option is
closed (or the stock disposed of at a loss) during the year, gain on the other leg is includible
in a later year, and the stock or option was not held for 30 days or more after the closing.
(The §246(c)(3)–(4) holding-period rules it imports are not modeled.) -/
def qccYearEndRuleBreaks (c : Ctx) (stock call : Position) : Bool :=
  let leg (closed other : Position) (atLossOnly : Bool) : Bool :=
    match closed.closeDate with
    | some d =>
      c.ys ≤ d && d ≤ c.ye &&
      (!atLossOnly || closed.gainAt (closed.amountRealized.getD closed.basis) < 0) &&
      c.heldAtYE other &&
      (match other.closeDate with | some od => od < d + 30 | none => false)
    | none => false
  leg call stock false || leg stock call true

/-- The pair (stock, written call) falls under the §1092(c)(4)(A) exception: the call is a
QCC, the stock is offset only by QCCs (not part of a larger straddle), and the year-end rule
does not take the exception away. -/
def qccPair (c : Ctx) (a b : Position) : Bool :=
  let pair := if a.kind == .stock then some (a, b) else if b.kind == .stock then some (b, a) else none
  match pair with
  | some (stock, call) =>
    stock.side == .long && c.isQCC call &&
    (c.groupmates stock).all (fun r => r.direction == stock.direction || !overlap r stock || c.isQCC r) &&
    !c.qccYearEndRuleBreaks stock call
  | none => false

/-! ## Offsetting positions (§1092(c)(2)) -/

/-- `p` and `q` are offsetting (§1092(c)(2)(A)): declared in a common straddle group, opposite
exposure, held at some common time, not a qualified covered call pair (§1092(c)(4)(A)), and not
split across an identified straddle's boundary (§1092(c)(2)(B)). -/
def offsetting (c : Ctx) (p q : Position) : Bool :=
  let inId := fun (x : Position) => c.sc.identifiedStraddles.any (·.contains x.id)
  -- §1092(c)(2)(B): a position outside an identified straddle does not offset one inside it
  inId p == inId q &&
  p.id != q.id && (c.groupmates p).any (·.id == q.id) &&
  (c.sc.declaredGroupsOffset || p.direction != q.direction) && overlap p q && !c.qccPair p q

def offsetters (c : Ctx) (p : Position) : List Position :=
  c.sc.positions.filter (c.offsetting p ·)

/-- Straddle rules of §1092(a)–(b) reach `p` at all: it has an offsetting position, is not a
hedging transaction (§1092(e); §1.1092(b)-1T(d)(1)(i)), is not in a mixed straddle account
(handled by §1.1092(b)-4T), and is not part of a straddle consisting only of section 1256
contracts (§1256(a)(4): §§1092 and 263(g) do not apply; §1.1092(b)-1T(d)(1)(iii), -2T(c)(1)(ii)).
For a mixed straddle §1092(d)(5)(A) applies §1092 to the 1256 contracts too. -/
def straddleRulesApply (c : Ctx) (p : Position) : Bool :=
  let offs := c.offsetters p
  !offs.isEmpty && !isHedge p && p.election != .account &&
  !(c.isEff1256 p && offs.all c.isEff1256)

/-- §1092(a)(2)(B) identified straddle membership. -/
def inIdentifiedStraddle (c : Ctx) (p : Position) : Bool :=
  c.sc.identifiedStraddles.any (·.contains p.id)

/-- §1.1092(b)-5T(e): `p` is part of a mixed straddle (at least one but not all positions are
section 1256 contracts, all capital, no §1256(d) election). -/
def inMixedStraddle (c : Ctx) (p : Position) : Bool :=
  let offs := c.offsetters p
  let all := p :: offs
  !offs.isEmpty && all.any c.isEff1256 && !all.all c.isEff1256 &&
  all.all (isCapital c.tp) && !c.elected1256d p

/-- §1.1092(b)-5T(n) successor positions of a loss position `lp` disposed of on day `d`: a
position P that is or was offsetting to a second position that was offsetting to `lp`, entered
into within 30 days before or after the disposition. -/
def successors (c : Ctx) (lp : Position) (d : Int) : List Position :=
  let seconds := c.offsetters lp
  c.sc.positions.filter fun P =>
    P.id != lp.id && d - 30 ≤ P.openDate && P.openDate ≤ d + 30 &&
    seconds.any (fun Q => c.offsetting P Q)

/-! ## §1.1092(b)-2T holding periods -/

/-- Start of `p`'s holding period for a disposition (or test) on day `t`, under
§1.1092(b)-2T(a): it does not begin before the taxpayer no longer holds an offsetting position,
unless (a)(2) `p` was already held for the long-term period when the straddle was established.
Only offsetting positions entered into on or before `t` (strictly before, if `strict`) count.
Returns the start and a trace. -/
def hpStart (c : Ctx) (p : Position) (t : Int) (strict : Bool := false) : Int × List String :=
  if !c.straddleRulesApply p then (p.openDate, [])
  else
    let offs := (c.offsetters p).filter fun q => if strict then q.openDate < t else q.openDate ≤ t
    match offs.map (·.openDate) |>.min? with
    | none => (p.openDate, [])
    | some first =>
      -- §1.1092(b)-2T(c)(2): (a)(2) does not apply to an identified mixed straddle
      if p.election != .identified && isLT p.openDate p.openDate first then
        (p.openDate, ["§1.1092(b)-2T(a)(2): held for the long-term period before the straddle was established; holding period not suspended"])
      else
        let ends := offs.map fun q => match q.closeDate with | some e => min e t | none => t
        let s := ends.foldl max p.openDate
        (s, [s!"§1.1092(b)-2T(a)(1): holding period begins no earlier than {showDate s}, when no offsetting position is held"])

/-- Would a disposition of non-1256 position `q` on day `t` give long-term gain or loss? -/
def wouldBeLT (c : Ctx) (q : Position) (t : Int) (strict : Bool := false) : Bool :=
  let (s, _) := c.hpStart q t strict
  isLT q.openDate s t

end Ctx
end Derivatives
