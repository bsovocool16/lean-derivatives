import Derivatives.LossDeferral

/-!
# Module 3 — IRC §263(g): interest and carrying charges on straddle property

* (g)(1): no deduction for interest and carrying charges properly allocable to personal
  property that is part of a straddle; they are charged to the capital account (basis) of the
  property.
* (g)(2): "interest and carrying charges" is the excess of (A) interest on debt to purchase or
  carry the property plus other carrying amounts (insurance, storage, transportation) over
  (B) (i) interest (including OID) includible on the property, (ii) §1271(a)(3)(A), 1276 or
  1281(a) ordinary income, (iii) dividends includible less §243 or §245 deductions, and (iv)
  securities-loan payments (§512(a)(5)) includible. "Interest" includes amounts paid in
  connection with property used in a short sale.
  The schema carries (A) as `carrying_charges` and (B) as `income_offsets`.
* (g)(3): not applicable to hedging transactions (§1256(e)).
* §1256(a)(4): not applicable to a straddle consisting only of section 1256 contracts.
* A qualified covered call pair is excluded by §1092(c)(4)(A) itself (not a straddle "for
  purposes of this section and section 263(g)"). Identified straddles are not excluded: since 2004
  §1092(a)(2)(A)(i) turns off only §1092(a)(1).
* Mixed straddle accounts follow §1.1092(b)-4T(c)(3) instead (see `runAccounts`).
-/

namespace Derivatives
namespace Ctx

/-- Amount capitalized under §263(g) for position `p` this year, with the reason. -/
def capitalized263g (c : Ctx) (p : Position) : Int × List String :=
  let net := p.carryingCharges - p.incomeOffsets
  if p.carryingCharges == 0 then (0, [])
  else if isHedge p then (0, ["§263(g)(3): hedging transaction; carrying charges not capitalized"])
  else if p.election == .account then (0, ["§1.1092(b)-4T(c)(3): mixed straddle account charges handled at the account level"])
  else if !c.straddleRulesApply p then (0, ["§263(g)(1): position not part of a straddle; charges not capitalized"])
  else if net ≤ 0 then (0, [s!"§263(g)(2): income offsets {p.incomeOffsets} cover carrying charges {p.carryingCharges}; nothing capitalized"])
  else (net, [s!"§263(g)(1)–(2): {net} of interest and carrying charges ({p.carryingCharges} less {p.incomeOffsets}) capitalized into basis"])

end Ctx
end Derivatives
