/-!
# ISDA 2002 Master Agreement — core close-out logic

A model of the 2002 ISDA Master Agreement's default and termination machinery, for two parties.
It covers Section 2(a)(iii) conditions precedent, 2(c) payment netting, Section 5(a) Events of
Default and 5(b) Termination Events with their grace and waiting periods, the 5(c) hierarchy,
designation of an Early Termination Date under 6(a) and 6(b)(iv) (including Automatic Early
Termination), 6(c), the 6(e) payment cases, and 6(f) set-off.

**Source and copyright.** The agreement's text belongs to ISDA. Everything here is our own
paraphrase, with the section cited, and no clause text is quoted. The source PDFs (2002 Master
Agreement with Schedule; 2002 Master Agreement Protocol) are in `isda-source/`, which git
ignores. The findings are in `FINDINGS-ISDA.md`.

**Simplifications.** Days are natural numbers and every day is a Local Business Day and Local
Delivery Day. Amounts are integers in the Termination Currency (the Termination Currency
Equivalent step is the identity). Close-out Amounts are inputs: the model takes each
Determining Party's figure as given and does not model the commercial-reasonableness standard.
Credit Support Providers and Specified Entities are folded into "the party", which is also how
5(a) attributes their events.
-/

namespace Derivatives
namespace ISDA

/-! ## Parties and events -/

inductive Party | a | b
deriving DecidableEq, Repr, Inhabited

def Party.other : Party → Party
  | .a => .b
  | .b => .a

theorem Party.other_ne (p : Party) : p.other ≠ p := by cases p <;> decide

/-- The heads of Section 5(a). `bankruptcy k` is clause k of 5(a)(vii) (k = 1 … 9). -/
inductive EoD
  | failureToPay          -- 5(a)(i)
  | breach                -- 5(a)(ii)(1)
  | repudiation           -- 5(a)(ii)(2)
  | csdFailure            -- 5(a)(iii)(1)
  | csdLapse              -- 5(a)(iii)(2)
  | csdRepudiation        -- 5(a)(iii)(3)
  | misrepresentation     -- 5(a)(iv)
  | specifiedTransaction  -- 5(a)(v)
  | crossDefault          -- 5(a)(vi)
  | bankruptcy (clause : Nat)  -- 5(a)(vii)
  | mergerWithoutAssumption    -- 5(a)(viii)
deriving DecidableEq, Repr

/-- The heads of Section 5(b). For Illegality and Force Majeure, `csd = true` marks the
credit-support limb ((i)(2), (ii)(2)) and `false` the Office limb ((i)(1), (ii)(1)). -/
inductive TE
  | illegality (csd : Bool)
  | forceMajeure (csd : Bool)
  | taxEvent
  | taxEventUponMerger
  | creditEventUponMerger
  | additional
deriving DecidableEq, Repr

def TE.isIllegalityOrFM : TE → Bool
  | .illegality _ | .forceMajeure _ => true
  | _ => false

/-- One characterization of a circumstance: an Event of Default with respect to a party, or a
Termination Event with its Affected Parties. -/
inductive Head
  | eod (e : EoD) (defaulting : Party)
  | te (t : TE) (affected : List Party)
deriving DecidableEq, Repr

def Head.isEoD : Head → Bool
  | .eod _ _ => true
  | .te _ _ => false

def Head.isIllegality : Head → Bool
  | .te (.illegality _) _ => true
  | _ => false

def Head.isFM : Head → Bool
  | .te (.forceMajeure _) _ => true
  | _ => false

def Head.isIllegalityOrFM (h : Head) : Bool := h.isIllegality || h.isFM

/-- The Events of Default that 5(c)(i) displaces, when an Illegality or Force Majeure Event causes
the failure: 5(a)(i), 5(a)(ii)(1) and 5(a)(iii)(1). -/
def Head.displacedBy5ci : Head → Bool
  | .eod .failureToPay _ | .eod .breach _ | .eod .csdFailure _ => true
  | _ => false

/-! ## Section 5(c): hierarchy of events

The input is every head that one event or circumstance satisfies; the output is how 5(c) has
it treated. `perf` says whether the circumstance concerns a failure to pay, deliver or comply
with a material provision, which is the condition for 5(c)(i).

* (i): when the circumstance is an Illegality or Force Majeure Event and concerns performance,
  it is not also a 5(a)(i), 5(a)(ii)(1) or 5(a)(iii)(1) Event of Default, for as long as that
  is the case.
* (ii): **outside** the circumstances of (i), a circumstance that would be an Illegality or Force
  Majeure Event but is also an Event of Default or another Termination Event is treated only as
  the latter.
* (iii): a circumstance that is both Force Majeure and Illegality is an Illegality, subject to (ii).

(ii) begins "except in circumstances contemplated by clause (i)", and that admits two readings.
**Reading E (exclusive):** once (i) applies, (ii) does not apply at all. **Reading R (residual):**
(i) removes its three Events of Default, and (ii) then applies to whatever heads remain. -/

inductive Reading | exclusive | residual
deriving DecidableEq, Repr

def hierarchy (rd : Reading) (perf : Bool) (hs : List Head) : List Head :=
  let ilfm := hs.any (·.isIllegalityOrFM)
  let iApplies := ilfm && perf && hs.any (·.displacedBy5ci)
  -- (i)
  let hs1 := if ilfm && perf then hs.filter (fun h => !h.displacedBy5ci) else hs
  -- (ii)
  let others := hs1.any (fun h => !h.isIllegalityOrFM)
  let iiApplies := match rd with
    | .exclusive => !iApplies && others
    | .residual => others
  let hs2 := if ilfm && iiApplies then hs1.filter (fun h => !h.isIllegalityOrFM) else hs1
  -- (iii)
  if hs2.any (·.isIllegality) then hs2.filter (fun h => !h.isFM) else hs2

/-- A characterization is *resolved* when exactly one head remains. -/
def resolved (hs : List Head) : Bool := hs.length == 1

/-- **The hierarchy is not total.** 5(c) speaks only to Illegality and Force Majeure. A
circumstance that is both another Event of Default and another Termination Event (here a
misrepresentation that is also a Schedule-defined Additional Termination Event) keeps both
heads under either reading. -/
theorem hierarchy_not_total :
    hierarchy .exclusive false [.eod .misrepresentation .b, .te .additional [.b]] =
      [.eod .misrepresentation .b, .te .additional [.b]] ∧
    hierarchy .residual false [.eod .misrepresentation .b, .te .additional [.b]] =
      [.eod .misrepresentation .b, .te .additional [.b]] := by decide

/-- **The two readings of 5(c)(ii) diverge.** Take a payment failure caused by an Illegality that
is also an Additional Termination Event (say, a regulatory-change ATE). Under reading E, (i)
removes the 5(a)(i) Event of Default and (ii) does not apply, so Illegality and the ATE both
stand. Under reading R, (ii) then removes the Illegality, and only the ATE is left. -/
theorem hierarchy_readings_diverge :
    let hs := [Head.te (.illegality false) [.b], .eod .failureToPay .b, .te .additional [.b]]
    hierarchy .exclusive true hs = [.te (.illegality false) [.b], .te .additional [.b]] ∧
    hierarchy .residual true hs = [.te .additional [.b]] := by decide

/-- With nothing but Illegality, Force Majeure and the three displaced Events of Default, both
readings agree, and the result is the Illegality alone. -/
theorem hierarchy_core_agrees :
    let hs := [Head.te (.illegality false) [.b], .te (.forceMajeure false) [.b], .eod .failureToPay .b,
               .eod .breach .b]
    hierarchy .exclusive true hs = [.te (.illegality false) [.b]] ∧
    hierarchy .residual true hs = [.te (.illegality false) [.b]] := by decide

/-- An Illegality that does not concern performance, and is also an Event of Default, is
treated as the Event of Default (5(c)(ii)), under both readings. -/
theorem hierarchy_ii_eod_wins (rd : Reading) :
    hierarchy rd false [.te (.illegality true) [.b], .eod .csdLapse .b] = [.eod .csdLapse .b] := by
  cases rd <;> decide

/-! ## Grace periods, Waiting Periods and when an Event of Default exists

All days are Local Business Days. `notice` is the day notice of a failure becomes effective. -/

/-- 5(a)(i): a failure to pay becomes an Event of Default unless it is cured by the end of the
Local Business Day that follows the notice. It exists from the next day. Until then it is a Potential
Event of Default (Section 14). -/
def failureToPayEoDDay (failure notice : Nat) (remedied : Option Nat) : Option Nat :=
  if notice < failure then none
  else match remedied with
    | some r => if r ≤ notice + 1 then none else some (notice + 2)
    | none => some (notice + 2)

/-- 5(a)(ii)(1): other breaches have a 30-day cure period after notice. -/
def breachEoDDay (notice : Nat) (remedied : Option Nat) : Option Nat :=
  match remedied with
  | some r => if r ≤ notice + 30 then none else some (notice + 31)
  | none => some (notice + 31)

/-- 5(a)(vii)(4)(B): a proceeding instituted by an ordinary creditor is an Event of Default if it
leads to a judgment or order (`judgment`), or is not dismissed, discharged, stayed or restrained
within 15 days (`dismissed`). -/
def creditorPetitionEoDDay (instituted : Nat) (judgment dismissed : Option Nat) : Option Nat :=
  let byLapse : Option Nat := match dismissed with
    | some d => if d ≤ instituted + 15 then none else some (instituted + 16)
    | none => some (instituted + 16)
  match judgment, byLapse with
  | some j, some l => some (min j l)
  | some j, none => match dismissed with
      | some d => if j < d then some j else none
      | none => some j
  | none, l => l

/-- Waiting Period (Section 14): 3 Local Business Days for an Illegality and 8 for a Force
Majeure Event. For the credit-support limb there is none when performance is actually
required that day. -/
def waitingPeriod (t : TE) (performanceRequiredThatDay : Bool) : Nat :=
  match t with
  | .illegality false => 3
  | .illegality true => if performanceRequiredThatDay then 0 else 3
  | .forceMajeure false => 8
  | .forceMajeure true => if performanceRequiredThatDay then 0 else 8
  | _ => 0

/-- 5(d): while an Illegality or Force Majeure Event continues, a payment falling due is
deferred to the day after the Waiting Period ends or, if earlier, the day the event stops. -/
def deferredDue (scheduled occurred wp : Nat) (ceases : Option Nat) : Nat :=
  if scheduled < occurred then scheduled
  else
    let endWp := occurred + wp + 1
    let t := match ceases with
      | some c => min c endWp
      | none => endWp
    max scheduled t

/-! ## Automatic Early Termination (6(a), second sentence)

If AET applies to a party, an Early Termination Date occurs on its own when a bankruptcy Event of
Default under 5(a)(vii)(1), (3), (5), (6) or (by analogy) (8) occurs. For (4), or (8) by analogy
to (4), it occurs as of the time immediately before the proceeding was instituted or the petition
presented. Clauses (2), (7) and (9) do not trigger AET. `analogousTo` gives the clause an
event under (8) is analogous to. -/

def aetTriggers (clause : Nat) (analogousTo : Option Nat := none) : Bool :=
  let c := if clause == 8 then analogousTo.getD 0 else clause
  c == 1 || c == 3 || c == 4 || c == 5 || c == 6

/-- The AET Early Termination Date. For a clause 4 event it is the day the proceeding was
instituted (in fact the instant before it), not the day the Event of Default arises. -/
def aetDate (clause : Nat) (analogousTo : Option Nat) (instituted eodDay : Nat) : Option Nat :=
  if !aetTriggers clause analogousTo then none
  else
    let c := if clause == 8 then analogousTo.getD 0 else clause
    if c == 4 then some instituted else some eodDay

/-- **AET relates back.** A creditor's petition presented on day `t` and not dismissed becomes an
Event of Default on day `t + 16`. The AET Early Termination Date is `t`, 16 days earlier. During
that window the parties keep performing, without knowing whether performance will turn out to
have been due: under 6(c)(ii), none was. -/
theorem aet_relates_back (t : Nat) :
    creditorPetitionEoDDay t none none = some (t + 16) ∧
    aetDate 4 none t (t + 16) = some t := by
  simp [creditorPetitionEoDDay, aetDate, aetTriggers]

/-- Clause (7) (a secured party takes possession, or legal process is levied, and it is not
discharged within 15 days) and clause (2) (insolvency, or inability to pay debts) are Events of
Default but never trigger AET. -/
theorem aet_gaps : aetTriggers 2 = false ∧ aetTriggers 7 = false ∧ aetTriggers 9 = false ∧
    aetTriggers 8 (some 7) = false := by decide

/-! ## Section 2(a)(iii): conditions precedent

Each party's obligation to pay is conditioned on (1) no Event of Default *or Potential Event of
Default* with respect to the other party having occurred and continuing, and (2) no Early
Termination Date having occurred or been effectively designated for the Transaction.

### A circularity when both parties fail

Read as simultaneous conditions, the provisions are circular. `dueX` says X's payment
obligation is unconditioned. X's failure to pay is a Potential Event of Default only if X's
payment was due and X did not pay. So X's obligation is due if and only if the other party is not
in Potential Event of Default. -/

/-- The static fixed-point condition for one payment date. -/
def staticConsistent (paidA paidB dueA dueB : Bool) : Bool :=
  (dueA == !(dueB && !paidB)) && (dueB == !(dueA && !paidA))

def boolPairs : List (Bool × Bool) := [(true, true), (true, false), (false, true), (false, false)]

/-- **Mutual non-payment has no symmetric reading.** If neither party pays, the only consistent
states are "A owed and B did not" and "B owed and A did not". Exactly one party is in default,
and the text does not say which. "Both owed" and "neither owed" are both inconsistent. -/
theorem mutual_nonpayment_asymmetric :
    boolPairs.filter (fun (x, y) => staticConsistent false false x y) = [(true, false), (false, true)] := by
  decide

/-- When both pay, the only consistent state is the expected one: both obligations were due. -/
theorem mutual_payment_consistent :
    boolPairs.filter (fun (x, y) => staticConsistent true true x y) = [(true, true)] := by decide

/-- A pays and B does not: the only consistent state is that B owed (and is in Potential Event of
Default), so A's obligation was in fact suspended. A paid something it did not then owe, and the
text is silent on whether A can recover it before close-out. -/
theorem one_sided_nonpayment :
    boolPairs.filter (fun (x, y) => staticConsistent true false x y) = [(false, true)] := by decide

/-- **The temporal reading resolves it.** If the condition is tested when the day begins, before
either failure has happened, both obligations are due and both failures become Potential
Events of Default. From then on, each party's later obligations are suspended by the other's
Potential Event of Default. -/
def temporalDue (peodOtherAtStart : Bool) : Bool := !peodOtherAtStart

theorem temporal_mutual_nonpayment :
    temporalDue false = true ∧ temporalDue false = true ∧
    -- next day: both are in Potential Event of Default, so both are suspended
    temporalDue true = false := by decide

/-! ### The flawed asset

Condition (1) has no time limit. While the other party's Event of Default continues, the
Non-defaulting Party need neither pay nor designate an Early Termination Date. -/

/-- Whether party `p` must pay on day `d`, given the days on which the other party is in
Event of Default or Potential Event of Default, and the effective designation day of any Early
Termination Date. -/
def mustPay (otherDefaultOn : Nat → Bool) (etdDesignated : Option Nat) (d : Nat) : Bool :=
  !otherDefaultOn d && (match etdDesignated with | some e => d < e | none => true)

/-- **Indefinite suspension.** If the default continues and nobody designates, no payment by the
Non-defaulting Party ever falls due. Meanwhile the defaulting party's own obligations stay
due, because they depend on the Non-defaulting Party's status. -/
theorem flawed_asset_indefinite (start : Nat) :
    ∀ d, start ≤ d → mustPay (fun x => decide (start ≤ x)) none d = false := by
  intro d h; simp [mustPay, h]

/-! ## Section 2(c): payment netting -/

/-- What each party owes the other on one date, in one currency, for one Transaction (or, under
Multiple Transaction Payment Netting, for one group and one pair of Offices). -/
structure Gross where
  byA : Int
  byB : Int
deriving DecidableEq, Repr

/-- The single obligation 2(c) leaves: the party with the larger total pays the excess. Equal
totals discharge both. -/
def net2c (g : Gross) : Option (Party × Int) :=
  if g.byA > g.byB then some (.a, g.byA - g.byB)
  else if g.byB > g.byA then some (.b, g.byB - g.byA)
  else none

/-- Signed transfer from A to B. -/
def transferAB : Option (Party × Int) → Int
  | some (.a, x) => x
  | some (.b, x) => -x
  | none => 0

theorem net2c_preserves (g : Gross) : transferAB (net2c g) = g.byA - g.byB := by
  unfold net2c
  by_cases h1 : g.byA > g.byB
  · simp [h1, transferAB]
  · by_cases h2 : g.byB > g.byA
    · simp [h1, h2, transferAB]; omega
    · simp [h1, h2, transferAB]; omega

theorem net2c_positive (g : Gross) (p : Party) (x : Int) (h : net2c g = some (p, x)) : x > 0 := by
  unfold net2c at h
  split at h
  · cases h; omega
  · split at h
    · cases h; omega
    · cases h

/-- 2(c) nets first, and 2(a)(iii) then suspends the netted obligation of a party whose condition
fails. This is the reading in *Lomas v JFB Firth Rixson* [2012] EWCA Civ 419, paras 72–79: "would
otherwise be payable" in 2(c) applies whether or not the conditions are met. There is no netting
across dates (para 113). -/
def netWithConditions (g : Gross) (aSuspended bSuspended : Bool) : Option (Party × Int) :=
  match net2c g with
  | some (.a, x) => if aSuspended then none else some (.a, x)
  | some (.b, x) => if bSuspended then none else some (.b, x)
  | none => none

/-- The reading *Lomas* rejected (*Marine Trade* [2009] EWHC 2656 (Comm)): suspend first, then net. -/
def netWithConditionsSuspendFirst (g : Gross) (aSuspended bSuspended : Bool) : Option (Party × Int) :=
  net2c { byA := if aSuspended then 0 else g.byA, byB := if bSuspended then 0 else g.byB }

/-- **Netting first: no gross-up.** If both owe on the same date and B is in default, B pays only the
net. Suspending A's obligation changes nothing, because after netting A owes nothing. -/
theorem suspension_after_netting (x y : Int) (hx : 0 < x) (hy : x < y) :
    netWithConditions ⟨x, y⟩ true false = some (.b, y - x) ∧ net2c ⟨x, y⟩ = some (.b, y - x) := by
  have h1 : ¬ (x > y) := by omega
  have h2 : y > x := by omega
  simp [netWithConditions, net2c, h1, h2]

/-- Under the rejected suspend-first reading, B would pay its whole gross amount. The finding first
recorded as I12 relied on this reading, and *Lomas* rules it out. -/
theorem suspendFirst_grosses_up (x y : Int) (hx : 0 < x) (hy : x < y) :
    netWithConditionsSuspendFirst ⟨x, y⟩ true false = some (.b, y) := by
  unfold netWithConditionsSuspendFirst net2c
  have : ¬ (0 > y) := by omega
  have : y > 0 := by omega
  simp [*]

/-- Under netting first, a suspended net payer simply pays nothing; the net amount is what is held. -/
theorem suspension_holds_net (x y : Int) (hy : y < x) :
    netWithConditions ⟨x, y⟩ true false = none := by
  have h1 : x > y := by omega
  simp [netWithConditions, net2c, h1]

/-! ## Designating an Early Termination Date: who may do it (6(a), 6(b)(iv)) -/

/-- Who may designate, for a characterization and (for Tax Event Upon Merger) the Burdened Party.
This ignores timing conditions (the transfer period, the Waiting Period) and the requirement that the
event be continuing. -/
def designators (h : Head) (burdened : Option Party := none) : List Party :=
  match h with
  | .eod _ d => [d.other]                                   -- 6(a): the Non-defaulting Party
  | .te (.illegality _) _ | .te (.forceMajeure _) _ => [.a, .b]   -- 6(b)(iv)(2)(A): either party
  | .te .taxEvent aff => aff                                -- 6(b)(iv)(1): any Affected Party
  | .te .taxEventUponMerger _ => match burdened with | some p => [p] | none => []
  | .te .creditEventUponMerger aff =>
      if aff.length == 1 then aff.map Party.other else []   -- the Non-affected Party, if one AP
  | .te .additional aff =>
      if aff.length == 1 then aff.map Party.other           -- the Non-affected Party, if one AP
      else aff                                              -- any Affected Party, if two

/-- **Credit Event Upon Merger with two Affected Parties: nobody may designate.** 6(b)(iv)(1)
gives the right to the Non-affected Party "if there is only one Affected Party". CEUM can apply
to both parties (the Schedule elects it party by party), and then no one holds the right. For an
Additional Termination Event the text covers the two-party case explicitly; for CEUM it does
not. -/
theorem ceum_two_affected_no_designator :
    designators (.te .creditEventUponMerger [.a, .b]) = [] ∧
    designators (.te .additional [.a, .b]) = [.a, .b] := by decide

/-- Every other characterization has a designator (for TEUM, once the Burdened Party is known). -/
theorem designators_nonempty_otherwise (e : EoD) (d : Party) (c : Bool) (p : Party) :
    designators (.eod e d) ≠ [] ∧ designators (.te (.illegality c) [p]) ≠ [] ∧
    designators (.te (.forceMajeure c) [p]) ≠ [] ∧ designators (.te .taxEvent [p]) ≠ [] ∧
    designators (.te .taxEventUponMerger [p]) (some p) ≠ [] ∧
    designators (.te .creditEventUponMerger [p]) ≠ [] ∧ designators (.te .additional [p]) ≠ [] := by
  cases d <;> cases p <;> simp [designators]

/-- 6(a)/6(b)(iv): a designated Early Termination Date must be no earlier than the day the notice
is effective. The notice may not be more than 20 days before it. For a partial Illegality or Force
Majeure designation, it must be at least two Local Business Days after the notice. -/
def validDesignation (noticeEff etd : Nat) (partialILFM : Bool) : Bool :=
  etd ≤ noticeEff + 20 && (if partialILFM then noticeEff + 2 ≤ etd else noticeEff ≤ etd)

/-! ## Terminated Transactions and Affected Transactions (Section 14) -/

/-- Affected Transactions. For an Illegality, Force Majeure Event, Tax Event or TEUM, the
Transactions the event affects. For any other Termination Event (CEUM, ATE), all
Transactions. -/
def affectedTxns (t : TE) (all affectedByEvent : List Nat) : List Nat :=
  match t with
  | .illegality _ | .forceMajeure _ | .taxEvent | .taxEventUponMerger => affectedByEvent
  | .creditEventUponMerger | .additional => all

/-- **The "all Transactions are Affected" qualifier is idle for CEUM and ATE.** 6(e)(iv), 6(f)
and limb (c) of Unpaid Amounts give some effects only to an ATE "in respect of which all
outstanding Transactions are Affected Transactions". Under the Section 14 definition, an ATE's
Affected Transactions are always all Transactions, so the qualifier does work only when the
Schedule overrides that definition. -/
theorem ate_ceum_always_all (all x : List Nat) :
    affectedTxns .additional all x = all ∧ affectedTxns .creditEventUponMerger all x = all := by
  simp [affectedTxns]

/-! ## Section 6(e): payments on early termination

`coa p t` is the Close-out Amount that party `p`, as Determining Party, puts on Transaction `t`:
a loss to `p` is positive, a gain negative. `unpaid p t` is the Unpaid Amount owing *to* `p` on
`t`. -/

structure Book where
  coa : Party → Nat → Int
  unpaid : Party → Nat → Int

def sumOver (f : Nat → Int) : List Nat → Int
  | [] => 0
  | t :: ts => f t + sumOver f ts

/-- The basis of an Early Termination Date: an Event of Default (with the Defaulting Party), a
Termination Event with one Affected Party, or one with two. -/
inductive Basis
  | eod (defaulting : Party)
  | oneAffected (affected : Party)
  | twoAffected
deriving DecidableEq, Repr

/-- Result: who pays whom, and **twice** the amount. 6(e)(ii)(2) halves a difference, so the
model keeps the doubled amount to stay exact in integers. `none` means nothing is payable. -/
abbrev Settlement := Option (Party × Party × Int)

def settleSigned (receiverIfPos : Party) (twiceAmount : Int) : Settlement :=
  if twiceAmount > 0 then some (receiverIfPos.other, receiverIfPos, twiceAmount)
  else if twiceAmount < 0 then some (receiverIfPos, receiverIfPos.other, -twiceAmount)
  else none

/-- 6(e)(i) / (ii)(1): the Non-defaulting (Non-affected) Party `n` totals its Close-out Amounts and
the Unpaid Amounts owed to it, less the Unpaid Amounts owed to the other party. If the result is
positive the other party pays `n`; if negative, `n` pays the absolute value. -/
def etaOneSided (bk : Book) (T : List Nat) (n : Party) : Settlement :=
  settleSigned n (2 * (sumOver (bk.coa n) T + sumOver (bk.unpaid n) T - sumOver (bk.unpaid n.other) T))

/-- 6(e)(ii)(2): each party determines its own total Close-out Amount. X is the party with the
higher figure and Y the one with the lower. The amount is half the difference, plus the Unpaid
Amounts owed to X, less those owed to Y. If positive Y pays X; if negative X pays Y. `tieX` is
the party treated as X when the two figures are equal; the text does not say who that is. -/
def etaTwoSided (bk : Book) (T : List Nat) (tieX : Party) : Settlement :=
  let ca := sumOver (bk.coa .a) T
  let cb := sumOver (bk.coa .b) T
  let x := if ca > cb then Party.a else if cb > ca then Party.b else tieX
  let y := x.other
  let cx := sumOver (bk.coa x) T
  let cy := sumOver (bk.coa y) T
  settleSigned x ((cx - cy) + 2 * (sumOver (bk.unpaid x) T - sumOver (bk.unpaid y) T))

def eta (bk : Book) (T : List Nat) : Basis → Settlement
  | .eod d => etaOneSided bk T d.other
  | .oneAffected ap => etaOneSided bk T ap.other
  | .twoAffected => etaTwoSided bk T .a

/-- **Totality within one Early Termination Date.** Whatever the basis, the result is either
nothing or exactly one payment, from one party to the other, of a positive amount. -/
theorem eta_total (bk : Book) (T : List Nat) (bs : Basis) :
    eta bk T bs = none ∨ ∃ payer payee x, eta bk T bs = some (payer, payee, x) ∧ payer ≠ payee ∧ x > 0 := by
  have key : ∀ (r : Party) (v : Int), settleSigned r v = none ∨
      ∃ payer payee x, settleSigned r v = some (payer, payee, x) ∧ payer ≠ payee ∧ x > 0 := by
    intro r v
    unfold settleSigned
    by_cases h1 : v > 0
    · right; exact ⟨r.other, r, v, by simp [h1], Party.other_ne r, h1⟩
    · by_cases h2 : v < 0
      · right; exact ⟨r, r.other, -v, by simp [h1, h2], fun h => Party.other_ne r h.symm, by omega⟩
      · left; simp [h1, h2]
  cases bs with
  | eod d => exact key _ _
  | oneAffected ap => exact key _ _
  | twoAffected => exact key _ _

/-- The payment owed, signed from the point of view of party A (positive: A receives), doubled. -/
def toA : Settlement → Int
  | some (_, .a, x) => x
  | some (_, .b, x) => -x
  | none => 0

theorem toA_settleSigned (r : Party) (v : Int) : toA (settleSigned r v) = (if r = .a then v else -v) := by
  unfold settleSigned toA
  by_cases h1 : v > 0
  · cases r <;> simp [h1, Party.other]
  · by_cases h2 : v < 0
    · cases r <;> simp [h1, h2, Party.other]
    · have : v = 0 := by omega
      cases r <;> simp [h1, h2, this]

/-- **Two Affected Parties: a tie does not matter.** When both parties' Close-out totals are equal,
"X" and "Y" are undefined. Choosing either one gives the same payment. -/
theorem two_affected_tie_irrelevant (bk : Book) (T : List Nat)
    (h : sumOver (bk.coa .a) T = sumOver (bk.coa .b) T) :
    toA (etaTwoSided bk T .a) = toA (etaTwoSided bk T .b) := by
  unfold etaTwoSided
  have h1 : ¬ (sumOver (bk.coa .a) T > sumOver (bk.coa .b) T) := by omega
  have h2 : ¬ (sumOver (bk.coa .b) T > sumOver (bk.coa .a) T) := by omega
  simp only [h1, h2, if_false]
  rw [toA_settleSigned, toA_settleSigned]
  simp [Party.other]
  omega

/-- The two-Affected-Party formula as a signed payment to A: half the difference in Close-out
totals plus the Unpaid Amounts difference. -/
theorem two_affected_formula (bk : Book) (T : List Nat) :
    toA (etaTwoSided bk T .a) =
      (sumOver (bk.coa .a) T - sumOver (bk.coa .b) T) +
      2 * (sumOver (bk.unpaid .a) T - sumOver (bk.unpaid .b) T) := by
  unfold etaTwoSided
  by_cases h1 : sumOver (bk.coa .a) T > sumOver (bk.coa .b) T
  · simp only [h1, if_true]; rw [toA_settleSigned]; simp [Party.other]
  · by_cases h2 : sumOver (bk.coa .b) T > sumOver (bk.coa .a) T
    · simp only [h1, h2, if_true, if_false]; rw [toA_settleSigned]; simp [Party.other]; omega
    · simp only [h1, h2, if_false]; rw [toA_settleSigned]; simp [Party.other]

/-- The one-sided formula as a signed payment to A. -/
theorem one_sided_formula (bk : Book) (T : List Nat) (n : Party) :
    toA (etaOneSided bk T n) =
      (if n = .a then 1 else -1) *
      (2 * (sumOver (bk.coa n) T + sumOver (bk.unpaid n) T - sumOver (bk.unpaid n.other) T)) := by
  unfold etaOneSided; rw [toA_settleSigned]; cases n <;> simp

/-- **Consistency of the two formulas.** If B's Close-out total is the mirror of A's (both value
the terminated book the same way), the two-Affected-Party amount equals the one-Affected-Party
amount with A as the Non-affected Party. -/
theorem two_affected_mirror (bk : Book) (T : List Nat)
    (h : sumOver (bk.coa .b) T = - sumOver (bk.coa .a) T) :
    toA (etaTwoSided bk T .a) = toA (etaOneSided bk T .a) := by
  rw [two_affected_formula, one_sided_formula]; simp [Party.other]; omega

/-- An Event of Default and a one-Affected-Party Termination Event use the same formula
(6(e)(ii)(1)). For the same book and the same Terminated Transactions they produce the same
payment. They differ only in which Transactions are terminated, when the amount is payable
(6(d)(ii)) and whether set-off is available (6(f)). -/
theorem eod_eq_one_affected (bk : Book) (T : List Nat) (d : Party) :
    eta bk T (.eod d) = eta bk T (.oneAffected d) := rfl

/-! ## Unpaid Amounts and Close-out Amounts partition the payment stream

For a scheduled payment on day `s` and an Early Termination Date `e`: if `s ≤ e` it is an
Unpaid Amount (including amounts that would have been payable but for 2(a)(iii) or 5(d)); if
`s > e` it is one of the future payments the Close-out Amount replaces (valued on the
assumption that the 2(a)(iii) conditions are satisfied). -/

inductive Bucket | unpaid | closeOut
deriving DecidableEq, Repr

def bucket (s e : Nat) : Bucket := if s ≤ e then .unpaid else .closeOut

/-- Every scheduled payment falls in exactly one bucket. No payment escapes, and none is
counted twice. -/
theorem bucket_partition (s e : Nat) :
    (bucket s e = .unpaid ∧ s ≤ e) ∨ (bucket s e = .closeOut ∧ e < s) := by
  unfold bucket; by_cases h : s ≤ e <;> simp [h]; omega

/-- Limb (c) of Unpaid Amounts: an Early Termination Amount from an earlier Early Termination Date
that is still unpaid is folded into the new one only if the new date results from an Event of
Default, a CEUM, or an ATE affecting all Transactions. -/
def priorETAFoldedIn (h : Head) (allAffected : Bool) : Bool :=
  match h with
  | .eod _ _ => true
  | .te .creditEventUponMerger _ => true
  | .te .additional _ => allAffected
  | _ => false

/-- **An unpaid Early Termination Amount from an Illegality is never netted into a later
Illegality, Force Majeure or Tax Event close-out.** It stays a separate debt that accrues
interest (6(e)(iv)(2)), even when the later close-out covers every remaining Transaction. -/
theorem illegality_eta_not_folded (c : Bool) (p : List Party) (all : Bool) :
    priorETAFoldedIn (.te (.illegality c) p) all = false ∧
    priorETAFoldedIn (.te (.forceMajeure c) p) all = false ∧
    priorETAFoldedIn (.te .taxEvent p) all = false := by
  simp [priorETAFoldedIn]

/-! ## Section 6(f): set-off -/

/-- Set-off is available, at the Non-defaulting or Non-affected Party's option, when there is a
Defaulting Party, or one Affected Party and either a CEUM or a Termination Event affecting all
Transactions. -/
def setOffAvailable (bs : Basis) (isCEUM allAffected : Bool) : Bool :=
  match bs with
  | .eod _ => true
  | .oneAffected _ => isCEUM || allAffected
  | .twoAffected => false

/-- Set the Early Termination Amount `eta` (owed by Payer to Payee) off against Other Amounts
`oth` (owed by Payee to Payer): both are reduced by the smaller. -/
def setOff (eta oth : Int) : Int × Int :=
  let m := min eta oth
  (eta - m, oth - m)

theorem setOff_conserves (eta oth : Int) : (setOff eta oth).1 - (setOff eta oth).2 = eta - oth := by
  simp only [setOff]; omega

theorem setOff_one_side_zero (eta oth : Int) : (setOff eta oth).1 = 0 ∨ (setOff eta oth).2 = 0 := by
  simp only [setOff]; omega

/-- **No set-off with two Affected Parties, or after a partial Illegality, Force Majeure or Tax
Event close-out.** -/
theorem setOff_unavailable (p : Party) :
    setOffAvailable .twoAffected true true = false ∧ setOffAvailable (.oneAffected p) false false = false := by
  simp [setOffAvailable]

/-! ## A race: who designates first fixes the basis

One circumstance can be both an Event of Default with respect to B and an Additional
Termination Event with two Affected Parties (say a ratings trigger that applies to both). 6(a)
lets A, as Non-defaulting Party, terminate *all* Transactions on the 6(e)(i) basis, using only A's
valuation. 6(b)(iv)(1) lets *either* Affected Party, including B, terminate on the two-Affected-
Party basis, which splits the difference between both parties' valuations. 5(c) does not say
which characterization governs. The basis depends on who serves notice first. -/

def raceBook : Book where
  coa := fun p _ => match p with | .a => 100 | .b => -60   -- A puts its loss at 100; B puts its gain at 60
  unpaid := fun _ _ => 0

/-- On one Transaction, if A closes out under 6(a), B pays A 100 (A's own figure). If B gets in
first under the two-Affected-Party ATE route, B pays A 80, half of (100 − (−60)). Amounts are
doubled. -/
theorem race_outcomes :
    eta raceBook [1] (.eod .b) = some (.b, .a, 200) ∧
    eta raceBook [1] .twoAffected = some (.b, .a, 160) := by decide

/-! ## The 2002 Master Agreement Protocol: a fourth layer on top of 5(c)

The Protocol (2003) amends pre-2002 definitions booklets and credit support documents for use
with a 2002 Master. It does not amend the Master itself. Between two Adhering Parties, an Annex
applies only if both selected it (Protocol §1(c)). Annex 5 (1998 FX Definitions) adds this rule: an
event that would be an Illegality or Force Majeure Event but is also an applicable Disruption
Event is treated as the Disruption Event, and as *not* an Illegality or Force Majeure Event, for
the Definitions and for the Master Agreement. -/

/-- Protocol §1(c): the Annexes in force between two Adhering Parties are those both selected. -/
def annexesInForce (selA selB : List Nat) : List Nat := selA.filter (selB.contains ·)

theorem annexes_symmetric (x y : List Nat) (n : Nat) :
    (annexesInForce x y).contains n = (annexesInForce y x).contains n := by
  simp [annexesInForce, Bool.and_comm]

/-- 5(c) as Annex 5 modifies it: when a Disruption Event applies, the Illegality and Force
Majeure heads are dropped first. -/
def hierarchyFX (rd : Reading) (perf disruption : Bool) (hs : List Head) : List Head :=
  hierarchy rd perf (if disruption then hs.filter (fun h => !h.isIllegalityOrFM) else hs)

/-- **Annex 5 removes the 5(c)(i) shield.** A payment failure caused by an illegal currency
restriction is, in the base Master, only an Illegality, and the 5(a)(i) Event of Default is
displaced. Once the same event counts as a Disruption Event, it is "not an Illegality". 5(c)(i)
then has nothing to act on, and the 5(a)(i) Event of Default survives under both readings. The
payer is protected only if the Disruption Fallback itself changes the payment obligation. Under
a fallback such as No Fault Termination, the Annex then deems an Illegality to have occurred,
for termination purposes only. -/
theorem fx_annex_reinstates_payment_eod (rd : Reading) :
    hierarchy rd true [.te (.illegality false) [.b], .eod .failureToPay .b] = [.te (.illegality false) [.b]] ∧
    hierarchyFX rd true true [.te (.illegality false) [.b], .eod .failureToPay .b] = [.eod .failureToPay .b] := by
  cases rd <;> decide

end ISDA
end Derivatives
