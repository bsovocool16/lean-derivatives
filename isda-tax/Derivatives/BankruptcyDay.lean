/-!
# ISDA 2002, 2(a)(iii) on the day a party files

The solvent party `N` owes the filing party `D` a payment (net under 2(c)) on the day `D` files.
Is it still owed? Three layers decide.

* **The contract.** 2(a)(iii)(1) makes the payment conditional on no Event of Default of `D`
  "has occurred and is continuing". A voluntary petition is a 5(a)(vii) Event of Default at once.
  The text does not fix when on the due date the condition is tested (`Test`), and on the filing
  day that choice meets the intraday order of petition and payment (`Order`). AET, if elected,
  puts the Early Termination Date immediately before the petition (6(a)); the payment is then an
  Unpaid Amount or inside the Close-out Amount (6(c)(ii), 6(e), Section 14).
* **US Chapter 11.** 365(e)(1)(B) bars modifying a debtor's contract rights because of "a case";
  560 shields only the right to liquidate, terminate or accelerate a swap and to net the result.
  *Lehman v. Metavante* (Bankr. S.D.N.Y., bench ruling 15 Sept 2009; order 17 Sept 2009, ECF 5209
  in 08-13555): a counterparty that has not terminated must pay "without regard to any alleged
  defaults", with default interest, and its right to terminate a year late is lost. *BNY Corporate
  Trustee*, 422 B.R. 407, 419-20 (2010): the parent's (LBHI's) earlier petition counts as "a case"
  for LBSF.
* **English law.** *Lomas v JFB Firth Rixson* [2012] EWCA Civ 419: the suspension has no terminus
  ([62]); no implied duty to terminate within a reasonable time ([39]-[41]); a sum due before the
  Event of Default stays payable ([21]); the indefinite suspension is not uncommercial ([92]) and
  does not offend the pari passu rule because no debt existed when the bankruptcy began ([98]);
  the parent's earlier filing defeats the debtor regardless ([93]). Amounts held back do enter
  close-out netting on termination (third appeal, [103]-[120]).

The 2014 ISDA Section 2(a)(iii) amendment (bilateral, June 2014) lets the defaulting party serve
a notice that fixes a Condition End Date (90 days proposed, negotiable), after which payment
resumes. `timeLimit` models it as resolved: a notice was served and the date falls `w` days on.

No ISDA text is reproduced. Clause fingerprints are in `ISDA-HASHES.tsv`.
-/

namespace Derivatives
namespace ISDA
namespace BankruptcyDay

/-- Whose insolvency law decides the suspension's effect on the estate. -/
inductive Forum | us | england
deriving DecidableEq, Repr

/-- When on the due date 2(a)(iii)(1) is tested. The 2002 text leaves this open (finding I11, w6). -/
inductive Test | startOfDay | atPayment | endOfDay
deriving DecidableEq, Repr

/-- Which comes first on the due date: `D`'s petition, or the moment `N` pays. -/
inductive Order | fileFirst | payFirst
deriving DecidableEq, Repr

/-- What `N` does after the petition. `prompt` is a termination the courts treat as "because of"
the filing; `late` is one made after the market has moved (Metavante: about a year). -/
inductive Act | prompt | late | wait
deriving DecidableEq, Repr

structure Facts where
  forum : Forum
  aet : Bool                     -- AET applies to `D` (Schedule Part 1)
  timeLimit : Option Nat := none -- 2014 amendment: payment resumes `w` days after `D`'s notice
  priorEoD : Bool := false       -- another Event of Default of `D` already continuing (e.g. its
                                 -- Credit Support Provider filed earlier, as LBHI did)
  test : Test
  order : Order
  act : Act
deriving DecidableEq, Repr

/-- Where the filing-day amount ends up. -/
inductive Outcome
  | paid            -- `N` must pay it (on the due date, or as compelled, with default interest)
  | closeOut        -- it reaches the estate inside the 6(e) Early Termination Amount
  | after (w : Nat) -- held back, then payable from the Condition End Date
  | never           -- held back with no terminus
deriving DecidableEq, Repr

/-- Does the estate ever receive the value? (Time value and close-out valuation aside.) -/
def Outcome.reaches : Outcome → Bool
  | .never => false
  | _ => true

/-- The 2(a)(iii)(1) condition fails for the filing-day payment. -/
def condFails (f : Facts) : Bool :=
  f.priorEoD || match f.test, f.order with
    | .startOfDay, _ => false
    | .atPayment, .fileFirst => true
    | .atPayment, .payFirst => false
    | .endOfDay, _ => true

/-- The three layers, applied in order. -/
def outcome (f : Facts) : Outcome :=
  if f.aet then .closeOut                 -- 6(a) AET; protected by 560 in the US
  else if !condFails f then .paid         -- due before the default: Lomas [21]; US 541
  else match f.forum, f.act with
    | .us, .prompt => .closeOut           -- 560: termination and netting are shielded
    | .us, _ => .paid                     -- 365(e)(1)(B); Metavante: perform, late right lost
    | .england, .wait =>
        match f.timeLimit with
        | some w => .after w              -- 2014 amendment
        | none => .never                  -- Lomas [62], [92], [98]
    | .england, _ => .closeOut            -- Lomas [41]: termination any time; [120] netting

/-! ## Where the split comes from -/

/-- In Chapter 11 the estate always receives the value: whatever the test reading, the intraday
order or `N`'s choice, the amount is either paid or netted in a close-out. -/
theorem us_always_reaches (f : Facts) (h : f.forum = .us) : (outcome f).reaches = true := by
  obtain ⟨fo, aet, tl, pe, t, o, a⟩ := f
  subst h
  cases aet <;> cases pe <;> cases t <;> cases o <;> cases a <;> rfl

/-- **The split, exactly.** The estate's receipt differs between the two courts iff there is no
AET, the condition fails, `N` waits, and no Condition End Date has been fixed. -/
theorem split_iff (f : Facts) :
    (outcome { f with forum := .us }).reaches ≠ (outcome { f with forum := .england }).reaches ↔
      f.aet = false ∧ condFails f = true ∧ f.act = .wait ∧ f.timeLimit = none := by
  obtain ⟨fo, aet, tl, pe, t, o, a⟩ := f
  cases aet <;> cases pe <;> cases t <;> cases o <;> cases a <;> cases tl <;>
    simp [outcome, condFails, Outcome.reaches]

/-- AET closes the gap in both courts, whatever the clock and whatever `N` does. -/
theorem aet_closes (f : Facts) (h : f.aet = true) : outcome f = .closeOut := by
  simp [outcome, h]

/-- A 2014-amendment Condition End Date bounds `N`'s gain to time value in both courts. -/
theorem time_limit_bounds (f : Facts) (w : Nat) (h : f.timeLimit = some w) :
    (outcome f).reaches = true := by
  obtain ⟨fo, aet, tl, pe, t, o, a⟩ := f
  cases h
  cases fo <;> cases aet <;> cases pe <;> cases t <;> cases o <;> cases a <;> rfl

/-! ## The Lehman cases -/

/-- Metavante: LBHI filed 15 Sept 2008, LBSF on 3 Oct; Metavante neither paid nor terminated. -/
def metavante : Facts :=
  { forum := .us, aet := false, priorEoD := true, test := .startOfDay, order := .payFirst, act := .wait }

/-- Lomas, second appeal (LBSF v Carlton): same parent filing, same inaction, English court. -/
def carlton : Facts := { metavante with forum := .england }

/-- Lomas, third appeal (Pioneer v Cosco): a winding-up resolution triggers AET. -/
def pioneer : Facts :=
  { forum := .england, aet := true, priorEoD := true, test := .startOfDay, order := .payFirst, act := .wait }

/-- Same debtor, same parent filing, same inaction by the counterparty: New York orders payment,
London lets the counterparty keep it. Only the forum differs. -/
theorem lbsf_two_courts :
    outcome metavante = .paid ∧ outcome carlton = .never ∧ outcome pioneer = .closeOut ∧
    carlton = { metavante with forum := .england } := by decide

/-- Why the Lehman cases never reached the filing-day question: with the parent's earlier petition
continuing, the clock cannot matter in either court (Lomas [93]). -/
theorem prior_default_moots_clock (f : Facts) (t : Test) (o : Order) (h : f.priorEoD = true) :
    outcome { f with test := t, order := o } = outcome f := by
  obtain ⟨fo, aet, tl, pe, t0, o0, a⟩ := f
  subst h
  cases aet <;> cases t <;> cases o <;> cases t0 <;> cases o0 <;> simp [outcome, condFails]

/-! ## The live gap: a single-entity debtor in an English court -/

/-- The gap's facts: no AET, no time limit, no earlier default, `N` waits. -/
def gap (t : Test) (o : Order) : Facts :=
  { forum := .england, aet := false, test := t, order := o, act := .wait }

/-- On the filing day the three readings of the test give three answers. Under the at-payment
reading the answer belongs to whoever moves first that day. -/
theorem gap_readings :
    outcome (gap .startOfDay .fileFirst) = .paid ∧ outcome (gap .startOfDay .payFirst) = .paid ∧
    outcome (gap .atPayment .payFirst) = .paid ∧ outcome (gap .atPayment .fileFirst) = .never ∧
    outcome (gap .endOfDay .payFirst) = .never ∧ outcome (gap .endOfDay .fileFirst) = .never := by
  decide

/-- **Exploit E1 (payer's clock).** Under the at-payment reading, `N` chooses `Order` by choosing
when to pay, and the choice moves the whole amount. A counterparty that expects the petition
today holds its payment until after it and keeps the payment for good. -/
theorem payer_clock_exploit :
    (outcome (gap .atPayment .payFirst)).reaches = true ∧
    (outcome (gap .atPayment .fileFirst)).reaches = false := by decide

/-- **Patch P1.** Test 2(a)(iii)(1) as at the start of the due date. The outcome no longer depends
on who moves first that day, and a Defaulting Party's petition later the same day leaves that
day's payment owed (consistent with Lomas [21]). -/
theorem start_of_day_patch (o o' : Order) (a : Act) (tl : Option Nat) :
    outcome { gap .startOfDay o with act := a, timeLimit := tl } =
      outcome { gap .startOfDay o' with act := a, timeLimit := tl } := by
  cases o <;> cases o' <;> rfl

/-- **Trap T1 (debtor's calendar).** Under the end-of-day reading, a debtor that files on a day it
is due to receive a net payment forfeits that payment in an English court; filing the next day
keeps it. The petition's date, which `D` controls, moves the whole amount. -/
theorem debtor_calendar_trap :
    (outcome (gap .endOfDay .payFirst)).reaches = false ∧
    (outcome (gap .startOfDay .payFirst)).reaches = true := by decide

/-- **Trap T2 (waiting in New York).** A US counterparty that waits gains nothing from the clock
and ends up paying anyway (Metavante); only a prompt termination lands it in close-out netting. -/
theorem us_wait_trap (t : Test) (o : Order) :
    outcome { gap t o with forum := .us } = .paid ∧
    outcome { gap t o with forum := .us, act := .prompt } =
      (if condFails (gap t o) then .closeOut else .paid) := by
  cases t <;> cases o <;> decide

end BankruptcyDay
end ISDA
end Derivatives
