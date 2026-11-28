import Derivatives.ISDAExplore

/-!
# Running the compiler on real elections with generated event streams

`battery terms n seed` runs `n` generated event streams against one Schedule's terms, with no
readings supplied, and tallies how each run ends. The streams come from a small linear-congruential
generator, so every run is reproducible. Each stream mixes the fact patterns that matter for the
close-out machinery:

* failures to pay, with or without notice and cure;
* both parties failing on the same day on different trades;
* Additional Termination Events, Credit Events Upon Merger and Illegalities;
* creditor petitions (dismissed or not) and voluntary bankruptcy;
* designations by either party, on the first day it holds a right (best response) or at random.

Two swaps make up the book. A pays on swap 1 on odd days and B on even days. B pays on swap 2 on
odd days. So without Multiple Transaction Payment Netting, both parties owe on odd days.
-/

namespace Derivatives
namespace ISDA
namespace Battery
open Compiler

def book : List Trade :=
  [⟨1, (List.range 12).map fun i => (i + 1, if i % 2 == 0 then 100 else 0, if i % 2 == 0 then 0 else 100)⟩,
   ⟨2, (List.range 6).map fun i => (2 * i + 1, 0, 70)⟩]

structure Rng where
  s : Nat

def Rng.next (r : Rng) : Nat × Rng :=
  let s := (r.s * 6364136223846793005 + 1442695040888963407) % 18446744073709551616
  (s / 65536, ⟨s⟩)

def Rng.below (r : Rng) (n : Nat) : Nat × Rng :=
  let (x, r) := r.next
  (if n == 0 then 0 else x % n, r)

def Rng.chance (r : Rng) (pct : Nat) : Bool × Rng :=
  let (x, r) := r.below 100
  (x < pct, r)

def pick (r : Rng) : Party × Rng := let (x, r) := r.below 2; (if x == 0 then .a else .b, r)

/-- One generated event stream over days 0–24. -/
def gen (t : Terms) (seed : Nat) : List Dated := Id.run do
  let mut r : Rng := ⟨seed * 7919 + 17⟩
  let mut es : List Dated := []
  -- a failure to pay
  let (c, r1) := r.chance 70; r := r1
  if c then
    let (p, r1) := pick r; r := r1
    let (m, r1) := r.below 6; r := r1
    let day := m + 1
    es := es ++ [⟨day, .miss p false⟩]
    let (both, r1) := r.chance 25; r := r1
    if both then es := es ++ [⟨day, .miss p.other false⟩]
    let (n, r1) := r.chance 80; r := r1
    if n then es := es ++ [⟨day, .notice p⟩]
    let (cu, r1) := r.chance 20; r := r1
    if cu then es := es ++ [⟨day + 1, .cure p⟩]
  -- an Additional Termination Event
  if t.ates.length > 0 then
    let (c, r1) := r.chance 45; r := r1
    if c then
      let (i, r1) := r.below t.ates.length; r := r1
      let (day, r1) := r.below 8; r := r1
      es := es ++ [⟨day + 1, .ate i⟩]
  -- an Illegality that is also an illegality-type Additional Termination Event (5(c)(ii))
  match (List.range t.ates.length).find? (fun i => (t.ates.getD i ⟨[], false⟩).regulatory) with
  | some i =>
    let (c, r1) := r.chance 30; r := r1
    if c then
      let spec := t.ates.getD i ⟨[], false⟩
      let p := spec.affected.headD .b
      let (day, r1) := r.below 5; r := r1
      es := es ++ [⟨day + 1, .ate i⟩, ⟨day + 1, .illegality p [1, 2]⟩, ⟨day + 2, .miss p true⟩]
  | none => pure ()
  -- Credit Event Upon Merger
  let (c, r1) := r.chance 25; r := r1
  if c then
    let (p, r1) := pick r; r := r1
    let (day, r1) := r.below 8; r := r1
    es := es ++ [⟨day + 1, .ceum p⟩]
    let (both, r1) := r.chance 35; r := r1
    if both then es := es ++ [⟨day + 1, .ceum p.other⟩]
  -- Illegality, sometimes causing a missed payment
  let (c, r1) := r.chance 20; r := r1
  if c then
    let (p, r1) := pick r; r := r1
    let (day, r1) := r.below 6; r := r1
    es := es ++ [⟨day + 1, .illegality p [1, 2]⟩]
    let (m, r1) := r.chance 60; r := r1
    if m then es := es ++ [⟨day + 1, .miss p true⟩, ⟨day + 2, .miss p true⟩]
  -- bankruptcy
  let (c, r1) := r.chance 20; r := r1
  if c then
    let (p, r1) := pick r; r := r1
    let (day, r1) := r.below 6; r := r1
    let (vol, r1) := r.chance 30; r := r1
    if vol then es := es ++ [⟨day + 1, .voluntaryBankruptcy p⟩]
    else
      es := es ++ [⟨day + 1, .petition p⟩]
      let (dis, r1) := r.chance 30; r := r1
      if dis then es := es ++ [⟨day + 8, .dismiss p⟩]
  -- designations: each party tries every route on a few days
  for p in Compiler.parties do
    let (k, r1) := r.below 3; r := r1
    for _ in List.range (k + 1) do
      let (day, r1) := r.below 22; r := r1
      let routes := [Route2.eod, .ceum, .illegality] ++ (List.range t.ates.length).map Route2.ate
      let (ri, r1) := r.below routes.length; r := r1
      es := es ++ [⟨day + 1, .designate p (routes.getD ri .eod)⟩]
  return es

/-- Best-response designations: on every day, each party designates under every route; the
compiler accepts only the ones it has a right to, so each party in effect acts on the first day it
can. -/
def genBest (t : Terms) (seed : Nat) : List Dated :=
  let base := (gen t seed).filter fun e => match e.ev with | .designate _ _ => false | _ => true
  let routes := [Route2.eod, .ceum, .illegality] ++ (List.range t.ates.length).map Route2.ate
  base ++ (List.range 24).flatMap fun d => Compiler.parties.flatMap fun p => routes.map fun r => ⟨d, .designate p r⟩

structure Tally where
  runs : Nat := 0
  clean : Nat := 0           -- no halt, no gap
  terminated : Nat := 0      -- reached an Early Termination Date
  mutualHalt : Nat := 0
  sameDay : Nat := 0
  sameDayEoDvsOne : Nat := 0     -- 6(a) against a one-Affected-Party Termination Event
  sameDayEoDvsTwo : Nat := 0     -- 6(a) against a two-Affected-Party Termination Event
  sameDayTEvsTE : Nat := 0
  h5cii : Nat := 0
  ceumGap : Nat := 0
  superseded : Nat := 0
  lookBack : Nat := 0
deriving Repr

def Tally.add (t : Tally) (R : Report) : Tally :=
  let halted := R.halted.isSome
  let gap := !R.gaps.isEmpty
  { t with
    runs := t.runs + 1
    clean := t.clean + (if !halted && !gap then 1 else 0)
    terminated := t.terminated + (if R.etd.isSome && !halted then 1 else 0)
    mutualHalt := t.mutualHalt + (match R.halted with | some (.mutualNonPayment _) => 1 | _ => 0)
    sameDay := t.sameDay + (match R.halted with | some (.sameDayConflict _ _) => 1 | _ => 0)
    sameDayEoDvsOne := t.sameDayEoDvsOne + (match R.halted with
      | some (.sameDayConflict _ bs) => if bs.any (fun b => match b with | .eod _ => true | _ => false) && bs.any (fun b => match b with | .oneAffected _ => true | _ => false) then 1 else 0
      | _ => 0)
    sameDayEoDvsTwo := t.sameDayEoDvsTwo + (match R.halted with
      | some (.sameDayConflict _ bs) => if bs.any (fun b => match b with | .eod _ => true | _ => false) && bs.contains .twoAffected then 1 else 0
      | _ => 0)
    sameDayTEvsTE := t.sameDayTEvsTE + (match R.halted with
      | some (.sameDayConflict _ bs) => if !bs.any (fun b => match b with | .eod _ => true | _ => false) then 1 else 0
      | _ => 0)
    h5cii := t.h5cii + (match R.halted with | some (.hierarchy5cii _) => 1 | _ => 0)
    ceumGap := t.ceumGap + (if gap then 1 else 0)
    superseded := t.superseded + (if R.warnings.any (fun w => match w with | .superseded _ => true | _ => false) then 1 else 0)
    lookBack := t.lookBack + (if R.warnings.any (fun w => match w with | .lookBackPayments _ _ => true | _ => false) then 1 else 0) }

def inputs : Inputs := { horizon := 24, coa := fun p _ => match p with | .a => 50 | .b => -30, otherAmounts := 20 }

/-- Run `n` random streams and `n` best-response streams against one set of terms. -/
def battery (t : Terms) (n : Nat) (seed : Nat := 0) (rd : Readings := {}) : Tally × Tally := Id.run do
  let P := compile t book rd
  let mut ra : Tally := {}
  let mut rb : Tally := {}
  for i in List.range n do
    ra := ra.add (P.run inputs (gen t (seed + i)))
    rb := rb.add (P.run inputs (genBest t (seed + i)))
  return (ra, rb)

end Battery
end ISDA
end Derivatives

namespace Derivatives
namespace ISDA
namespace Battery
open Compiler

/-- Eager halts (the first compiler) against the explorer's verdict. -/
structure XTally where
  runs : Nat := 0
  eagerHalt : Nat := 0
  real : Nat := 0             -- eager halt, and the explorer finds two different outcomes
  spurious : Nat := 0         -- eager halt, but every resolution gives the same outcome
  realMutual : Nat := 0
  spuriousMutual : Nat := 0
  realTie : Nat := 0
  spuriousTie : Nat := 0
  realH5 : Nat := 0
  spuriousH5 : Nat := 0
  ambWithoutEagerHalt : Nat := 0
  notUniqueWithDefaults : Nat := 0
deriving Repr

def XTally.add (t : XTally) (R : Report) (v vd : Prog.Verdict) : XTally :=
  let amb := v.isAmbiguous
  let kind : Nat := match R.halted with
    | some (.mutualNonPayment _) => 1 | some (.sameDayConflict _ _) => 2 | some (.hierarchy5cii _) => 3 | none => 0
  { t with
    runs := t.runs + 1
    eagerHalt := t.eagerHalt + (if kind != 0 then 1 else 0)
    real := t.real + (if kind != 0 && amb then 1 else 0)
    spurious := t.spurious + (if kind != 0 && !amb then 1 else 0)
    realMutual := t.realMutual + (if kind == 1 && amb then 1 else 0)
    spuriousMutual := t.spuriousMutual + (if kind == 1 && !amb then 1 else 0)
    realTie := t.realTie + (if kind == 2 && amb then 1 else 0)
    spuriousTie := t.spuriousTie + (if kind == 2 && !amb then 1 else 0)
    realH5 := t.realH5 + (if kind == 3 && amb then 1 else 0)
    spuriousH5 := t.spuriousH5 + (if kind == 3 && !amb then 1 else 0)
    ambWithoutEagerHalt := t.ambWithoutEagerHalt + (if kind == 0 && amb then 1 else 0)
    notUniqueWithDefaults := t.notUniqueWithDefaults + (if vd.isUnique then 0 else 1) }

def xbattery (t : Terms) (n : Nat) (seed : Nat := 0) : XTally := Id.run do
  let P := compile t book {}
  let X : Prog := ⟨t, book, {}⟩
  let XD : Prog := ⟨t, book, Elections4.defaults⟩
  let mut r : XTally := {}
  for i in List.range n do
    for es in [gen t (seed + i), genBest t (seed + i)] do
      r := r.add (P.run inputs es) (X.explore inputs es) (XD.explore inputs es)
  return r

end Battery
end ISDA
end Derivatives
