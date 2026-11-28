import Derivatives.ISDASpec

/-!
# Bounded exhaustive comparison of the spec and the compiler

Three history spaces, each enumerated completely:

* `space1`: failures to pay, notices, cures and 6(a) designations by both parties, over 7 days.
* `space2`: Additional Termination Events (one-party and joint), Credit Events Upon Merger and a
  default, with designations by both parties under every route, over 5 days.
* `space3`: an Illegality, failures it causes, an illegality-type Additional Termination Event, and
  designations, over 9 days.

The book has a trade on which both parties owe on the same days, so 2(c) netting matters.
-/

namespace Derivatives
namespace ISDA
namespace SpecSearch
open Compiler

def book : List Trade :=
  [⟨1, [(1, 100, 0), (2, 0, 100), (3, 100, 0), (4, 0, 100), (5, 100, 0), (6, 0, 100), (7, 100, 0), (8, 0, 100)]⟩,
   ⟨2, [(1, 0, 70), (3, 0, 70), (5, 0, 70), (7, 0, 70)]⟩,
   ⟨3, [(2, 60, 40), (4, 60, 40), (6, 60, 40), (8, 60, 40)]⟩]

def inp (h : Nat) : Inputs := { horizon := h, coa := fun p _ => match p with | .a => 50 | .b => -30 }

def opt {α} (o : Option α) (f : α → List Dated) : List Dated := match o with | some x => f x | none => []

/-- One party's failure, notice and cure. -/
def defaultsOf (p : Party) : List (List Dated) :=
  [] :: ([1, 2, 3].flatMap fun m =>
    [none, some 0, some 1].flatMap fun n =>
      [none, some 1, some 2, some 4].map fun c =>
        [⟨m, .miss p false⟩] ++ opt n (fun k => [⟨m + k, .notice p⟩]) ++ opt c (fun k => [⟨m + k, .cure p⟩]))

def space1 : List (List Dated) :=
  let desig (p : Party) : List (List Dated) := [] :: ([2, 3, 4, 5, 6].map fun d => [⟨d, .designate p .eod⟩])
  (defaultsOf .a).flatMap fun da => (defaultsOf .b).flatMap fun db =>
    (desig .a).flatMap fun xa => (desig .b).map fun xb => da ++ db ++ xa ++ xb

def space2 : List (List Dated) :=
  let rs : List Route2 := [.eod, .ate 0, .ceum]
  let desig (p : Party) : List (List Dated) := [] :: (rs.flatMap fun r => [2, 3, 4].map fun d => [⟨d, .designate p r⟩])
  [none, some 1, some 2].flatMap fun ate =>
  [none, some 1].flatMap fun ca =>
  [none, some 1, some 2].flatMap fun cb =>
  [false, true].flatMap fun dflt =>
  (desig .a).flatMap fun xa => (desig .b).map fun xb =>
    opt ate (fun d => [⟨d, .ate 0⟩]) ++ opt ca (fun d => [⟨d, .ceum .a⟩]) ++ opt cb (fun d => [⟨d, .ceum .b⟩]) ++
    (if dflt then [⟨1, .miss .b false⟩, ⟨1, .notice .b⟩] else []) ++ xa ++ xb

def space3 : List (List Dated) :=
  let desigA : List (List Dated) := [] :: ([Route2.illegality, .ate 0, .eod].flatMap fun r => [3, 5, 6, 7].map fun d => [⟨d, .designate .a r⟩])
  let desigB : List (List Dated) := [] :: ([5, 6, 7].map fun d => [⟨d, .designate .b .illegality⟩])
  [1, 2].flatMap fun s =>
  [none, some 0, some 1].flatMap fun m =>
  [none, some 1, some 3].flatMap fun ate =>
  desigA.flatMap fun xa => desigB.map fun xb =>
    [⟨s, .illegality .b [1, 2, 3]⟩] ++ opt m (fun k => [⟨s + k, .miss .b true⟩, ⟨s + k, .notice .b⟩]) ++
    opt ate (fun d => [⟨d, .ate 0⟩]) ++ xa ++ xb

def terms2 : List Terms :=
  [{ ates := [⟨[.b], false⟩], ceum := [.a, .b] }, { ates := [⟨[.a, .b], false⟩], ceum := [.a, .b] }]

def terms3 : Terms := { ates := [⟨[.b], true⟩] }

end SpecSearch
end ISDA
end Derivatives

namespace Derivatives
namespace ISDA
namespace SpecSearch
open Compiler

def pstr : Party → String | .a => "A" | .b => "B"
def rstr : Route2 → String | .eod => "eod" | .ate i => s!"ate{i}" | .ceum => "ceum" | .illegality => "ill"
def estr : Ev → String
  | .miss p i => s!"miss{pstr p}{if i then "!" else ""}"
  | .notice p => s!"notice{pstr p}" | .cure p => s!"cure{pstr p}" | .petition p => s!"pet{pstr p}"
  | .dismiss p => s!"dis{pstr p}" | .voluntaryBankruptcy p => s!"bk{pstr p}" | .ate i => s!"ATE{i}"
  | .ceum p => s!"CEUM{pstr p}" | .illegality p _ => s!"ILL{pstr p}" | .designate p r => s!"des{pstr p}:{rstr r}"
def bstr : Basis → String | .eod p => s!"eod({pstr p})" | .oneAffected p => s!"one({pstr p})" | .twoAffected => "two"
def ostr (o : Spec.SOutcome) : String :=
  match o.1 with | some (d, b) => s!"{d}/{bstr b}/{o.2}" | none => s!"none/{o.2}"
def dstr (x : SpecCompare.Diff) : String :=
  let evs := x.es.map fun e => s!"{e.day}:{estr e.ev}"
  s!"{String.intercalate " " evs} | spec={String.intercalate ";" (x.spec.map ostr)} | comp={String.intercalate ";" (x.compiler.map ostr)}"

def runSpace (name : String) (t : Terms) (h : Nat) (hs : List (List Dated)) : List String :=
  let (n, ds) := SpecCompare.compare t book (inp h) hs
  s!"#SPACE {name} {n} {ds.length}" :: ds.map dstr

end SpecSearch
end ISDA
end Derivatives
