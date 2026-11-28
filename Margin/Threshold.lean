/-!
# The $50 million initial margin threshold

* 17 CFR 23.151 "Initial margin threshold amount" and 23.154(a)(3): an entity "may reduce" the
  calculated amount by the threshold, "provided that the reduction does not include any portion of the
  initial margin threshold amount already applied by the covered swap entity or its margin affiliates
  in connection with other uncleared swaps with the counterparty or its margin affiliates".
* 12 CFR 45.3(a)(2) (same in parts 237, 349, 624, 1221): IM collection amount "less the initial margin
  threshold amount (not including any portion ... already applied ...)".

The threshold is one $50m shared by two corporate groups. Each covered swap entity in the first group
applies whatever is left after its affiliates have used some. The text says nothing about
(1) the order in which affiliates draw on it, or (2) whether a portion "already applied" to a swap
comes back when that swap terminates. Amounts are in whole dollars (Nat, so subtraction floors at zero,
matching "greater of zero").
-/

namespace Margin.Threshold

/-- Draw the threshold down across netting sets in the given order; returns IM collected per set. -/
def seq : Nat → List Nat → List Nat
  | _, [] => []
  | t, x :: xs => (x - t) :: seq (t - x) xs

/-- The group-level total does not depend on the order: it is always (Σ IM − threshold)⁺. -/
theorem seq_sum (t : Nat) (xs : List Nat) : (seq t xs).sum = xs.sum - t := by
  induction xs generalizing t with
  | nil => simp [seq]
  | cons x xs ih => simp [seq, ih]; omega

theorem seq_length (t : Nat) (xs : List Nat) : (seq t xs).length = xs.length := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => simp [seq, ih]

/-- But who collects does. Group A's bank (IM $40m) and its CFTC-registered affiliate (IM $30m) face
the same counterparty group. Bank first: the bank collects nothing and the affiliate $20m.
Affiliate first: the affiliate collects nothing and the bank $20m. Each entity's compliance is judged
by its own regulator against its own collected amount, and neither rule says which is right. -/
theorem order_decides_who_collects :
    seq 50 [40, 30] = [0, 20] ∧ seq 50 [30, 40] = [0, 20] := by decide

/-! ## Release on termination

Two readings of "already applied":
* `live`: only swaps still outstanding hold a portion of the threshold;
* `sticky`: a portion once applied stays used. -/

/-- An event in the life of one group pair: a netting set opens with an IM requirement, or closes. -/
inductive Event | open_ (id : Nat) (im : Nat) | close (id : Nat)
  deriving DecidableEq, Repr

/-- Netting sets outstanding after a history, in opening order. -/
def outstanding (es : List Event) : List (Nat × Nat) :=
  es.foldl (fun acc e => match e with
    | .open_ i m => acc ++ [(i, m)]
    | .close i => acc.filter (·.1 != i)) []

/-- Live reading: the threshold is spread over what is outstanding now. -/
def collectLive (t : Nat) (es : List Event) : Nat :=
  (seq t ((outstanding es).map (·.2))).sum

/-- Sticky reading: each netting set uses threshold when it opens and never gives it back. -/
def collectSticky (t : Nat) (es : List Event) : Nat :=
  -- outstanding sets, each charged with whatever it was allotted when it opened
  let step := fun (st : Nat × List (Nat × Nat)) (e : Event) =>
    match e with
    | .open_ i m => let a := min m (t - st.1); (st.1 + a, st.2 ++ [(i, m - a)])
    | .close i => (st.1, st.2.filter (·.1 != i))
  ((es.foldl step (0, [])).2.map (·.2)).sum

/-- A $50m swap opens and uses the whole threshold, then terminates; a second $50m swap opens.
Live reading: nothing to collect. Sticky reading: $50m. -/
def history : List Event := [.open_ 1 50, .close 1, .open_ 2 50]

theorem release_matters : collectLive 50 history = 0 ∧ collectSticky 50 history = 50 := by decide

end Margin.Threshold
