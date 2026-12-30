import Bridge.Speed

/-! The 61-bit two-copy program. Its last available call pays for the
readout base. The other calls already give a successor row on the
counter, and all calls give the row on every normalization length. -/
namespace Bridge.Hydra61
open Church Church.Buchholz

variable {n i x s : ℕ}

/-- An ordinal successor, not the next value of the subscript i. -/
def nextRow (i : ℕ) := Control.up (Readout.tower i)

theorem index (i : ℕ) : (notationIso (nextRow i)).val = B i + 1 := by
  rw [notationIso_value]
  exact plus_value (Readout.tower i).val

theorem calls (i x : ℕ) :
    (nextRow i).F x = Readout.iter (Readout.tower i).F x x :=
  ((nextRow i).F_successor (Readout.tower i) rfl x).trans (Readout.iter_same _ _ _)

private theorem square (hx : 4 ≤ x) : x*x ≤ 2^x := by
  induction x, hx using Nat.le_induction with
  | base => decide
  | succ x h ih =>
    have := Nat.mul_le_mul_right x h
    rw [Nat.pow_succ,Nat.succ_mul,Nat.mul_succ]
    omega

/-- A single call beats a variable-base exponential. Compare with the
successor of the first row, whose comparison cost is only three. -/
theorem one_call (hi : 2 ≤ i) (hx : 4 ≤ x) (hn : n ≤ x) :
    n^x < (Readout.tower i).F x := by
  have cmp : (nextRow 1).val < (Readout.tower i).val :=
    Less.arg (Less.index (by omega))
  have win := F_strict (a:=Readout.tower i) (d:=nextRow 1) cmp
    (by omega : 2 ≤ x) (show 3 ≤ x by omega)
  rw [calls] at win
  let f := (Readout.tower 1).F
  have grow : Monotone (fun j => Readout.iter f j x) := by
    refine monotone_nat_of_le_succ (fun j => ?_)
    have le := Readout.iter_ge (Readout.tower_doubles 1).advances (by omega : 2 ≤ x) j
    exact (Readout.tower_doubles 1).advances _ (le_trans (by omega) le)
  have ex := Control.exp_tower 1 x (by omega)
  have ge : x ≤ f x := (Readout.tower_doubles 1).advances x (by omega)
  calc
    n^x ≤ x^x := Nat.pow_le_pow_left hn _
    _ < (2^x)^x := Nat.pow_lt_pow_left Nat.lt_two_pow_self (by omega)
    _ = 2^(x*x) := (Nat.pow_mul ..).symm
    _ ≤ 2^(f x) := Nat.pow_le_pow_right (by decide) ((square hx).trans ex)
    _ ≤ f (f x) := Control.exp_tower 1 _ (by omega)
    _ ≤ Readout.iter f x x := grow (show 2 ≤ x by omega)
    _ < _ := win

private theorem budget (hn : 7 ≤ n) (run : Run n 2 (start n) s)
    (hx : 2 ≤ x) (pay : x ≤ n^n) :
    Readout.iter (Readout.tower (n-5)).F (n^n) x ≤ n^s := by
  have cap := (Church.Finite.lower (by omega) (.inl rfl) (by omega : 1 ≤ n-5)
    run (launch61 hn) hx pay).1
  by_contra! h
  exact cap.not_gt (Nat.pow_lt_pow_right (by omega) h)

private theorem fuel (hn : 7 ≤ n) : n < n^n :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega : 2 ≤ n) n)

/-- The last call removes the outer exponential in the bound on n^s. -/
theorem counter (hn : 7 ≤ n) (run : Run n 2 (start n) s) :
    (nextRow (n-5)).F (n^n-1) < s := by
  have lt := fuel hn
  have cap := budget hn run (by omega : 2 ≤ n^n-1) (by omega)
  rw [calls]
  have ge := Readout.iter_ge (Readout.tower_doubles (n-5)).advances
    (by omega : 2 ≤ n^n-1) (n^n-1)
  have win := one_call (by omega : 2 ≤ n-5) (le_trans (by omega) ge)
    (le_trans (by omega : n ≤ n^n-1) ge)
  have last : ∀ a, Readout.iter (Readout.tower (n-5)).F (n^n) a =
      (Readout.tower (n-5)).F (Readout.iter (Readout.tower (n-5)).F (n^n-1) a) := by
    intro a
    conv => lhs; arg 2; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n^n)]
    rfl
  rw [last] at cap
  exact Nat.lt_of_not_ge (fun bad =>
    (win.trans_le cap).not_ge (Nat.pow_le_pow_right (by omega) bad))

/-- The extra call is available when measuring beta contractions or
the base-n logarithm of the answer. No strategy hypothesis. -/
theorem paths (hn : 7 ≤ n) (run : Run n 2 (start n) s) :
    (nextRow (n-5)).F (n^n) ≤ n^s ∧
    ∀ {u l}, Beta.Path (.app (Beta.linear 2) (Beta.C n)) u l → Beta.Normal u →
      (nextRow (n-5)).F (n^n) < l := by
  have lt := fuel hn
  have le : (nextRow (n-5)).F (n^n) ≤ n^s := by
    rw [calls]
    exact budget hn run (by omega) le_rfl
  exact ⟨le, fun path normal => lt_of_le_of_lt le (Peano.length_gt hn run path normal)⟩

/-- A single unconditional statement for the literal program and all
normalizing paths. The returned numeral has unshared size 5p+6. -/
theorem hydra (hn : 7 ≤ n) :
    ∃ s, Run n 2 (start n) s ∧
      Results.FunctionBound (Beta.linear 2) 61 n (n^(n^s)) (n-5) ∧
      (nextRow (n-5)).F (n^n-1) < s ∧
      (nextRow (n-5)).F (n^n) ≤ n^s ∧
      ∀ {u l}, Beta.Path (.app (Beta.linear 2) (Beta.C n)) u l → Beta.Normal u →
        (nextRow (n-5)).F (n^n) < l := by
  obtain ⟨s,r⟩ := Two.observed n (T.atom n)
  exact ⟨s,r,Church.Finite.bound61 hn r,counter hn r,paths hn r⟩

end Bridge.Hydra61
