import Church.Branch
import Bridge.BranchFuel

/-! Report 533. An ordinal successor for the new launch and
strategy-independent lower bounds beginning at input five. -/
namespace Bridge.Dynamic
open Church Church.Buchholz
open Church.Dynamic (calls linear restart)
open Church.Readout (iter tower tower_doubles)
open Bridge.Hydra61 (nextRow)
variable {n s : ℕ}

private theorem big (hn : 5 ≤ n) : n+1 < calls n := by
  have b := nPlus (n:=n) (by omega)
  exact lt_of_le_of_lt (by omega : n+1 ≤ budget n - 1) (lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (show 2 ≤ n by omega) _))

theorem successor (hn : 5 ≤ n) (r : Run n 2 (start n) s) :
    (nextRow (n-4)).F (calls n-1) ≤ n^s := by
  rw [Hydra61.calls]
  have dom : calls n < (tower (n-4)).F (n^n) := fuel hn (by omega)
  exact restart hn r (by have := big hn; omega) (by omega)

theorem counter (hn : 6 ≤ n) (r : Run n 2 (start n) s) :
    (nextRow (n-4)).F (calls n-2) < s := by
  rw [Hydra61.calls]
  have h5 : 5 ≤ n := by omega
  have lt := big h5
  have dom : calls n < (tower (n-4)).F (n^n) := fuel h5 (by omega)
  have last := restart h5 r (x:=calls n-2) (by omega) (by omega)
  rw [show calls n-1 = (calls n-2)+1 by omega, iter] at last
  have ge := Readout.iter_ge (tower_doubles (n-4)).advances
    (by omega : 2 ≤ calls n-2) (calls n-2)
  have win := Hydra61.one_call (i:=n-4) (n:=n) (by omega) (by omega)
    (le_trans (by omega : n ≤ calls n-2) ge)
  exact lt_of_not_ge (fun bad =>
    (win.trans_le last).not_ge (Nat.pow_le_pow_right (by omega) bad))

private theorem spare (hn : 5 ≤ n) : max 16 (n+3)+1 ≤ 2^n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n h ih => rw [Nat.pow_succ]; omega

/-- All β-paths, including reductions inside abstractions. -/
theorem paths (hn : 5 ≤ n) (r : Run n 2 (start n) s)
    {u : Beta.T} {l : ℕ} (p : Beta.Path (.app (Beta.linear 2) (Beta.C n)) u l)
    (normal : Beta.Normal u) : n^s < l := by
  have b := big hn
  have le := successor hn r
  have adv := ((nextRow (n-4)).F_bounds (calls n-1) (by omega)).1
  have ge : n ≤ n^s := by omega
  have size := p.bound61 normal (r.linear_answer (by omega)).1
  by_contra! h
  have upper : 2^l * (max 16 (n+3) + 1) ≤ n^(n^s) := calc
    _ ≤ 2^(n^s) * 2^(n^s) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
      ((spare hn).trans (Nat.pow_le_pow_right (by decide) ge))
    _ = (2*2)^(n^s) := (Nat.mul_pow _ _ _).symm
    _ ≤ n^(n^s) := Nat.pow_le_pow_left (by omega) _
  exact (Nat.not_succ_le_self _) ((show n^(n^s)+1 ≤ n^(n^s)+3 by omega).trans (size.trans upper))

/-- One unconditional joint statement for the literal program. -/
theorem hydra (hn : 5 ≤ n) :
    ∃ s, Run n 2 (start n) s ∧
      Beta.HasAnswer (.app (Beta.linear 2) (Beta.C n)) (n^(n^s)) ∧
      (∀ x, 2 ≤ x → x ≤ n^n → iter (tower (n-4)).F (calls n) x ≤ n^s) ∧
      (nextRow (n-4)).F (calls n-1) ≤ n^s ∧
      (6 ≤ n → (nextRow (n-4)).F (calls n-2) < s) ∧
      ∀ {u l}, Beta.Path (.app (Beta.linear 2) (Beta.C n)) u l → Beta.Normal u →
        n^s < l := by
  obtain ⟨s,r⟩ := Two.observed n (T.atom n)
  have run : Run n 2 (start n) s := r
  exact ⟨s,run,run.linear_answer (by omega),fun _ => linear hn (.inl rfl) run,
    successor hn run,fun h => counter h run,paths hn run⟩

theorem shift_four {t : ℕ} (ht : 2 ≤ t) :
    ∃ p, Results.FunctionBound (Beta.linear 2) 61 (t+4) p t := by
  obtain ⟨s,_,h,_⟩ := Church.Dynamic.hydra61 (n:=t+4) (by omega)
  rw [Nat.add_sub_cancel] at h
  exact ⟨_,h⟩

end Bridge.Dynamic
