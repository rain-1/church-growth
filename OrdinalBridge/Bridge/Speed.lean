import Bridge.Peano
import Bridge.Length

/-! Any full normalization, with any redex order, takes more than t^k
ordinary contractions, where k is the count of saved heads in the raw run. -/
namespace Bridge.Peano
open Church Church.Buchholz

variable {n t k l : ℕ} {u : Beta.T}

private theorem spare (ht : 7 ≤ t) : max 16 (t+3) + 1 ≤ 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih => rw [Nat.pow_succ]; omega

theorem length_gt (ht : 7 ≤ t) (r : Run t 2 (start t) k)
    (path : Beta.Path (.app (Beta.linear 2) (Beta.C t)) u l) (normal : Beta.Normal u) :
    t^k < l := by
  have pos : 0 < k := lt_of_le_of_lt (Nat.zero_le _)
    (saves ht r 3 le_rfl (by
      have := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega : 2 ≤ t) t)
      omega))
  have ge : t ≤ t^k := by
    simpa using Nat.pow_le_pow_right (n:=t) (by omega) (show 1 ≤ k from pos)
  have size := path.bound61 normal (Church.Finite.bound61 ht r).answer.1
  by_contra! h
  have upper : 2^l * (max 16 (t+3) + 1) ≤ t^(t^k) := calc
    _ ≤ 2^(t^k) * 2^(t^k) := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h)
      ((spare ht).trans (Nat.pow_le_pow_right (by decide) ge))
    _ = (2*2)^(t^k) := (Nat.mul_pow _ _ _).symm
    _ ≤ t^(t^k) := Nat.pow_le_pow_left (by omega) _
  exact (Nat.not_succ_le_self _) ((show t^(t^k)+1 ≤ t^(t^k)+3 by omega).trans (size.trans upper))

theorem slow (a : CountableOT) (ha : Plain a.val)
    (hn : max 7 (cost a.val) ≤ n) (nt : n ≤ t)
    (path : Beta.Path (.app (Beta.linear 2) (Beta.C t)) u l) (normal : Beta.Normal u) :
    BW a n < l := by
  obtain ⟨k,r⟩ := Two.observed t (T.atom t)
  have saved := saves_BW a ha (by omega) r (by omega : 2 ≤ n) (by omega) nt
  have inc : k < t^k := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) _)
  exact (show BW a n < k by omega).trans (inc.trans (length_gt (by omega) r path normal))

/-- No function eventually bounded by a fixed standard row can select
even one successful length on an arbitrary input t ≥ n for each n. -/
theorem no_selector (g : ℕ → ℕ)
    (bounded : ∃ a : CountableOT, Plain a.val ∧ ∃ N, ∀ n ≥ N, g n ≤ BW a n) :
    ¬ ∀ n, ∃ t ≥ n, ∃ u,
      Beta.Path (.app (Beta.linear 2) (Beta.C t)) u (g n) ∧ Beta.Normal u := by
  obtain ⟨a,ha,N,h⟩ := bounded
  intro choose
  let m := max N (max 7 (cost a.val))
  obtain ⟨t,mt,_,path,norm⟩ := choose m
  exact (slow a ha (le_max_right _ _) mt path norm).not_ge (h m (le_max_left _ _))

end Bridge.Peano
