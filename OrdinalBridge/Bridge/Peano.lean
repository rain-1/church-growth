import Bridge.Shift
import Bridge.Control
import Bridge.Beyond

/-! The 61-bit program beats a whole rectangle of Buchholz–Wainer
requests. The proof already applies to the counter of saved heads, before
the two exponentiations that read out the Church numeral. -/
namespace Bridge.Peano
open Church Church.Buchholz Church.Buchholz.Term

/-- After an arbitrary first request, t doublings more than suffice
to multiply it by t. A last exponential absorbs the readout base. -/
private theorem escape {t i x k : ℕ} (ht : 7 ≤ t) (hx : 3 ≤ x)
    (bound : Readout.iter (Readout.tower i).F (t^t) x ≤ t^k) :
    (Readout.tower i).F x < k := by
  let f := (Readout.tower i).F
  let r := fun j => Readout.iter f j x
  have weak (j : ℕ) : x ≤ r j :=
    Readout.iter_ge (Readout.tower_doubles i).advances (by omega) _
  have dbl (j : ℕ) : 2 * r j ≤ r (j+1) :=
    Readout.tower_doubles i (r j) (by have := weak j; omega)
  have amplify (j : ℕ) : (j+1) * f x ≤ r (j+1) := by
    induction j with
    | zero => rw [Nat.zero_add,one_mul]; exact le_rfl
    | succ j ih =>
      have big := dbl (j+1)
      have sub : f x ≤ (j+1)*f x := Nat.le_mul_of_pos_left _ (Nat.succ_pos j)
      rw [Nat.succ_mul]
      omega
  have fits : t+2 ≤ t^t := by
    have low := Nat.pow_le_pow_right (n:=t) (by omega) (show 2 ≤ t by omega)
    have mul := Nat.mul_le_mul_right t (show 2 ≤ t by omega)
    rw [Nat.pow_two] at low
    omega
  have asc : Monotone r := monotone_nat_of_le_succ (fun j => by have := dbl j; omega)
  have high : 2 ^ r (t+1) ≤ r (t+2) :=
    Control.exp_tower i _ (by have := weak (t+1); omega)
  have power : t ^ (f x) < 2 ^ r (t+1) := by
    apply lt_of_lt_of_le (Nat.pow_lt_pow_left Nat.lt_two_pow_self
      (show f x ≠ 0 from Nat.ne_of_gt (by
        have := weak 1
        exact lt_of_lt_of_le (by omega : 0 < x) this)))
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (le_trans
      (Nat.mul_le_mul_right _ (Nat.le_succ t)) (amplify t))
  have final : t ^ (f x) < t^k := power.trans_le (high.trans ((asc fits).trans bound))
  exact Nat.lt_of_not_ge (fun bad => final.not_ge (Nat.pow_le_pow_right (by omega) bad))

variable {n t k : ℕ}

/-- The bound on a saved-head count holds across the entire request range. -/
theorem saves (ht : 7 ≤ t) (r : Run t 2 (start t) k)
    (x : ℕ) (hx : 3 ≤ x) (pay : x ≤ t^t) :
    (Readout.tower (t-5)).F x < k := by
  have hn : 2 ≤ t := by omega
  have bound := (Church.Finite.lower hn (.inl rfl) (by omega : 1 ≤ t-5)
    r (launch61 ht) (by omega : 2 ≤ x) pay).1
  apply escape ht hx
  by_contra! h
  exact bound.not_gt (Nat.pow_lt_pow_right (by omega) h)

theorem saves_BW (a : CountableOT) (ha : Plain a.val)
    (ht : 7 ≤ t) (r : Run t 2 (start t) k)
    (hn : 2 ≤ n) (costOK : cost a.val ≤ n+1) (nt : n ≤ t) :
    BW a n + 1 < k := by
  have low : concrete.value a.val < B 1 := first.symm ▸ (plain_iff _).mp ha
  have lt := low.trans (B_strict le_rfl (show 1 < t-5 by omega))
  have small : a.val < (Readout.tower (t-5)).val :=
    (concrete.value_lt_iff a.property.1 (Readout.tower (t-5)).property.1).mp lt
  have pow : t < t^t := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) _)
  rw [shift]
  exact (F_strict (a:=Readout.tower (t-5)) (d:=a) small (by omega) costOK).trans
    (saves ht r (n+1) (by omega) (by omega))

theorem dominates (a : CountableOT) (ha : Plain a.val)
    (hn : max 7 (cost a.val) ≤ n) (nt : n ≤ t) :
    ∃ p, Results.FunctionBound (Beta.linear 2) 61 t p (t-5) ∧ BW a n < p := by
  obtain ⟨k,r⟩ := Two.observed t (T.atom t)
  have s := saves_BW a ha (by omega) r (by omega : 2 ≤ n) (by omega) nt
  have amp (b : ℕ) : b < t^b :=
    Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left (by omega) _)
  exact ⟨_, Church.Finite.bound61 (by omega) r, (show BW a n < k by omega).trans
    ((amp k).trans (amp _))⟩

/-- All ordinals in the classical PA range have a plain representative
whose Buchholz–Wainer row is beaten on every sufficiently late input. -/
theorem below_epsilon {x : O} (h : x < Ordinal.epsilon 0) :
    ∃ a : CountableOT, concrete.value a.val = x ∧ Plain a.val ∧
      ∀ n ≥ max 7 (cost a.val), ∀ t ≥ n,
        ∃ p, Results.FunctionBound (Beta.linear 2) 61 t p (t-5) ∧ BW a n < p := by
  have u := h.trans (first.symm.trans_lt (B_below 1))
  obtain ⟨a,e⟩ := notationIso.surjective ⟨x,u⟩
  have w : concrete.value a.val = x := congrArg Subtype.val e
  have p := (plain_iff _).mpr (w.trans_lt h)
  exact ⟨a,w,p,fun _ hn _ ht => dominates a p hn ht⟩

end Bridge.Peano
