import Church.Evaluation

/-!
The fully numerical shadow of a raw application cannot decrease during
evaluation. Its value before the first move pays for all waiting children.
-/
namespace Church
open T

/-- All labels are valued as the zero label, giving the exponent of n in
the index obtained by replacing every atom by the numeral for n. -/
def weight (n : Nat) : T → Nat
  | atom _ => 1
  | app a b => weight n b * n^(weight n a)

variable {a b y : T} {n c j k m : Nat}

theorem weight_pos (hn : 2 ≤ n) (t : T) : 0 < weight n t := by
  induction t with
  | atom => exact Nat.zero_lt_one
  | app f x _ ix => exact Nat.mul_pos ix (Nat.pow_pos (by omega : 0 < n))

theorem width_lt_weight (hn : 2 ≤ n) (t : T) : width t < weight n t := by
  induction t with
  | atom => exact Nat.zero_lt_one
  | app f x _ ix =>
    have h : n ≤ n^(weight n f) := by
      simpa using Nat.pow_le_pow_right (n := n) (by omega) (weight_pos hn f)
    have p := Nat.mul_le_mul_left (weight n x) (Nat.le_trans hn h)
    rw [width, weight]
    omega

theorem weight_rep (n m : Nat) (a b : T) :
    weight n (rep a m b) = weight n b * n^(weight n a * m) := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep, weight, ih, Nat.mul_succ, Nat.pow_add, Nat.mul_assoc]

theorem weight_plug (hn : 2 ≤ n) (h : weight n a ≤ weight n b) (xs : List T) :
    weight n (plug a xs) ≤ weight n (plug b xs) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih =>
    exact ih (a := app a x) (b := app b x)
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) h))

theorem Run.weight_le (r : Run n c a k) (hn : 2 ≤ n) : weight n a ≤ n^k := by
  induction r with
  | done => exact Nat.le_refl _
  | save r ih =>
    rw [weight, weight, Nat.pow_one, Nat.pow_succ]
    exact Nat.mul_le_mul_right _ ih
  | zero a b xs r ih =>
    apply Nat.le_trans _ ih
    apply weight_plug hn
    simp [weight, weight_rep]
  | pos j a b y xs r ih =>
    apply Nat.le_trans _ ih
    change weight n (plug (atom (j+1)) (a :: b :: y :: xs)) ≤
      weight n (plug (grow y j c) (a :: b :: y :: xs))
    apply weight_plug hn
    exact weight_pos hn _

private theorem pow_plus (hn : 2 ≤ n) (a b : Nat) :
    n^a + b ≤ n^(a+b) := by
  induction b with
  | zero => exact Nat.le_refl _
  | succ b ih =>
    rw [← Nat.add_assoc a b 1, Nat.pow_succ]
    have h := Nat.mul_le_mul_left (n^(a+b)) hn
    have hu : 0 < n^(a+b) := Nat.pow_pos (by omega)
    omega

/-- The extra contribution of every child survives even if its own label
and those of all its descendants are ignored. -/
theorem Run.budget_add (r : Run n c (observe y) k) (hn : 2 ≤ n) :
    n^n + width y ≤ k := by
  have est := r.weight_le hn
  simp [observe, triple, weight] at est
  have wy := width_lt_weight hn y
  have p := pow_plus hn 1 (width y)
  rw [Nat.pow_one, Nat.add_comm 1] at p
  have h : n + width y ≤ n^(weight n y) :=
    Nat.le_trans p (Nat.pow_le_pow_right (by omega) wy)
  have both : n^n + width y ≤ n^(n^(weight n y)) :=
    Nat.le_trans (pow_plus hn _ _) (Nat.pow_le_pow_right (by omega) h)
  apply Nat.le_trans both
  by_cases h' : n^(n^(weight n y)) ≤ k
  · exact h'
  have strict := Nat.pow_lt_pow_right hn (Nat.lt_of_not_ge h')
  omega

theorem Run.budget (r : Run n c (observe y) k) (hn : 2 ≤ n) :
    max (n^n) (width y) ≤ k := by
  have := r.budget_add hn
  omega

end Church
