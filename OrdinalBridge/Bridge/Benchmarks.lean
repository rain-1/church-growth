import Bridge.Approach
import Bridge.Collapse
import Bridge.Meaning
import Church.Records

/-! The ordinal labels of the exact rows used in Church.Records.
Numerical inequalities here use the project's own fundamental sequences. -/
noncomputable section
namespace Bridge
open Church

/-- The Bachmann–Howard ordinal in the one-uncountable-ordinal convention.
The collapse is the concrete least omitted ordinal of the Buchholz hull. -/
def BH : O := ψ (some 0) (E 0)

/-- Semantic value of the row index used by the numerical bound.
The source convention repeats row 1 at 0. -/
def B (n : ℕ) : O := concrete.value (Readout.tower n).val

theorem B_eq {n : ℕ} (hn : 1 ≤ n) : B n = ψ (some 0) (Ω n) := by
  unfold B Readout.tower
  rw [System.value_diagonal, Nat.sub_add_cancel hn]
  change ψ (some 0) (ψ (some n) 0) = _
  rw [ψ_zero]
  rfl

theorem B_strict {i j : ℕ} (hi : 1 ≤ i) (h : i < j) : B i < B j := by
  apply concrete.value_lt (Buchholz.diagonal_ot (i-1)) (Buchholz.diagonal_ot (j-1))
  exact Buchholz.Less.arg (Buchholz.Less.index (by omega))

theorem level (k : ℕ) :
    B (k+2) = ψ (some 0) (Ordinal.epsilon (Ω (k+1) + 1)) := by
  rw [B_eq (by omega), ← E_eq_epsilon]
  exact collapse_level k (Nat.zero_le _)

theorem level_iSup (k : ℕ) :
    B (k+2) = ⨆ n, ψ (some 0) (address k n) := by
  rw [level, ← E_eq_epsilon, psi_address_iSup]

theorem B_two : B 2 = BH := by
  unfold BH
  rw [E_eq_epsilon]
  exact level 0

theorem BH_lt_B {i : ℕ} (h : 3 ≤ i) : BH < B i :=
  B_two ▸ B_strict (by decide : 1 ≤ 2) (show 2 < i from h)

theorem BH_strict : StrictMono (fun n => ψ (some 0) (address 0 n)) :=
  psi_address_strict 0

theorem BH_iSup : BH = ⨆ n, ψ (some 0) (address 0 n) :=
  psi_address_iSup 0

/-! Each launch can be retargeted to a smaller row **on the same run**.
This gives simultaneous numerical bounds even at the original input n.
Ordinal comparison alone would give no such pointwise implication. -/

variable {n i k : ℕ}

def BeatsThrough (p x i : ℕ) : Prop :=
  ∀ j, 2 ≤ j → j ≤ i → (Readout.tower j).F x < p

private theorem amp (hn : 2 ≤ n) (m : ℕ) : m < n^m :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn m)

private theorem through {c h : ℕ} (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (r : Run n c (start h) k)
    (launch : ∀ j, 2 ≤ j → j ≤ i → Steps n c (start h) (observed n j)) :
    BeatsThrough (n^(n^k)) n i := by
  intro j hj hi
  exact (Church.Finite.lower hn hc (by omega : 1 ≤ j) r (launch j hj hi)
    hn (amp hn n).le).2

private theorem linearTwo (hn : 7 ≤ n) (r : Run n 2 (start n) k) :
    BeatsThrough (n^(n^k)) n (n-5) := by
  apply through (by omega) (.inl rfl) r
  intro j _ hj
  have h := launch_two (l:=n-4) (i:=j) (k:=n) (n:=n) (by omega)
    (by omega) (by have := nPlus (n:=n) (by omega); omega) (by omega)
  rwa [show n-4+4 = n by omega] at h

theorem above61 (hn : 8 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.linear 2) 61 n p (n-5) ∧
      BH < B (n-5) ∧ BeatsThrough p n (n-5) := by
  obtain ⟨k,r⟩ := Two.observed n (T.atom n)
  exact ⟨_, Church.Finite.bound61 (by omega) r, BH_lt_B (by omega), linearTwo (by omega) r⟩

theorem above65 (hn : 8 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.extra (Beta.linear 2)) 65 n p (n-5) ∧
      BH < B (n-5) ∧ BeatsThrough p n (n-5) := by
  obtain ⟨k,r⟩ := Two.observed n (T.atom n)
  exact ⟨_, Church.Finite.bound65 (by omega) r, BH_lt_B (by omega),
    fun j hj hi => Nat.lt_trans (linearTwo (by omega) r j hj hi) (amp (by omega) _)⟩

theorem above68 (hn : 7 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.linear 3) 68 n p (n-4) ∧
      BH < B (n-4) ∧ BeatsThrough p n (n-4) := by
  obtain ⟨k,r⟩ := Three.observed (n:=n) (by omega) (T.atom n)
  refine ⟨_, Church.Finite.bound68 (by omega) r, BH_lt_B (by omega),
    through (by omega) (.inr rfl) r ?_⟩
  intro j _ hj
  have h := launch_three (l:=n-3) (i:=j) (k:=n) (n:=n) (by omega)
    (by omega) (by have := nPlus (n:=n) (by omega); omega) (by omega)
  rwa [show n-3+3 = n by omega] at h

theorem above69 (hn : 3 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.square 2) 69 n p n ∧
      BH < B n ∧ BeatsThrough p n n := by
  obtain ⟨k,r⟩ := Two.observed n (T.atom (n^2))
  refine ⟨_, Church.Finite.bound69 hn r, BH_lt_B hn, ?_⟩
  have lower : BeatsThrough (n^(n^k)) n n := by
    apply through (by omega) (.inl rfl) r
    intro j _ hj
    have hl := Nat.mul_le_mul_right n hn
    have p := Nat.pow_le_pow_right (n:=n) (by omega) (show 2 ≤ n ^ n by
      have := Nat.pow_le_pow_right (n:=n) (by omega) (show 1 ≤ n by omega)
      simp at this
      omega)
    simp [Nat.pow_succ] at p
    have h := launch_two (l:=n*n-4) (i:=j) (k:=n+3) (n:=n) (by omega)
      (by omega) (by unfold budget; omega) (by omega)
    rwa [show n*n-4+4 = n^2 by rw [Nat.pow_two]; omega] at h
  exact fun j hj hi => Nat.lt_trans (lower j hj hi) (amp (by omega) _)

/-- A direct numerical comparison with the row of ordinal value BH,
including the threshold input at which the launched row is exactly B₂. -/
theorem beats_BH61 (hn : 7 ≤ n) :
    ∃ p, Results.FunctionBound (Beta.linear 2) 61 n p (n-5) ∧
      (Readout.tower 2).F n < p := by
  obtain ⟨k,r⟩ := Two.observed n (T.atom n)
  exact ⟨_, Church.Finite.bound61 hn r, linearTwo hn r 2 le_rfl (by omega)⟩

theorem above87 :
    ∃ p, Results.ClosedBound (Beta.candidate 2) 87 p 11 ∧
      BH < B 11 ∧ ∀ j, 2 ≤ j → j ≤ 11 → Results.ClosedBound (Beta.candidate 2) 87 p j := by
  obtain ⟨k,r⟩ := Two.observed 2 (T.atom 16)
  refine ⟨_, Church.Finite.bound87 r, BH_lt_B (by decide), ?_⟩
  intro j hj hi
  have h := launch_two (n:=2) (l:=12) (i:=j) (k:=14)
    (by decide) (by omega) (by decide) (by omega)
  have f := Church.Finite.closed (.inl rfl) hj (by omega) r h
  exact ⟨Beta.candidate_closed _, Beta.source_sizes.2.2.2.2.1, r.candidate_answer, f.1, f.2⟩

theorem above94 :
    ∃ p, Results.ClosedBound (Beta.candidate 3) 94 p 12 ∧
      BH < B 12 ∧ ∀ j, 2 ≤ j → j ≤ 12 → Results.ClosedBound (Beta.candidate 3) 94 p j := by
  obtain ⟨k,r⟩ := Three.observed (n:=2) (by decide) (T.atom 16)
  refine ⟨_, Church.Finite.bound94 r, BH_lt_B (by decide), ?_⟩
  intro j hj hi
  have h := launch_three (n:=2) (l:=13) (i:=j) (k:=12)
    (by decide) (by omega) (by decide) (by omega)
  have f := Church.Finite.closed (.inr rfl) hj (by omega) r h
  exact ⟨Beta.candidate_closed _, Beta.source_sizes.2.2.2.2.2, r.candidate_answer, f.1, f.2⟩

theorem bb_both :
    ∀ j, 2 ≤ j → j ≤ 11 →
      Records.BBLower 87 (Records.target j) ∧ Records.BBLower 94 (Records.target j) := by
  obtain ⟨_, _, _, a⟩ := above87
  obtain ⟨_, _, _, b⟩ := above94
  exact fun j hj hi => ⟨Records.witness (a j hj hi), Records.witness (b j hj (by omega))⟩

end Bridge
