import Bridge.Control
import Church.Records

/-! Compare the actual hydra outputs at different clocks. The upper-side
certificate is explicit, so no unformalized rank lemma becomes an axiom. -/
namespace Bridge.Control
open Church Church.Buchholz Church.Beta Church.Beta.T
local infixl:70 " ⬝ " => Church.Beta.T.app

/-- 65 bits, with the extra m placed beside the first m. -/
def powerClock := lam (copies (var 0 ⬝ var 0 ⬝ H 2) 4 (var 0))

theorem source : Closed powerClock ∧ bits powerClock = 65 := by
  constructor
  · simp [Closed, powerClock, Beta.copies, Scoped, H]
  · decide

theorem power_literal : encode powerClock =
    "00010101010101101000000000010101010110111101111011101101010101010".toList.map (fun b => b == '1') := by decide

theorem power_launch (n : ℕ) :
    Red (powerClock ⬝ C n) (launch 2 (n^n) n) := by
  unfold powerClock
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left (C_iter n (C n) (H 2)) 4 _).trans ?_
  exact (((iter_C_pow n n (H 2) (C n)).left _).left _).left _

theorem answer_power {n k : ℕ} (hn : 0 < n) (run : Run n 2 (start (n^n)) k) :
    HasAnswer (powerClock ⬝ C n) (n^(n^k)) :=
  readout ((power_launch n).trans (run.answer hn).1)

private theorem launch_zero : Red (launch 2 (0^0) 0) ident := by
  refine (X_step 2 0 0 _ _ _).trans ?_
  exact ((((zero_app (C 0)).left _).left _).left _ |>.left _).trans
    ((((ident_app (C 0)).left _).left _ |>.left _).trans (zero_launch 2))

theorem power_zero : Red (powerClock ⬝ C 0) ident :=
  (power_launch 0).trans launch_zero

theorem power_strict_source : Closed (extra powerClock) ∧ bits (extra powerClock) = 69 := by
  constructor
  · simp [Closed, powerClock, extra, Beta.copies, Scoped, H]
  · decide

private theorem extra_launch (n : ℕ) :
    Red (extra powerClock ⬝ C n) (launch 2 (n^n) n ⬝ C n) := by
  unfold powerClock extra
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine ((copies_left (C_iter n (C n) (H 2)) 4 _).left _).trans ?_
  exact ((((iter_C_pow n n (H 2) (C n)).left _).left _).left _).left _

theorem power_strict (n : ℕ) : ∃ p, HasAnswer (extra powerClock ⬝ C n) p := by
  cases n with
  | zero =>
    exact ⟨0,readout ((extra_launch 0).trans ((launch_zero.left _).trans (ident_app _)))⟩
  | succ n =>
    obtain ⟨k,r⟩ := Two.observed (n+1) (T.atom ((n+1)^(n+1)))
    have p := (r.answer (by omega)).1
    have pos : 0 < (n+1)^((n+1)^k) := Nat.pow_pos (by omega)
    obtain ⟨j,e⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
    rw [e] at p
    exact ⟨_,readout ((extra_launch (n+1)).trans (final_arg p))⟩

private theorem plenty {n : ℕ} (hn : 7 ≤ n) : K (n*n) + 5 ≤ n^n := by
  have b : 49 ≤ n*n := Nat.mul_le_mul hn hn
  have h := Nat.mul_le_mul_left ((n*n)*(n*n)) b
  have l := Nat.mul_le_mul_left (n*n) b
  have p := Nat.pow_le_pow_right (n:=n) (by omega) (by omega : 6 ≤ n)
  rw [show 6 = (2+2)+2 from rfl, Nat.pow_add, Nat.pow_add, Nat.pow_two] at p
  unfold K
  rw [Nat.mul_add, Nat.mul_assoc 10 (n*n) (n*n), Nat.mul_one]
  omega

theorem beat_at {n i : ℕ} (hn : 7 ≤ n) (lo : 2 ≤ i) (hi : i+5 ≤ n^n) :
    ∃ p, HasAnswer (powerClock ⬝ C n) p ∧ CountableOT.endpoint i < p := by
  obtain ⟨k,r⟩ := Two.observed n (T.atom (n^n))
  have pay : n^n ≤ budget n :=
    Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by omega) _)))
  have st := launch_two (n:=n) (l:=n^n-4) (i:=i) (k:=i+3)
    (by omega) (by omega) (by omega) (by omega)
  rw [show n^n-4+4 = n^n by omega] at st
  exact ⟨_,answer_power (by omega) r,
    (Church.Finite.lower (by omega) (.inl rfl) (by omega) r st lo (by omega)).2⟩

theorem beyond_upper {n : ℕ} (hn : 7 ≤ n) :
    ∃ p, HasAnswer (powerClock ⬝ C n) p ∧ CountableOT.endpoint (K (n*n)) < p :=
  beat_at hn (by unfold K; omega) (plenty hn)

/-- One power-clock output beats the whole prefix of all three programs,
given the rank certificates of report 359. -/
theorem compare_clocks {n : ℕ} (hn : 7 ≤ n) :
    ∃ p, HasAnswer (powerClock ⬝ C n) p ∧ ∀ t, 1 ≤ t → t ≤ n →
      ∀ {a : CountableOT} {k m : ℕ}, Chain t a 11 k →
      a.val < (Readout.tower (K (n*n))).val → m ≤ k →
      (Run t 2 (start t) m →
        HasAnswer (linear 2 ⬝ C t) (t^(t^m)) ∧ t^(t^m) < p ∧
        HasAnswer (extra (linear 2) ⬝ C t) (t^(t^(t^m))) ∧ t^(t^(t^m)) < p) ∧
      (Run t 2 (start (t^2)) m →
        HasAnswer (square 2 ⬝ C t) (t^(t^(t^m))) ∧ t^(t^(t^m)) < p) := by
  obtain ⟨p,h,b⟩ := beyond_upper hn
  refine ⟨p,h,?_⟩
  intro t ht tn a k m c top mk
  have d := Nat.mul_le_mul_left n hn
  have lh : 7 ≤ n*n := by omega
  have small := ceiling_prefix lh ht (by omega) c top m mk
  have big : t^(t^(t^m)) < CountableOT.endpoint (K (n*n)) :=
    ceiling_towers lh ht (by omega) c top m mk 3
      (by have := Nat.mul_le_mul_right (n*n+1) (show 70 ≤ 10*(n*n) by omega); unfold K; omega)
  exact ⟨fun r => ⟨r.linear_answer ht,small.trans b,r.extra_answer ht,big.trans b⟩,
    fun r => ⟨r.square_answer ht,big.trans b⟩⟩

theorem square_at {n i : ℕ} (hn : 7 ≤ n) (lo : 2 ≤ i) (hi : i+5 ≤ n^2) :
    ∃ p, HasAnswer (square 2 ⬝ C n) p ∧ CountableOT.endpoint i < p := by
  obtain ⟨k,r⟩ := Two.observed n (T.atom (n^2))
  have small : n^2 ≤ n^n := Nat.pow_le_pow_right (by omega) (by omega)
  have pay : n^n ≤ budget n :=
    Nat.pow_le_pow_right (by omega) (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_left (by omega) _)))
  have st := launch_two (n:=n) (l:=n^2-4) (i:=i) (k:=i+3)
    (by omega) (by omega) (by omega) (by omega)
  rw [show n^2-4+4 = n^2 by omega] at st
  have b := (Church.Finite.lower (by omega) (.inl rfl) (by omega) r st lo (by omega)).2
  exact ⟨_,r.square_answer (by omega),b.trans (Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (by omega) _))⟩

/-- At eleven the quadratic clock beats the entire prefix of the two
linear programs. The physical tree assignment remains a hypothesis. -/
theorem square_vs_linear {n : ℕ} (hn : 11 ≤ n) :
    ∃ p, HasAnswer (square 2 ⬝ C n) p ∧ ∀ t, 1 ≤ t → t ≤ n →
      ∀ {a : CountableOT} {k m : ℕ}, Chain (2*t) a (5*t+1) k →
      cost a.val + 1 ≤ L n → a.val < (Readout.tower (L n)).val →
      m ≤ k → Run t 2 (start t) m →
      HasAnswer (linear 2 ⬝ C t) (t^(t^m)) ∧ t^(t^m) < p ∧
      HasAnswer (extra (linear 2) ⬝ C t) (t^(t^(t^m))) ∧ t^(t^(t^m)) < p := by
  have fits : L n + 5 ≤ n^2 := by
    have := Nat.mul_le_mul_right n hn
    rw [Nat.pow_two]
    unfold L
    omega
  obtain ⟨p,h,b⟩ := square_at (by omega : 7 ≤ n) (by unfold L; omega : 2 ≤ L n) fits
  refine ⟨p,h,?_⟩
  intro t ht tn a k m c cheap top mk r
  have z := linear_prefix (by omega : 7 ≤ n) ht le_rfl tn c cheap top m mk
  exact ⟨r.linear_answer ht,z.1.trans b,r.extra_answer ht,z.2.trans b⟩

end Bridge.Control
