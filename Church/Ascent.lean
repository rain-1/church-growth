import Church.Melo

/-! A two-bit saving at every depth from three on. See reports 456 and 458. -/
namespace Church.Beta.Ascent
open T Melo
local infixl:70 " ⬝ " => T.app
local notation "M" => C 2
local notation "R" => tick 0

def inner (r : Nat) := lam (iter (var 0) r R)
def short (r : Nat) := lam (var 0 ⬝ var 0) ⬝ inner r
def long (r : Nat) := lam (iter (var 0) r (var 0 ⬝ var 0) ⬝ var 0) ⬝ R
def W (j : Nat) := iter R j R
def score (j r : Nat) := times (layer 0 j) r 2

variable {i j r n : Nat}

theorem source (r : Nat) :
    Closed (short r) ∧ bits (short r) = 41+4*r ∧
    Closed (long r) ∧ bits (long r) = 43+4*r := by
  have scope (v : T) (h : Scoped 1 v) : Scoped 1 (iter (var 0) r v) := by
    induction r with
    | zero => exact h
    | succ r ih => exact ⟨Nat.zero_lt_succ _,ih⟩
  have sz (v : T) : (encode (iter (var 0) r v)).length = 4*r+bits v := by
    clear scope
    induction r with
    | zero => simp [iter,bits]
    | succ r ih => simp [iter,encode,ih]; omega
  have a : Scoped 1 R := by simp [tick,Scoped,C,iter]
  have b : Closed R := by simp [Closed,tick,Scoped,C,iter]
  have e : (encode R).length = 29 := rfl
  refine ⟨⟨by simp [Scoped],scope _ a⟩,?_,⟨⟨scope _ (by simp [Scoped]),Nat.zero_lt_succ _⟩,b⟩,?_⟩
  · simp [short,inner,bits,encode,sz]; omega
  · simp [long,bits,encode,sz,e]; omega

private theorem seed (i : Nat) : Red (W (i+1) ⬝ R) (W (i+1) ⬝ M) :=
  tick_step 0 (W i) R

private theorem high (j : Nat) : W (j+2) = level 0 j :=
  iter_add R (j+1) 1 R

theorem long_run (j : Nat) : HasAnswer (long (j+2)) (score j 2) := by
  apply readout
  refine (Red.beta _ _).trans ?_
  simp [sub]
  change Red (level 0 (j+1) ⬝ R) _
  rw [← high]
  apply (seed _).trans
  rw [high]
  have z := (levels 0 (j+1) _ two).1
  simpa only [layer, count, Nat.pow_one,score] using z

private theorem call (r : Nat) (v : T) : Red (inner r ⬝ v) (iter v r R) := by
  apply (Red.beta _ _).trans
  simp [sub,tick,Red.refl]

private theorem at_level (j : Nat) (hr : 1 ≤ r) :
    Red (inner r ⬝ W (j+2)) (C (score j r)) := by
  cases r with
  | zero => omega
  | succ r =>
    apply (call _ _).trans
    rw [iter_add _ r 1]
    apply (iter_congr _ _ (seed _)).trans
    rw [high]
    have z := (several (levels 0 j) (r+1)).1
    rw [iter_add _ r 1] at z
    exact z

theorem enter (j : Nat) : Red (short (j+2))
    (iter (inner (j+2)) j (C (score j (j+2)))) := by
  refine (Red.beta _ _).trans ?_
  simp only [sub,shift_zero]
  apply (call _ _).trans
  rw [iter_add _ j 2]
  apply iter_congr
  exact (Red.right _ (call _ R)).trans (at_level j (by omega))

private theorem linear (x : Nat) : count 0 x = x := Nat.pow_one _

private theorem fast (j : Nat) : Advances (layer 0 j) := by
  induction j with
  | zero =>
    intro x hx
    have many (n : Nat) : 2+3*n ≤ times (diag 0) n 2 := by
      induction n with
      | zero => exact Nat.le_refl _
      | succ n ih =>
        let y := times (diag 0) n 2
        have h : 2 ≤ y := by unfold y; omega
        have lo : y+4 < 2^(y+4) := Nat.lt_two_pow_self
        have hi : 2^(y+4) ≤ diag 0 y := exp_bound 0 h
        change _ ≤ diag 0 y
        unfold y at *
        omega
    simp only [layer, turn, linear]
    have := many (x/2)
    omega
  | succ j ih =>
    intro x _
    simp only [layer,linear]
    have := pay ih (by decide : 2 ≤ 2) x
    omega

theorem floor (j : Nat) : j+2 ≤ layer 0 j 2 := by
  induction j with
  | zero => have := fast 0 2 (by decide); omega
  | succ j ih =>
    simp only [layer,linear]
    change _ ≤ layer 0 j (layer 0 j 2)
    have := fast j _ (by omega : 2 ≤ layer 0 j 2)
    omega

private theorem score_ge (j : Nat) (hr : 1 ≤ r) : j+2 ≤ score j r := by
  have h := more (fast j) (by decide : 2 ≤ 2) hr
  change layer 0 j 2 + _ ≤ score j r at h
  have := floor j
  omega

/-- After one more call the result is a composition. The next call
turns it into a level. The third call produces a fresh numeral. -/
theorem one (hr : 1 ≤ r) (n : Nat) :
    Red (inner r ⬝ C n) (lam (iter R (n^r) (var 0))) := by
  cases r with
  | zero => omega
  | succ r =>
    apply (call _ _).trans
    rw [iter]
    apply (C_one_arg _ _).trans
    have fixed : shift 1 0 R = R := by simp [tick,shift]
    rw [shift_iter,shift_C,fixed,Nat.pow_succ]
    exact .under (iter_mul (iter_C_pow n r R) n _)

theorem twice (r n : Nat) :
    Red (iter (inner r) 2 (C n)) (W (n^r*r)) := by
  apply (Red.right _ (call _ _)).trans
  apply (call _ _).trans
  exact iter_mul (iter_C_pow n r R) r R

theorem cycle (hn : 2 ≤ n) (hr : 2 ≤ r) :
    ∃ m, Red (iter (inner r) 3 (C n)) (C m) ∧ n ≤ m := by
  have a : n ≤ n^r := Nat.le_self_pow (by omega) _
  have b : n ≤ n^r*r := Nat.le_trans a (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n^r*r)
  rw [Nat.add_comm] at e
  have u := twice r n
  rw [e] at u
  exact ⟨_,(Red.right _ u).trans (at_level j (by omega)), Nat.le_trans
    (by omega : n ≤ j+2) (score_ge j (by omega))⟩

/-- The extra bit per layer in the variable case comes from the
increasing de Bruijn index. With a closed base there is no such cost. -/
def Done (t : T) (d k : Nat) :=
  ∃ u, Red t u ∧ Scoped d u ∧ Normal u ∧ bits u = k

private theorem fixed : shift 1 0 R = R := by simp [tick,shift]

private theorem wrap {d k : Nat} {t : T} (h : Done (shift 1 0 t) (d+1) k) :
    Done (R ⬝ t) d (24+k) := by
  obtain ⟨u,red,sc,norm,size⟩ := h
  refine ⟨lam (var 0 ⬝ u ⬝ M),?_,?_,?_,?_⟩
  · apply (Red.beta _ _).trans
    simp [sub]
    exact .under ((Red.right _ red).left _)
  · have m : Scoped (d+1) M := by simp [Scoped,C,iter]
    exact ⟨⟨Nat.zero_lt_succ _,sc⟩,m⟩
  · exact ⟨⟨trivial,norm⟩,numeral_normal 2⟩
  · have m : (encode M).length = 16 := rfl
    unfold bits at size
    simp [bits,encode,m,size]
    omega

private theorem layers (k d : Nat) :
    Done (iter R k (var d)) (d+1) (25*k+d+2) := by
  induction k generalizing d with
  | zero =>
    exact ⟨_,.refl _,Nat.lt_succ_self d,trivial, by simp [bits,iter,encode]⟩
  | succ k ih =>
    rw [iter,show 25*(k+1)+d+2 = 24+(25*k+(d+1)+2) by omega]
    apply wrap
    simp only [shift_iter,fixed,shift]
    exact ih _

theorem level_size (k d : Nat) : Done (W k) d (24*k+29) := by
  induction k generalizing d with
  | zero =>
    exact ⟨R,.refl _,by simp [tick,Scoped,iter,C],by simp [tick,Normal,iter,C],rfl⟩
  | succ k ih =>
    rw [show 24*(k+1)+29 = 24+(24*k+29) by omega]
    change Done (R ⬝ W k) _ _
    apply wrap
    rw [W,shift_iter,fixed]
    exact ih _

theorem one_size (hr : 1 ≤ r) (n : Nat) : Done (inner r ⬝ C n) 0 (4+25*n^r) := by
  obtain ⟨u,red,sc,norm,size⟩ := layers (n^r) 0
  refine ⟨lam u,(one hr n).trans (.under red),sc,norm,?_⟩
  unfold bits at *
  simp [encode,size]
  omega

private theorem finish {n : Nat} (hr : 2 ≤ r) (i : Nat) (hn : 2 ≤ n) :
    ∃ k, Done (iter (inner r) i (C n)) 0 k ∧ 5*n+6 ≤ k := by
  have a : n ≤ n^r := Nat.le_self_pow (by omega) _
  match i with
  | 0 => exact ⟨_,⟨_,.refl _,numeral_closed n,numeral_normal n,numeral_bits n⟩,Nat.le_refl _⟩
  | 1 => exact ⟨_,one_size (by omega) n,by omega⟩
  | 2 =>
    have b : n ≤ n^r*r := Nat.le_trans a (Nat.le_mul_of_pos_right _ (by omega))
    obtain ⟨u,red,sc,norm,sz⟩ := level_size (n^r*r) 0
    exact ⟨_,⟨_,(twice r n).trans red,sc,norm,sz⟩,by omega⟩
  | i+3 =>
    obtain ⟨m,step,le⟩ := cycle hn hr
    obtain ⟨k,⟨u,red,sc,norm,sz⟩,ge⟩ := finish (n:=m) hr i (by omega)
    rw [iter_add]
    exact ⟨k,⟨u,(iter_congr _ _ step).trans red,sc,norm,sz⟩,by omega⟩

/-- The extra calls already pay for the comparison before the remaining
phases. One or two leftover calls produce trees instead of numerals. -/
theorem cheaper (r : Nat) (hr : 3 ≤ r) :
    Closed (short r) ∧ Closed (long r) ∧ bits (short r) + 2 = bits (long r) ∧
    ∃ u q, Red (short r) u ∧ Closed u ∧ Normal u ∧ HasAnswer (long r) q ∧
      bits (C q) < bits u := by
  obtain ⟨cl,sz,cl',sz'⟩ := source r
  refine ⟨cl,cl',by omega,?_⟩
  obtain ⟨j,e⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ r)
  rw [Nat.add_comm] at e
  subst r
  have big := score_ge j (by omega : 1 ≤ j+2)
  have diff := more (fast j) (by decide : 2 ≤ 2) (by omega : 2 ≤ j+2)
  change score j 2 + _ ≤ score j (j+2) at diff
  obtain ⟨k,⟨u,red,sc,norm,sz⟩,le⟩ :=
    finish (by omega : 2 ≤ j+2) j (by omega : 2 ≤ score j (j+2))
  refine ⟨u,_,(enter j).trans red,sc,norm,long_run j,?_⟩
  rw [numeral_bits,sz]
  omega

private theorem win (j : Nat) :
    bits (C (score j 2)) < 4+25*(score j 3)^3 := by
  rw [numeral_bits]
  have h := more (fast j) (by decide : 2 ≤ 2) (by decide : 2 ≤ 3)
  change score j 2 + 1 ≤ score j 3 at h
  have p : score j 3 ≤ (score j 3)^3 := Nat.le_self_pow (by decide) _
  omega

theorem review53 :
    Literal (short 3) 53 "01000110100001100110011000000101101100000011100111010" ∧
    Literal (long 3) 55 "0100010110011001100110101000000101101100000011100111010" ∧
    ∃ u, Red (short 3) u ∧ Closed u ∧ Normal u ∧ bits u = 4+25*(score 1 3)^3 ∧
      HasAnswer (long 3) (score 1 2) ∧ bits (C (score 1 2)) < bits u := by
  obtain ⟨a,b,c,d⟩ := source 3
  obtain ⟨u,red,sc,norm,sz⟩ := one_size (by decide : 1 ≤ 3) (score 1 3)
  refine ⟨⟨by decide,a,b⟩,⟨by decide,c,d⟩,u,(enter 1).trans red,sc,norm,sz,long_run 1,?_⟩
  exact Nat.lt_of_lt_of_eq (win 1) sz.symm

private theorem order {i k : Nat} (h : i ≤ k) : score i 2 ≤ score k 2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    have e : layer 0 (k+1) 2 = score k 2 := by simp only [layer,linear,score]
    have big := floor (k+1)
    have h := fast (k+1) _ (by omega : 2 ≤ layer 0 (k+1) 2)
    apply Nat.le_trans ih
    rw [← e]
    exact Nat.le_of_lt h

/-- At five copies and up the short program beats the entire long
sequence out to a depth specified by its own intermediate answer. -/
theorem range_win (j : Nat) :
    ∃ u, Red (short (j+5)) u ∧ Closed u ∧ Normal u ∧
      ∀ i, i+2 ≤ (score (j+3) (j+5))^(j+5)*(j+5) →
        HasAnswer (long (i+2)) (score i 2) ∧ bits (C (score i 2)) < bits u := by
  let n := score (j+3) (j+5)
  have hn : j+3+2 ≤ n := score_ge (j+3) (by omega)
  have a : n ≤ n^(j+5) := Nat.le_self_pow (by omega) _
  have b : n ≤ n^(j+5)*(j+5) := Nat.le_trans a (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (by omega : 2 ≤ n^(j+5)*(j+5))
  rw [Nat.add_comm 2 k] at e
  have twoSteps := twice (j+5) n
  rw [e] at twoSteps
  have step3 := (Red.right _ twoSteps).trans (at_level k (by omega : 1 ≤ j+5))
  have big := score_ge k (by omega : 1 ≤ j+5)
  obtain ⟨s,⟨u,red,sc,norm,sz⟩,le⟩ :=
    finish (by omega : 2 ≤ j+5) j (by omega : 2 ≤ score k (j+5))
  refine ⟨u,(enter (j+3)).trans ?_,sc,norm,?_⟩
  · rw [iter_add _ j 3]
    exact (iter_congr _ _ step3).trans red
  · intro i hi
    change i+2 ≤ n^(j+5)*(j+5) at hi
    have low := order (by omega : i ≤ k)
    have diff := more (fast k) (by decide : 2 ≤ 2) (by omega : 2 ≤ j+5)
    change score k 2 + _ ≤ score k (j+5) at diff
    refine ⟨long_run i,?_⟩
    rw [numeral_bits,sz]
    omega

end Church.Beta.Ascent
