import Church.Two

/-! A finite hierarchy hiding in the two-copy machine, already at input 2.
Each call makes a row of S's from credit. Each S can then leave N-1
copies of the previous operator behind. All comparisons use Basic moves. -/
namespace Church.HydraIteration
open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
local notation "S" => T.atom 1
variable {n x y k : Nat}

def slots (n : Nat) := n^(n^n)
def copies (n t : Nat) := t * (slots n - 1) + 1

def block : Nat → T
  | 0 => M
  | i+1 => S ⊙ S ⊙ block i

def row (n : Nat) : Nat → Nat → Nat
  | 0, x => x+1
  | i+1, x => Readout.iter (row n i) (copies n (n^x)) x

theorem advances (n i : Nat) : Readout.Advances (row n i) := by
  induction i with
  | zero => intro x _; exact Nat.le_succ _
  | succ i ih => intro x hx; exact Readout.iter_ge ih hx _

/-- Each layer S A, in the presence of the final seed, becomes
A applied repeatedly. Keep its leading copy and trim the others to P. -/
theorem unwind (hn : 2 ≤ n) (p b : T) (t : Nat) :
    Basic n 2 (rep S t p ⊙ b ⊙ M) (rep p (copies n t) b ⊙ M) := by
  induction t generalizing b with
  | zero =>
    rw [copies, Nat.zero_mul]
    exact .refl _
  | succ t ih =>
    let a := rep S t p
    have low : Basic n 2 a p := Basic.fewer S p (Nat.zero_le t)
    have step : Basic n 2 (S ⊙ a ⊙ b ⊙ M) (rep a (slots n) b ⊙ M) :=
      fan_two (observe_seed n 2) 0 a b (Nat.le_refl _)
    have pos : 1 ≤ slots n := Nat.pow_pos (by omega)
    have peel : rep a (slots n) b = a ⊙ rep a (slots n - 1) b := by
      conv => lhs; arg 2; rw [← Nat.sub_add_cancel pos]
      rfl
    rw [peel] at step
    have trim := ((low.repBoth (Basic.refl b) (slots n - 1)).right a).left M
    have eq : copies n (t+1) = slots n - 1 + copies n t := by
      rw [copies,copies,Nat.succ_mul]; omega
    rw [eq, rep_add p b]
    exact step.trans (trim.trans (ih _))

theorem project_block (hn : 2 ≤ n) (i : Nat) {v : T}
    (rv : Run n 2 (observe v) y) (pay : x ≤ y) :
    Basic n 2 (observe (block (i+1) ⊙ v))
      (observe (rep (block i) (copies n (n^x)) v)) := by
  have step := fan_two rv 0 S (block i) (Nat.pow_le_pow_right (by omega : 0 < n) pay)
  exact (((step.left M).trans (unwind hn (block i) v (n^x))).left M).left M

theorem realizes (hn : 2 ≤ n) (i : Nat) :
    Finite.Realizes n 2 (block i) (row n i) := by
  induction i with
  | zero =>
    intro v x y k _ pay rv r
    obtain ⟨l,lt,rl⟩ := r.extra hn
    have := rv.unique rl
    change x + 1 ≤ k
    omega
  | succ i ih =>
    intro v x y k hx pay rv r
    obtain ⟨l,le,rl⟩ := r.basicProjection (by omega) (project_block hn i rv pay)
    exact Nat.le_trans (ih.iterate hn (advances n i) hx pay rv rl) le

/-- Lower the head to X₂. The first repetition supplies at least two
S operators. Use the first as a fan on the second applied to S. -/
theorem launch (hn : 2 ≤ n) :
    Basic n 2 (start n) (block (slots n) ⊙ M ⊙ M) := by
  have head : Basic n 2 (start n) (triple (atom 2) M M M) :=
    (((Basic.lower hn).left M).left M).left M
  have first : Basic n 2 (triple (atom 2) M M M) (observe (rep S n S)) :=
    (Basic.pos 1 M M M).trans ((((Basic.zero S S).left M).left M).left M)
  have short : Basic n 2 (observe (rep S n S)) (observe (S ⊙ (S ⊙ S))) :=
    (((Basic.fewer S S hn).left M).left M).left M
  have fan := (fan_two (observe_seed n 2) 0 (S ⊙ S) M (Nat.le_refl _)).left M
  have eq (j : Nat) : rep (S ⊙ S) j M = block j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [rep,ih,block]
  rw [eq] at fan
  exact head.trans (first.trans (short.trans fan))

theorem bound (hn : 2 ≤ n) (r : Run n 2 (start n) k) :
    row n (slots n) (n^n) ≤ n^(n^k) := by
  obtain ⟨l,le,rl⟩ := r.basicProjection (by omega) (launch hn)
  have pay : 2 ≤ n^n := Nat.le_trans hn (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn n)))
  have applied := realizes hn (slots n) M (n^n) (n^n) _ pay (Nat.le_refl _) (observe_seed n 2)
    rl.append_seed.append_seed
  exact Nat.le_trans applied (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) le))

theorem hydra61 (hn : 2 ≤ n) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
      row n (slots n) (n^n) ≤ p := by
  obtain ⟨_,r⟩ := Two.observed n (atom n)
  exact ⟨_,r.linear_answer (by omega),bound hn r⟩

theorem input_two :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C 2)) p ∧ row 2 16 4 ≤ p :=
  hydra61 (n:=2) (by decide)

/-- The finite part of the hierarchy with x calls at a successor. -/
def finite : Nat → Nat → Nat
  | 0, x => x+1
  | i+1, x => Readout.iter (finite i) x x

private theorem finite_adv (i : Nat) : Readout.Advances (finite i) := by
  induction i with
  | zero => intro z _; exact Nat.le_succ _
  | succ i ih => intro z hz; exact Readout.iter_ge ih hz _

private theorem plenty (hn : 2 ≤ n) (y : Nat) : y < copies n (n^y) := by
  have pos : 1 ≤ n^n := Nat.pow_pos (by omega)
  have two : 2 ≤ slots n := Nat.le_trans hn (by
    unfold slots
    exact Nat.le_trans (Nat.le_of_eq (Nat.pow_one _).symm) (Nat.pow_le_pow_right (by omega) pos))
  have high := Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn y)
  have := Nat.le_mul_of_pos_right (n^y) (show 0 < slots n - 1 by omega)
  unfold copies
  omega

private theorem iter_bound {g h : Nat → Nat} (ag : Readout.Advances g)
    (ah : Readout.Advances h) (win : ∀ a b, 2 ≤ a → a ≤ b → g a ≤ h b)
    (hx : 2 ≤ x) (le : x ≤ y) {j l : Nat} (jl : j ≤ l) :
    Readout.iter g j x ≤ Readout.iter h l y := by
  have same (r : Nat) : Readout.iter g r x ≤ Readout.iter h r y := by
    induction r with
    | zero => exact le
    | succ r ih => exact win _ _ (Nat.le_trans hx (Readout.iter_ge ag hx r)) ih
  induction jl with
  | refl => exact same _
  | step a ih =>
    exact Nat.le_trans ih (ah _ (Nat.le_trans hx
      (Nat.le_trans (Readout.iter_ge ag hx _) ih)))

theorem majorizes (hn : 2 ≤ n) (i : Nat) (hx : 2 ≤ x) (xy : x ≤ y) :
    finite i x ≤ row n i y := by
  induction i generalizing x y with
  | zero => exact Nat.succ_le_succ xy
  | succ i ih =>
    exact iter_bound (finite_adv _) (advances n _) (fun _ _ => ih) hx xy
      (Nat.le_trans xy (Nat.le_of_lt (plenty hn y)))

private theorem many (n i x : Nat) (hx : 2 ≤ x) (j : Nat) :
    x + j ≤ Readout.iter (row n i) j x := by
  have step (l : Nat) (z : Nat) (hz : 2 ≤ z) : z+1 ≤ row n l z := by
    induction l with
    | zero => exact Nat.le_refl _
    | succ l ih =>
      exact Nat.le_trans ih (Readout.iter_first (advances n l) hz (Nat.succ_pos _))
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    exact Nat.le_trans (Nat.succ_le_succ ih) (step _ _ (by omega))

private theorem first (n i x : Nat) (hx : 2 ≤ x) :
    x + copies n (n^x) ≤ row n (i+1) x := many n i x hx _

private theorem shift (g : Nat → Nat) (x j : Nat) :
    Readout.iter g (j+1) x = Readout.iter g j (g x) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg g ih

/-- After one call there is enough credit for a larger starting input.
One more call after the comparison makes the inequality strict. -/
theorem amplify (hn : 2 ≤ n) (i : Nat) (hx : 2 ≤ x) (hy : 2 ≤ y)
    (room : x+2 ≤ copies n (n^y)) : finite (i+2) x < row n (i+2) y := by
  let g := row n (i+1)
  have firstCall : x ≤ g y := Nat.le_trans (by omega) (first n i y hy)
  have lower : finite (i+2) x ≤ Readout.iter g (copies n (n^y)-2) (g y) :=
    iter_bound (finite_adv (i+1)) (advances n (i+1))
      (fun a b ha hb => majorizes hn (i+1) ha hb) hx firstCall (by omega)
  have ge := Readout.iter_ge (advances n (i+1)) (Nat.le_trans hx firstCall)
    (copies n (n^y)-2)
  change finite (i+2) x < Readout.iter g (copies n (n^y)) y
  rw [show copies n (n^y) = (copies n (n^y)-2+1)+1 by omega, shift]
  apply Nat.lt_of_le_of_lt lower
  exact many n (i+1) _ (Nat.le_trans (Nat.le_trans hx firstCall) ge) 1

/-- Even the finite rows give an Ackermann diagonal with an input
chosen by the program itself. -/
theorem diagonal (hn : 2 ≤ n) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
      finite (slots n) (slots n) < p := by
  obtain ⟨p,h,le⟩ := hydra61 hn
  have pay : 2 ≤ n^n := Nat.le_trans hn
    (Nat.le_of_lt (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn n)))
  have big : 4 ≤ slots n :=
    Nat.le_trans (show 4 ≤ 2^2 by decide)
      (Nat.le_trans (Nat.pow_le_pow_left hn 2) (Nat.pow_le_pow_right (by omega) pay))
  have room : slots n + 2 ≤ copies n (n^(n^n)) := by
    change slots n + 2 ≤ slots n * (slots n-1) + 1
    have := Nat.mul_le_mul_left (slots n) (by omega : 2 ≤ slots n - 1)
    omega
  have win := amplify hn (slots n - 2) (by omega : 2 ≤ slots n) pay room
  have e : slots n - 2 + 2 = slots n := by omega
  rw [e] at win
  exact ⟨p,h,Nat.lt_of_lt_of_le win le⟩

theorem input_two_finite :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C 2)) p ∧ finite 16 239 < p := by
  obtain ⟨p,h,le⟩ := input_two
  exact ⟨p,h,Nat.lt_of_lt_of_le (amplify (n:=2) (by decide) 14 (by decide : 2 ≤ 239)
    (by decide : 2 ≤ 4) (by decide)) le⟩

end Church.HydraIteration
