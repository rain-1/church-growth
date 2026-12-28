import Church.Beta

/-! Report 385. Two diagonal computations on the same pair of arguments.
The square and cubic clocks win with two more bits than the linear clock. -/
namespace Church.Beta.Melo
open T
local infixl:70 " ⬝ " => T.app
local notation "M" => C 2

def times (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | n+1, x => f (times f n x)

def count (b : Nat) (x : Nat) := x^(b+1)
def row (b : Nat) : Nat → Nat → Nat
  | 0, x => x*x
  | j+1, x => times (row b j) (count b x) 2

def diag (b : Nat) (x : Nat) :=
  2 ^ times (row b (count b x)) b (row b (count b x+b) 2)

local notation "D" => diag 0
def E (x : Nat) := 2^x

def tick (b : Nat) :=
  lam (lam (iter (var 0) (b+1) (var 1) ⬝ M))

def pair (b : Nat) := tick b ⬝ tick b
def Y (b : Nat) (j : Nat) := iter (tick b) j M
def P := tick 1
def V := P ⬝ pair 1
def J := lam (var 0 ⬝ (var 0 ⬝ tick 0))

def wiki47 := lam (var 0 ⬝ var 0 ⬝ var 0) ⬝ P
def wiki49 := lam (var 0 ⬝ var 0) ⬝ J
def small51 := lam (var 0 ⬝ (var 0 ⬝ var 0) ⬝ var 0) ⬝ P

variable {i j k x y : Nat} {b : Nat} {v : T}

theorem tick_step (b : Nat) (g y : T) : Red (tick b ⬝ g ⬝ y)
    (iter y (b+1) g ⬝ M) := by
  unfold tick <;> refine ((Red.beta _ _).left y).trans ?_ <;>
    simp [sub] <;> refine (Red.beta _ _).trans ?_ <;> simp [sub, Red.refl]

theorem on_numeral (b : Nat) (g : T) (x : Nat) :
    Red (tick b ⬝ g ⬝ C x) (iter g (count b x) M) := by
  refine (tick_step _ _ _).trans ?_
  exact iter_C_pow x (b+1) g M

def Advances (f : Nat → Nat) := ∀ x, 2 ≤ x → x < f x

theorem incr (h : 2 ≤ x) : x < x*x := by
  have := Nat.mul_le_mul_left x h
  rw [Nat.mul_two] at this
  omega

theorem enough (b : Nat) (_h : 2 ≤ x) : x ≤ count b x := by
  exact Nat.le_self_pow (by omega) _

variable {f g : Nat → Nat}

theorem pay (hf : Advances f) (hx : 2 ≤ x) (n : Nat) : x+n ≤ times f n x := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [times]
    have := hf (times f n x) (by omega)
    omega

theorem rise (b : Nat) (i : Nat) : Advances (row b i) := by
  induction i with
  | zero => exact fun _ hx => incr hx
  | succ i ih =>
    intro x hx
    rw [row]
    have := pay ih (by decide : 2 ≤ 2) (count b x)
    have := enough b hx
    omega

theorem more (hf : Advances f) (hx : 2 ≤ x) (ij : i ≤ j) :
    times f i x + (j-i) ≤ times f j x := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  rw [Nat.add_sub_cancel_left]
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have := pay hf hx (i+k)
    have := hf (times f (i+k) x) (by omega)
    change times f i x + (k+1) ≤ f (times f (i+k) x)
    omega

def Below (f g : Nat → Nat) := ∀ x y, 2 ≤ x → x ≤ y → f x ≤ g y

theorem cmp (hf : Advances f) (hg : Advances g) (h : Below f g)
    (ij : i ≤ j) (hx : 2 ≤ x) (le : x ≤ y) : times f i x ≤ times g j y := by
  refine Nat.le_trans (m := times g i y) ?_ (Nat.le_trans
    (Nat.le_add_right _ _) (more hg (by omega) ij))
  induction i with
  | zero => exact le
  | succ i ih =>
    have := pay hf hx i
    exact h _ _ (by omega) (ih (by omega))

theorem grow (b : Nat) (j : Nat) (hx : 2 ≤ x) : row b j x < row b (j+1) x := by
  change row b j x < times (row b j) (count b x) 2
  have l := enough b hx
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (by decide : 1 ≤ 2) (Nat.le_trans hx l))
  rw [e,Nat.add_comm, times]
  have z := pay (rise b j) (by decide : 2 ≤ 2) k
  suffices ∀ a c, 2 ≤ a → a < c → row b j a < row b j c from
    this _ _ hx (by omega)
  clear z e k l
  intro a c ha hc
  cases j with
  | zero =>
    exact Nat.mul_lt_mul_of_lt_of_lt hc hc
  | succ j =>
    have cl : count b a < count b c := by
      exact Nat.pow_lt_pow_left hc (by omega)
    have := more (rise b j) (by decide : 2 ≤ 2) (Nat.le_of_lt cl)
    simp only [row]
    omega

theorem counts {a : Nat} (ab : a ≤ b) (hx : 2 ≤ x) (le : x ≤ y) :
    count a x ≤ count b y :=
  Nat.le_trans (Nat.pow_le_pow_left le (a+1))
    (Nat.pow_le_pow_right (by omega) (by omega : a+1 ≤ b+1))

theorem rows {a : Nat} (ab : a ≤ b) (ij : i ≤ j) : Below (row a i) (row b j) := by
  have sq (n : Nat) : Below (row a n) (row b n) := by
    induction n with
    | zero => exact fun _ _ _ l => Nat.mul_le_mul l l
    | succ n ih =>
      intro x y hx le
      exact cmp (rise a n) (rise b n) ih
        (counts ab hx le) (by decide : 2 ≤ 2) (Nat.le_refl 2)
  intro x y hx le
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le ij
  clear ij
  induction k with
  | zero => exact sq i x y hx le
  | succ k ih => exact Nat.le_trans ih (Nat.le_of_lt (grow b (i+k) (by omega)))

def Acts (v : T) (f : Nat → Nat) := ∀ n, 2 ≤ n → Red (v ⬝ C n) (C (f n))

theorem repeatAct (act : Acts v f) (hf : Advances f) (hx : 2 ≤ x) (i : Nat) :
    Red (iter v i (C x)) (C (times f i x)) := by
  induction i with
  | zero => exact Red.refl _
  | succ i ih =>
    have := pay hf hx i
    exact (Red.right v ih).trans (act _ (by omega))

theorem typed (b j : Nat) : Acts (Y b j) (row b j) := by
  induction j with
  | zero =>
    intro x _
    change Red (M ⬝ C x) (C (x*x))
    rw [← Nat.pow_two]; exact C_pow 1 x
  | succ j ih =>
    intro x _
    exact (on_numeral b (Y b j) x).trans (repeatAct ih (rise b j) (by decide : 2 ≤ 2) _)

theorem last (hx : 2 ≤ x) (r : Red v (C x)) : Red (v ⬝ M) (C (2^x)) := by
  cases x with
  | zero => omega
  | succ x => exact (r.left M).trans (C_pow _ _)

theorem cross (hj : 0 < j) : Red (Y b j ⬝ tick b) (Y b (j+b) ⬝ M) := by
  cases j with
  | zero => omega
  | succ j =>
    have r := tick_step b (Y b j) (tick b)
    unfold Y at *
    rw [← iter_add,show b+1+j = j+1+b by omega] at r
    exact r

theorem twice (b : Nat) : ∀ x, 2 ≤ x → Red (iter (pair b) 2 (C x)) (C (diag b x)) := by
  intro x hx
  let j := count b x
  have hj : 0 < j := Nat.lt_of_lt_of_le (by omega) (enough b hx)
  let a := row b (j+b) 2
  have ha : 2 ≤ a := Nat.le_of_lt (rise b (j+b) 2 (by decide))
  have t := (cross (b:=b) hj).trans (typed b (j+b) 2 (by decide))
  have z := (iter_congr (Y b j) b t).trans (repeatAct (typed b j) (rise b j) ha b)
  have he := pay (rise b j) ha b
  refine (Red.right (pair b) (on_numeral b (tick b) x)).trans ?_
  refine (tick_step b (tick b) (Y b j)).trans ?_
  -- Group the first crossing separately.
  have eq : iter (Y b j) (b+1) (tick b) = iter (Y b j) b (Y b j ⬝ tick b) :=
    iter_add _ b 1 _
  rw [eq]
  exact last (by omega : 2 ≤ times (row b j) b a) z

theorem floor (b j : Nat) : j+4 ≤ row b j 2 := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    have := grow b j (by decide : 2 ≤ 2)
    omega

theorem exp_bound (b : Nat) (hx : 2 ≤ x) : E (x+4) ≤ diag b x := by
  have := enough b hx
  have r := floor b (count b x+b)
  have := pay (rise b (count b x)) (Nat.le_trans (by omega) r) b
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega :
    x+4 ≤ times (row b (count b x)) b (row b (count b x+b) 2))

theorem adv (b : Nat) : Advances (diag b) := by
  intro x hx
  exact Nat.lt_of_le_of_lt (by omega : x ≤ x+4)
    (Nat.lt_of_lt_of_le Nat.lt_two_pow_self (exp_bound b hx))

theorem diags {a : Nat} (ab : a ≤ b) : Below (diag a) (diag b) := by
  intro x y hx le
  have c := counts ab hx le
  have h := rows ab (Nat.add_le_add c ab) 2 2 (by decide) (Nat.le_refl _)
  have h2 := rise a (count a x+a) 2 (by decide)
  exact Nat.pow_le_pow_right (by decide : 0 < 2)
    (cmp (rise a _) (rise b _) (rows ab c) ab (Nat.le_of_lt h2) h)

def Good (x : Nat) : Prop := 2 ≤ x ∧ x%2 = 0

theorem two : Good 2 := ⟨by decide,by decide⟩

theorem ok (b : Nat) (hx : 2 ≤ x) : Good (diag b x) := by
  have := adv b x hx
  refine ⟨by omega,?_⟩
  have r := floor b (count b x+b)
  have h := pay (rise b (count b x)) (Nat.le_trans (by omega) r) b
  unfold diag
  cases e : times (row b (count b x)) b (row b (count b x+b) 2) with
  | zero => omega
  | succ k => rw [Nat.pow_succ]; omega

theorem pairs (b n : Nat) :
    Red (iter (pair b) (2*n) M) (C (times (diag b) n 2)) ∧ Good (times (diag b) n 2) := by
  induction n with
  | zero => exact ⟨.refl _,two⟩
  | succ n ih =>
    rw [Nat.mul_succ,Nat.add_comm,iter_add]
    exact ⟨(iter_congr _ _ ih.1).trans (twice b _ ih.2.1),ok b ih.2.1⟩

def turn (b x : Nat) := times (diag b) (count b x / 2) 2
def layer (b : Nat) : Nat → Nat → Nat
  | 0 => turn b
  | j+1 => fun x => times (layer b j) (count b x) 2

def level (b j : Nat) := iter (tick b) (j+1) (pair b)
def Maps (v : T) (f : Nat → Nat) :=
  ∀ x, Good x → Red (v ⬝ C x) (C (f x)) ∧ Good (f x)

theorem several (act : Maps v f) (i : Nat) :
    Red (iter v i M) (C (times f i 2)) ∧ Good (times f i 2) := by
  induction i with
  | zero => exact ⟨.refl _,two⟩
  | succ i ih =>
    have step := act _ ih.2
    exact ⟨(Red.right _ ih.1).trans step.1,step.2⟩

theorem levels (b j : Nat) : Maps (level b j) (layer b j) := by
  induction j with
  | zero =>
    intro x hx
    have e : count b x % 2 = 0 := by
      rw [count,Nat.pow_succ,Nat.mul_mod,hx.2]
      simp
    have t := on_numeral b (pair b) x
    have eq : count b x = 2 * (count b x / 2) := by omega
    rw [eq] at t
    have h := pairs b (count b x / 2)
    exact ⟨t.trans h.1,h.2⟩
  | succ j ih =>
    intro x _
    have h := several ih (count b x)
    exact ⟨(on_numeral b (level b j) x).trans h.1,h.2⟩

def family (i : Nat) := lam (var 0 ⬝ var 0 ⬝ var 0) ⬝ tick (i+1)
def answer (i : Nat) := layer (i+1) i 2
def old := times D (D 2 / 2) 2
def middle := layer 1 1 2

theorem family_run (i : Nat) : HasAnswer (family i) (answer i) := by
  apply readout
  have t := tick_step (i+1) (tick (i+1)) (tick (i+1))
  have eq : iter (tick (i+1)) (i+1+1) (tick (i+1)) = level (i+1) i :=
    iter_add _ (i+1) 1 _
  rw [eq] at t
  refine (Red.beta _ _).trans ?_
  simp only [sub,shift_zero]
  exact t.trans (levels (i+1) i _ two).1

theorem middle_run : HasAnswer small51 middle := by
  apply readout
  refine (Red.beta _ _).trans ?_
  simp only [sub,shift_zero]
  exact (tick_step 1 (pair 1) P).trans (levels 1 1 _ two).1

theorem J_step (x : T) : Red (J ⬝ x) (x ⬝ (x ⬝ tick 0)) := by
  refine (Red.beta _ _).trans ?_
  simp [tick,sub,Red.refl]

theorem wiki_run : HasAnswer wiki49 old := by
  apply readout
  let t := tick 0
  let u := pair 0
  have h : Red (J ⬝ J) (iter u 2 M ⬝ u ⬝ M) := by
    refine (J_step J).trans ((Red.right J (J_step t)).trans ?_)
    refine (J_step (t ⬝ u)).trans ((tick_step 0 u (t ⬝ u ⬝ t)).trans ?_)
    refine (((tick_step 0 u t).left u).left M).trans ?_
    exact (((on_numeral 0 u 2).left u).left M)
  have z := twice 0 2 (by decide)
  have good : Good (D 2) := ok 0 (by decide : 2 ≤ 2)
  have tail : ∀ n, Good n → Red (C n ⬝ u ⬝ M) (C (times D (n/2) 2)) := by
    intro n hn
    have e : 2*(n/2) = n := by have := hn.2; omega
    have p := (pairs 0 (n/2)).1
    rw [e] at p
    exact (C_iter _ _ _).trans p
  refine (Red.beta _ _).trans ?_
  simp only [sub,shift_zero]
  exact h.trans (((z.left u).left M).trans (tail (diag 0 2) good))

theorem many (hb : 1 ≤ b) (hx : 2 ≤ x) : x*x ≤ count b x := by
  rw [← Nat.pow_two]
  exact Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ b+1)

theorem half (hb : 1 ≤ b) (hx : 2 ≤ x) : x ≤ count b x / 2 := by
  have := many hb hx
  have z := Nat.mul_le_mul_left x hx
  rw [Nat.mul_two] at z
  omega

theorem steps (hb : 1 ≤ b) (j : Nat) : Advances (layer b j) := by
  induction j with
  | zero =>
    intro x hx
    have := half hb hx
    change x < times (diag b) (count b x / 2) 2
    have := pay (adv b) (by decide : 2 ≤ 2) (count b x / 2)
    omega
  | succ j ih =>
    intro x hx
    change x < times (layer b j) (count b x) 2
    have := enough b hx
    have := pay ih (by decide : 2 ≤ 2) (count b x)
    omega

theorem layers {a : Nat} (ha : 1 ≤ a) (ab : a ≤ b) (j : Nat) :
    Below (layer a j) (layer b j) := by
  induction j with
  | zero =>
    intro x y hx le
    exact cmp (adv a) (adv b) (diags ab) (Nat.div_le_div_right (counts ab hx le))
      (by decide : 2 ≤ 2) (Nat.le_refl _)
  | succ j ih =>
    intro x y hx le
    exact cmp (steps ha j) (steps (Nat.le_trans ha ab) j) ih (counts ab hx le)
      (by decide : 2 ≤ 2) (Nat.le_refl _)

theorem taller (hb : 1 ≤ b) (j : Nat) (hx : 2 ≤ x) :
    layer b j x ≤ layer b (j+1) x := by
  change layer b j x ≤ times (layer b j) (count b x) 2
  have := enough b hx
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (by omega : 1 ≤ count b x)
  rw [e,Nat.add_comm, times]
  have z := pay (steps hb j) (by decide : 2 ≤ 2) k
  exact layers hb (Nat.le_refl b) j _ _ hx (by omega)

theorem extra (hb : 1 ≤ b) (j : Nat) :
    layer b (j+1) 2 < layer (b+1) (j+1) 2 := by
  have hi : count b 2 < count (b+1) 2 :=
    Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : b+1 < b+1+1)
  have l := cmp (steps hb j) (steps (by omega : 1 ≤ b+1) j) (layers hb (by omega) j)
    (Nat.le_refl (count b 2)) (by decide : 2 ≤ 2) (Nat.le_refl 2)
  have z := more (steps (by omega : 1 ≤ b+1) j) (by decide : 2 ≤ 2) (Nat.le_of_lt hi)
  simp only [layer]
  omega

theorem increasing (i : Nat) : answer i < answer (i+1) :=
  Nat.lt_of_le_of_lt (taller (by omega : 1 ≤ i+1) i (by decide)) (extra (by omega) i)

def tower (n : Nat) := times E n n

theorem jump (hp : 24 ≤ x) (le : x ≤ y) :
    tower (5*x+6) ≤ turn 1 y := by
  let k := 5*x+6
  have l := Nat.mul_le_mul (by omega : 24 ≤ y) le
  have cap := many (by decide : 1 ≤ 1) (show 2 ≤ y by omega)
  have cost : k+k ≤ count 1 y / 2 := by unfold k; omega
  have seed := pay (adv 1) (by decide : 2 ≤ 2) k
  have h : Below E (diag 1) := by
    intro i j hi ij
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : i ≤ j+4)) (exp_bound 1 (by omega))
  have a : Advances E := fun _ _ => Nat.lt_two_pow_self
  have t := cmp a (adv 1) h (Nat.le_refl k) (by unfold k; omega : 2 ≤ k)
    (by omega : k ≤ times (diag 1) k 2)
  have add (i : Nat) : times (diag 1) i (times (diag 1) k 2) = times (diag 1) (k+i) 2 := by
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg (diag 1) ih
  rw [add] at t
  exact Nat.le_trans t (Nat.le_trans (Nat.le_add_right _ _)
    (more (adv 1) (by decide : 2 ≤ 2) cost))

private theorem start (hf : Advances f) (hg : Advances g) (h : Below f g)
    (hi : 1 ≤ i) : f 2 ≤ times g i 2 :=
  cmp hf hg h hi (by decide : 2 ≤ 2) (Nat.le_refl _) (i:=1)

theorem first (b : Nat) (hb : 1 ≤ b) :
    diag 0 2 ≤ turn b 2 :=
  start (adv 0) (adv b) (diags (Nat.zero_le _)) (Nat.le_trans (by decide : 1 ≤ 2)
    (half hb (by decide : 2 ≤ 2)))

theorem second (b : Nat) (hb : 1 ≤ b) :
    old ≤ turn b (turn b 2) := by
  have h := first b hb
  have h2 := adv 0 2 (by decide)
  have l := half hb (by omega : 2 ≤ turn b 2)
  exact cmp (adv 0) (adv b) (diags (Nat.zero_le _))
    (by omega : diag 0 2 / 2 ≤ count b (turn b 2)/2)
    (by decide : 2 ≤ 2) (Nat.le_refl _)

theorem minimum : 24 ≤ old := by
  have l : 64 ≤ diag 0 2 := exp_bound 0 (by decide : 2 ≤ 2)
  have h := pay (adv 0) (by decide : 2 ≤ 2) (diag 0 2 / 2)
  unfold old
  omega

private theorem fourth (hf : Advances f) (hp : 24 ≤ x) (le : x ≤ f (f 2))
    (h : tower (5*x+6) ≤ f (f (f 2))) {n : Nat} (e : n = 4) :
    tower (5*x+6) < times f n 2 := by
  subst n
  have z := hf _ (by omega : 2 ≤ f (f 2))
  exact Nat.lt_of_le_of_lt h (hf _ (by omega))

theorem tie_break :
    tower (5*old+6) < middle ∧ middle < answer 1 := by
  have j := jump minimum (second 1 (by decide))
  exact ⟨fourth (f:=turn 1) (steps (by decide : 1 ≤ 1) 0) minimum (second 1 (by decide))
    j (by decide : count 1 2 = 4),extra (by decide : 1 ≤ 1) 0⟩

theorem sources (i : Nat) : Closed (family i) ∧ bits (family i) = 47+4*i := by
  have scope (k : Nat) : Scoped 2 (iter (var 0) k (var 1)) := by
    induction k with
    | zero => exact Nat.lt_succ_self 1
    | succ k ih => exact ⟨Nat.zero_lt_succ _,ih⟩
  have sz (k : Nat) : (encode (iter (var 0) k (var 1))).length = 4*k+3 := by
    induction k with
    | zero => rfl
    | succ k ih => simp [iter,encode,ih]; omega
  constructor
  · simp [Closed,family,tick,Scoped,scope,C,iter]
  · have t : (encode M).length = 16 := rfl
    simp [bits,family,tick,encode,sz,t]
    omega

theorem certified (i : Nat) : Closed (family i) ∧ bits (family i) = 47+4*i ∧
    HasAnswer (family i) (answer i) ∧ answer i < answer (i+1) :=
  ⟨(sources i).1,(sources i).2,family_run i,increasing i⟩

def Literal (v : T) (n : Nat) (s : String) : Prop :=
  encode v = s.toList.map (fun ch => ch == '1') ∧ Closed v ∧ bits v = n

theorem review :
    Literal wiki47 47 "01000101101010000001011001101100000011100111010" ∧
    Literal wiki49 49 "0100011010000110011000000101101100000011100111010" ∧
    Literal small51 51 "010001011001101010000001011001101100000011100111010" ∧
    Literal (family 1) 51 "010001011010100000010110011001101100000011100111010" ∧
    Literal (family 2) 55 "0100010110101000000101100110011001101100000011100111010" ∧
    Literal (family 3) 59 "01000101101010000001011001100110011001101100000011100111010" ∧
    HasAnswer wiki47 (answer 0) ∧ HasAnswer wiki49 old ∧
    HasAnswer small51 middle ∧ HasAnswer (family 1) (answer 1) ∧
    HasAnswer (family 2) (answer 2) ∧ HasAnswer (family 3) (answer 3) ∧
    tower (bits (C old)) < bits (C middle) ∧ bits (C middle) < bits (C (answer 1)) ∧
    answer 1 < answer 2 ∧ answer 2 < answer 3 := by
  have lit (i : Nat) : Closed (family i) := (sources i).1
  refine ⟨⟨by decide,lit 0,by decide⟩,⟨by decide,?_,by decide⟩,⟨by decide,?_,by decide⟩,
    ⟨by decide,lit 1,by decide⟩,⟨by decide,lit 2,by decide⟩,⟨by decide,lit 3,by decide⟩,
    family_run 0,wiki_run,middle_run,family_run 1,family_run 2,family_run 3,
    ?_,?_,increasing 1,increasing 2⟩
  · simp [Closed,wiki49,J,tick,Scoped,C,iter]
  · simp [Closed,small51,P,tick,Scoped,C,iter]
  · have h := tie_break.1
    rw [numeral_bits,numeral_bits]
    omega
  · have h := tie_break.2
    rw [numeral_bits,numeral_bits]
    omega

end Church.Beta.Melo
