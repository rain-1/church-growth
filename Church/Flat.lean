import Church.Two

/-! A short flat code for the third diagonal. See report 375.
A raw tree argument can fund a repetition by its observed save count,
or by the number of earlier children that we have just left in it. -/
namespace Church.Flat

open T
local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
local notation "S" => T.atom 1
local notation "X" => T.atom 2
local notation "Proj" => Basic 2 2

abbrev Fn := Nat → Nat
abbrev Op := Fn → Fn

def times {α : Type} (f : α → α) : Nat → α → α
  | 0, a => a
  | k+1, a => f (times f k a)

def D : Op := fun f x => Readout.iter f x x
def E : Nat → Op → Op
  | 0 => fun t f x => times t x f x
  | j+1 => fun t f x => times (E j) x t f x

def row (j x : Nat) := E j D Nat.succ x
def U (x : Nat) := row x x

noncomputable def ν (a : T) := (Two.observed 2 a).choose

theorem runs (a : T) : Run 2 2 (observe a) (ν a) :=
  (Two.observed 2 a).choose_spec

variable {a b v : T} {x k : Nat}

theorem credit (p : Proj a b) : ν b ≤ ν a := by
  obtain ⟨_,le,r⟩ := Finite.project (by decide) (runs a) p
  rwa [(runs b).unique r]

theorem floor4 (a : T) : 4 ≤ ν a := by
  have eq : ν M = 4 := (runs M).unique (observe_seed 2 2)
  exact Nat.le_trans (Nat.le_of_eq eq.symm) (credit (Basic.seed a))

structure Acts (a : T) (f : Fn) : Prop where
  adv : Readout.Advances f
  pay : Readout.Realizes ν a f

def Maps (a : T) (t : Op) := ∀ b f, Acts b f → Acts (a ⊙ b) (t f)

theorem succ (a : T) : Acts a Nat.succ := by
  refine ⟨fun _ _ => Nat.le_succ _, ?_⟩
  intro v x _ le
  obtain ⟨l,lt,r⟩ := (runs (a ⊙ v)).extra (by decide)
  rw [← (runs v).unique r] at lt
  omega

theorem paid (le : x ≤ ν v) : Stairs.Paid 2 2 x v :=
  Stairs.paid_run (by decide) (.inl rfl) (runs v) le

theorem base : Maps (S ⊙ M) D := by
  intro p f h
  refine ⟨fun y hy => Readout.iter_ge h.adv hy _, ?_⟩
  intro v x hx le
  have fan := (paid le).fan M p (show x ≤ x + 4 by omega)
  exact Nat.le_trans (h.pay.iterate h.adv hx le x) (credit
    (fan.trans ((Basic.clock 2 2 x p v).trans (.fewer _ _ (Nat.le_of_lt Nat.lt_two_pow_self)))))

def block (j : Nat) := rep S (j+1) S

private theorem toS (j : Nat) : Proj (block j) S := Basic.fewer S S (Nat.zero_le _)

private theorem wide (a p : T) (x : Nat) : x ≤ width (rep a x p) := by
  induction x with
  | zero => omega
  | succ x ih => exact Nat.succ_le_succ ih

/-- An item is ready when it has a final spare. Consuming the spare
makes enough waiting copies to pay for the next, deeper fan. -/
theorem transform (j : Nat) (a : T) (t : Op) (h : Maps (S ⊙ a) t) :
    Maps (S ⊙ (block j ⊙ a)) (E j t) := by
  induction j generalizing a t with
  | zero =>
    intro p f g
    have iter (m : Nat) : Acts (rep (S ⊙ a) m p) (times t m f) := by
      induction m with
      | zero => exact g
      | succ m ih => exact h _ _ ih
    refine ⟨fun u hu => (iter u).adv u hu, ?_⟩
    intro v x hx le
    have step : Proj (block 0 ⊙ a ⊙ p) (S ⊙ (S ⊙ a) ⊙ p) :=
      (Stairs.paid_width (n:=2) (c:=2) (by decide) (.inl rfl)
        (Nat.zero_le (width p))).fan S a (show 2 ≤ 0 + 4 by decide)
    have drop : Proj (S ⊙ (block 0 ⊙ a)) (block 0 ⊙ a) := .erase _ _
    exact Nat.le_trans ((iter x).pay _ _ hx le) (credit
      (((drop.left p).left v).trans ((step.left v).trans
        ((paid le).fan _ _ (show x ≤ x+4 by omega)))))
  | succ j ih =>
    intro p f g
    have iter (m : Nat) : Maps (S ⊙ rep (block j) m a) (times (E j) m t) := by
      induction m with
      | zero => exact h
      | succ m prev => exact ih _ _ prev
    refine ⟨fun u hu => (iter u p f g).adv u hu, ?_⟩
    intro v x hx le
    let w := block (j+1) ⊙ a
    let q := rep w x p
    have fan : Proj (S ⊙ w ⊙ p ⊙ v) (w ⊙ q ⊙ v) :=
      (paid le).fan _ _ (show x+1 ≤ x+4 by omega)
    have step : Proj (w ⊙ q) (rep (block j) (x+1) a ⊙ q) :=
      (Stairs.paid_width (n:=2) (c:=2) (by decide) (.inl rfl)
        (wide w p x)).fan _ _ (show x+1 ≤ x+4 by omega)
    have trim : Proj (rep (block j) (x+1) a ⊙ q) (S ⊙ rep (block j) x a ⊙ p) :=
      .both ((toS j).left _) (Basic.fewer w p (Nat.zero_le x))
    exact Nat.le_trans ((iter x p f g).pay _ _ hx le) (credit
      (fan.trans ((step.trans trim).left v)))

/-- Two operands already supplied. The remaining operand becomes a
variable index for a flat code of arbitrary finite width. -/
def Z := X ⊙ M ⊙ M

private theorem fan2 (a b v : T) : Proj (S ⊙ a ⊙ b ⊙ v) (rep a 2 b ⊙ v) :=
  (paid (Nat.zero_le (ν v))).fan a b (by decide)

theorem read_row {j : Nat} (hx : 2 ≤ x) (le : x ≤ ν v)
    (wideEnough : Proj (v ⊙ S ⊙ S) (rep S (j+2) S)) :
    row j x ≤ ν (Z ⊙ v) := by
  have move : Proj (Z ⊙ v) (S ⊙ (block j ⊙ M) ⊙ M ⊙ v) := by
    refine .trans (.pos 1 M M v) ((((wideEnough.left M).left M).left v).trans ?_)
    exact ((fan2 (block j) M M).trans
      (((toS j).left (block j ⊙ M)).left M)).left v
  exact Nat.le_trans ((transform j M D base M _ (succ M)).pay _ _ hx le) (credit move)

theorem pure {a : T} (r : Run 2 2 a k) : Proj a (rep M k M) := by
  induction r with
  | done => exact .refl _
  | save r ih => exact ih.right M
  | zero a b xs r ih => exact ((Basic.zero a b).plugged xs).trans ih
  | pos j a b y xs r ih => exact ((Basic.pos j a b y).plugged xs).trans ih

def tower (n : Nat) := 2^(2^n)

private theorem convert (v : T) : Proj (Z ⊙ v) (rep M (tower (ν v)) M) := by
  refine .trans (.pos 1 M M v) ?_
  have h : Proj (v ⊙ S ⊙ S ⊙ M ⊙ M ⊙ v) (observe v ⊙ M ⊙ M) :=
    .both (((((Basic.refl v).both (.seed S)).both (.seed S)).left M).left M) (.seed v)
  exact h.trans (pure (runs v).append_seed.append_seed)

theorem two_calls (hx : 2 ≤ x) (hv : x ≤ ν v + 2) :
    U x ≤ ν (Z ⊙ (Z ⊙ v)) := by
  have high : ν v + 2 ≤ ν (Z ⊙ v) := by
    have pr := credit (convert v)
    have lower := (runs (rep M (tower (ν v)) M)).mass_le (by decide)
    have mass (m : Nat) : Church.mass (rep M m M) = m+1 := by
      induction m with
      | zero => rfl
      | succ m ih => simp only [rep, Church.mass, ih]; omega
    simp only [observe, triple, Church.mass, mass] at lower
    have h₁ := Nat.lt_two_pow_self (n:=ν v)
    have h₂ := Nat.lt_two_pow_self (n:=2^(ν v))
    unfold tower at *
    omega
  apply read_row hx (by omega : x ≤ ν (Z ⊙ v))
  refine .trans (((convert v).left S).left S) ?_
  refine .trans ((Basic.clock 2 2 _ M S).left S) ?_
  refine .trans (Basic.clock 2 2 _ S S) (.fewer _ _ ?_)
  have hi : ν v + 2 ≤ tower (ν v) := by
    have h₁ := Nat.lt_two_pow_self (n:=ν v)
    have h₂ := Nat.lt_two_pow_self (n:=2^(ν v))
    unfold tower; omega
  have hh := Nat.lt_two_pow_self (n:=tower (ν v))
  have hg := Nat.lt_two_pow_self (n:=2^(tower (ν v)))
  omega

theorem U_adv : Readout.Advances U := by
  intro x hx
  exact (transform x M D base M _ (succ M)).adv x hx

theorem many (k : Nat) (v : T) (hx : 2 ≤ x) (hv : x ≤ ν v + 2) :
    Readout.iter U k x ≤ ν (rep Z (2*k) v) + 2 := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    rw [Nat.mul_succ, Readout.iter]
    exact Nat.le_trans (two_calls (Nat.le_trans hx (Readout.iter_ge U_adv hx _)) ih)
      (Nat.le_add_right _ _)

/-- Decreasing the common base is sound even on general finite runs.
The induction only needs pruning after the repeated-parent move. -/
theorem smaller {n m c : Nat} (h : Run n c a k) (hm : 0 < m) (le : m ≤ n) :
    ∃ l ≤ k, Run m c a l := by
  induction h with
  | done => exact ⟨0, Nat.le_refl _, .done⟩
  | save _ ih =>
    obtain ⟨l,hl,r⟩ := ih
    exact ⟨l+1,Nat.succ_le_succ hl,.save r⟩
  | zero a b xs r ih =>
    obtain ⟨l,hl,s⟩ := ih
    obtain ⟨t,ht,u⟩ := s.basicProjection hm ((Basic.fewer a b le).plugged xs)
    exact ⟨t,Nat.le_trans ht hl,.zero _ _ _ u⟩
  | pos j a b y xs _ ih =>
    obtain ⟨l,hl,r⟩ := ih
    exact ⟨l,hl,.pos _ _ _ _ _ r⟩

private theorem fan16 (j : Nat) (a b : T) :
    Proj (triple (atom (j+1)) a b M) (rep a 16 b ⊙ M) :=
  fan_two (observe_seed 2 2) j a b (by decide)

/-- Height three provides an entire iterator over the two-argument partial application. -/
theorem launch3 : Proj (start 3) (rep Z (2^15) M) := by
  refine .trans (.pos 2 M M M) ?_
  refine .trans ((((Basic.zero X X).left M).left M).left M) ?_
  have step : Proj (X ⊙ (X ⊙ X) ⊙ M ⊙ M) (rep X 16 M ⊙ M) :=
    ((Basic.refl X).both (.erase X X) |>.left M |>.left M).trans (fan16 1 X M)
  refine .trans (step.left M) ?_
  have trim : Proj (rep X 15 M) (X ⊙ M) := .fewer X M (by decide : 1 ≤ 15)
  refine .trans (((((Basic.refl X).both trim).left M).left M).trans (fan16 1 _ _)) ?_
  have short : Proj (rep (X ⊙ M) 16 M) (rep M 15 Z) :=
    (Basic.seed (X ⊙ M)).repBoth (.refl Z) 15
  exact (short.left M).trans (.clock _ _ _ _ _)

def lower := Readout.iter U 16383 6

theorem projected {a : T} (r : Run 2 2 a k)
    (move : Proj a (Z ⊙ rep Z (2*16383) M)) : lower ≤ k := by
  let v := rep Z (2*16383) M
  have last : Proj (Z ⊙ v) (observe v ⊙ M ⊙ M) :=
    .trans (.pos 1 M M v) (.both (((((Basic.refl v).both (.seed S)).both
      (.seed S)).left M).left M) (.seed v))
  obtain ⟨l,hl,u⟩ := r.basicProjection (by decide) (move.trans last)
  have eq : l = 2^(2^(ν v)) := u.unique (runs v).append_seed.append_seed
  have lb : lower ≤ ν v + 2 :=
    many 16383 M (by decide) (Nat.add_le_add_right (floor4 M) 2)
  have inc := Nat.lt_two_pow_self (n:=ν v)
  have inc' := Nat.lt_two_pow_self (n:=2^(ν v))
  omega

theorem limit_run {n h : Nat} (r : Run n 2 (start h) k) (hn : 2 ≤ n) (hh : 3 ≤ h) :
    lower ≤ k := by
  obtain ⟨j,hj,t⟩ := smaller r (by decide) hn
  have move : Proj (start h) (Z ⊙ rep Z (2*16383) M) :=
    .trans ((((Basic.lower hh).left M).left M).left M)
      (launch3.trans (.fewer Z M (by decide : 2*16383+1 ≤ 2^15)))
  exact Nat.le_trans (projected t move) hj

theorem uniform {n h : Nat} (hn : 2 ≤ n) (hh : 3 ≤ h) :
    ∃ k, lower ≤ k ∧ Beta.HasAnswer (Beta.launch 2 h n) (n^(n^k)) := by
  obtain ⟨k,r⟩ := Two.observed n (atom h)
  exact ⟨k,limit_run r hn hh,r.answer (by omega)⟩

def fold1 := X ⊙ (X ⊙ M) ⊙ M ⊙ M
def fold2 := X ⊙ M ⊙ Z ⊙ M

theorem fold1_launch : Proj fold1 (rep Z (2^15) M) := by
  have short : Proj (rep (X ⊙ M) 16 M) (rep M 15 Z) :=
    (Basic.seed (X ⊙ M)).repBoth (.refl Z) 15
  exact (fan16 1 (X ⊙ M) M).trans ((short.left M).trans (.clock _ _ _ _ _))

theorem fold2_launch : Proj fold2 (rep Z (2^16) M) := by
  exact (fan16 1 M Z).trans (.clock _ _ _ _ _)

theorem folded {a : T} {m : Nat} (sat : Sat 0 a)
    (p : Proj a (rep Z m M)) (hm : 2*16383+1 ≤ m) :
    ∃ k, lower ≤ k ∧ Beta.HasAnswer (den 2 2 a) (2^(2^k)) := by
  obtain ⟨k,r⟩ := Two.total 2 sat
  exact ⟨k,projected r (p.trans (.fewer Z M hm)),r.answer (by decide)⟩

end Church.Flat

namespace Church.Flat.Sources
open Church.Beta Church.Beta.T

def power := app (lam (copies (app (app (var 0) (var 0)) (H 2)) 4 (var 0))) (C 2)
def square83 := app (lam (copies (app (var 0) (app (var 0) (H 2))) 4 (var 0))) (C 2)
def ternary := app (linear 2) (C 3)

theorem power_launch : Red power (launch 2 4 2) := by
  unfold power
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left ((C_pow 1 2).left _) 4 _).trans ?_
  exact (((C_iter _ _ _).left _).left _).left _

theorem square83_launch : Red square83 (launch 2 4 2) := by
  unfold square83
  refine (Red.beta _ _).trans ?_
  simp [sub]
  exact (((iter_C_pow 2 2 (H 2) (C 2)).left _).left _).left _

def Bound (t : Beta.T) (s n : Nat) (literal : String) : Prop :=
  encode t = literal.toList.map (fun ch => ch == '1') ∧
  Closed t ∧ bits t = s ∧ ∃ k, lower ≤ k ∧ HasAnswer t (n^(n^k))

theorem first83 : Bound power 83 2
    "01000101010101011010000000000101010101101111011110111011010101010100000011100111010" := by
  obtain ⟨k,le,h⟩ := uniform (n:=2) (h:=4) (by decide) (by decide)
  refine ⟨by decide, ?_, by decide, k, le, readout (power_launch.trans h.1)⟩
  unfold Closed power
  simp only [Scoped]
  refine ⟨copies_scoped _ ?_ (Nat.zero_lt_succ _), numeral_closed _⟩
  exact ⟨⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _⟩, H_scoped _ _⟩

theorem second83 : Bound square83 83 2
    "01000101010101100110000000000101010101101111011110111011010101010100000011100111010" := by
  obtain ⟨k,le,h⟩ := uniform (n:=2) (h:=4) (by decide) (by decide)
  refine ⟨by decide, ?_, by decide, k, le, readout (square83_launch.trans h.1)⟩
  unfold Closed square83
  simp only [Scoped]
  refine ⟨copies_scoped _ ?_ (Nat.zero_lt_succ _), numeral_closed _⟩
  exact ⟨Nat.zero_lt_succ _, Nat.zero_lt_succ _, H_scoped _ _⟩

theorem third84 : Bound ternary 84 3
    "010001010101011000000000010101010110111101111011101101010101010000001110011100111010" := by
  obtain ⟨k,le,h⟩ := uniform (n:=3) (h:=3) (by decide) (by decide)
  exact ⟨by decide, And.intro (linear_closed _) (numeral_closed _), by decide, k, le,
    readout ((linear_launch 2 3).trans h.1)⟩

/-- The extra m doubles the remainder after one or two seeds. -/
def mixed (i : Nat) := app (lam (copies (app (var 0)
  (copies (app (var 0) (H 2)) i (var 0))) (4-i) (var 0))) (C 2)

theorem mixed_closed (i : Nat) : Closed (mixed i) := by
  unfold Closed mixed
  simp only [Scoped]
  refine ⟨copies_scoped _ ⟨Nat.zero_lt_succ _, ?_⟩ (Nat.zero_lt_succ _), numeral_closed _⟩
  exact copies_scoped _ ⟨Nat.zero_lt_succ _, H_scoped _ _⟩ (Nat.zero_lt_succ _)

theorem mixed1 : Red (mixed 1) (den 2 2 fold1) := by
  unfold mixed
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left (.right _ (C_iter 2 (H 2) (C 2))) 3 _).trans ?_
  exact ((C_iter _ _ _).left _).left _

theorem mixed2 : Red (mixed 2) (den 2 2 fold2) := by
  unfold mixed
  refine (Red.beta _ _).trans ?_
  simp [sub]
  refine (copies_left (.right _ ((C_iter 2 (H 2) (C 2)).left _)) 2 _).trans ?_
  exact (C_iter _ _ _).left _

theorem afterOne83 : Bound (mixed 1) 83 2
    "01000101010110010110000000000101010101101111011110111011010101010100000011100111010" := by
  obtain ⟨k,le,h⟩ := folded (by simp [fold1, Sat]) fold1_launch (by decide)
  exact ⟨by decide, mixed_closed _, by decide, k, le, readout (mixed1.trans h.1)⟩

theorem afterTwo83 : Bound (mixed 2) 83 2
    "01000101011001010110000000000101010101101111011110111011010101010100000011100111010" := by
  obtain ⟨k,le,h⟩ := folded (by simp [fold2, Z, Sat]) fold2_launch (by decide)
  exact ⟨by decide, mixed_closed _, by decide, k, le, readout (mixed2.trans h.1)⟩

end Church.Flat.Sources
