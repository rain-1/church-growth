import Church.Beta

/-! Two closed 61-bit programs. No η steps or evaluation oracles.
See report 383 for the search and arithmetic. -/
namespace Church.Beta.Sixty
open T
local infixl:70 " ⬝ " => T.app
local notation "M" => C 2

def tick := lam (lam (lam (var 0 ⬝ var 2 ⬝ var 1 ⬝ M)))
def U := lam (var 0 ⬝ (var 0 ⬝ tick))
def L := lam (var 0 ⬝ tick ⬝ var 0 ⬝ var 0)
def wiki := lam (var 0 ⬝ var 0 ⬝ var 0) ⬝ U
def triple := lam (var 0 ⬝ var 0) ⬝ L

theorem tick_step (g f y : T) : Red (tick ⬝ g ⬝ f ⬝ y) (y ⬝ g ⬝ f ⬝ M) := by
  unfold tick
  refine (((Red.beta _ _).left f).left y).trans ?_
  simp only [sub, sub_C]
  refine ((Red.beta _ _).left y).trans ?_
  simp only [sub, sub_C]
  refine (Red.beta _ _).trans ?_
  have step (x t : T) (d : Nat) : sub x d (shift (d+1) 0 t) = shift d 0 t := by
    simpa using sub_shift x d 0 t
  simp [sub, step, Red.refl]

theorem L_step (x : T) : Red (L ⬝ x) (x ⬝ tick ⬝ x ⬝ x) := by
  unfold L
  refine (Red.beta _ _).trans ?_
  simp [sub,tick,Red.refl]

theorem U_step (x : T) : Red (U ⬝ x) (x ⬝ (x ⬝ tick)) := by
  unfold U
  refine (Red.beta _ _).trans ?_
  simp [sub,tick,Red.refl]

private inductive E where
  | m | t | u | l | ap (x y : E)

private def val : E → T
  | .m => M
  | .t => tick
  | .u => U
  | .l => L
  | .ap x y => val x ⬝ val y

private def plug (x : T) : List E → T
  | [] => x
  | y :: ys => plug (x ⬝ val y) ys

private theorem lift {x y : T} (r : Red x y) (ys : List E) : Red (plug x ys) (plug y ys) := by
  induction ys generalizing x y with
  | nil => exact r
  | cons _ _ ih => exact ih (r.left _)

private def walk : Nat → E → List E → T
  | 0, e, ys => plug (val e) ys
  | n+1, .ap x y, ys => walk n x (y::ys)
  | n+1, .m, x::y::ys => walk n x (.ap x y::ys)
  | n+1, .t, g::f::y::ys => walk n y (g::f::.m::ys)
  | n+1, .u, x::ys => walk n x (.ap x .t::ys)
  | n+1, .l, x::ys => walk n x (.t::x::x::ys)
  | _+1, e, ys => plug (val e) ys

private theorem replay (n : Nat) (e : E) (ys : List E) :
    Red (plug (val e) ys) (walk n e ys) := by
  induction n generalizing e ys with
  | zero => exact Red.refl _
  | succ n ih =>
    cases e with
    | ap x y => exact ih x (y::ys)
    | m =>
      match ys with
      | x::y::zs => exact (lift (C_iter 2 (val x) (val y)) zs).trans (ih x (.ap x y::zs))
      | [] | [_] => exact Red.refl _
    | t =>
      match ys with
      | g::f::y::zs => exact (lift (tick_step (val g) (val f) (val y)) zs).trans (ih y (g::f::.m::zs))
      | [] | [_] | [_,_] => exact Red.refl _
    | u =>
      match ys with
      | x::zs => exact (lift (U_step (val x)) zs).trans (ih x (.ap x .t::zs))
      | [] => exact Red.refl _
    | l =>
      match ys with
      | x::zs => exact (lift (L_step (val x)) zs).trans (ih x (.t::x::x::zs))
      | [] => exact Red.refl _

def block (v : T) := copies (v ⬝ tick) 5 M
def older (v : T) := copies (v ⬝ tick) 10 M
def newer (v : T) := block (block (block v)) ⬝ L

set_option maxRecDepth 4096 in
theorem old_prefix : Red wiki (older (copies M 17 M)) := by
  refine (Red.beta _ _).trans ?_
  simp only [sub,shift_zero]
  exact replay 93 (.ap .u .u) [.u]

set_option maxRecDepth 4096 in
theorem new_prefix : Red triple (newer (copies M 17 M)) := by
  refine (Red.beta _ _).trans ?_
  simp only [sub,shift_zero]
  exact replay 103 .l [.l]

variable {f v : T} {s x j : Nat}

def Acts (f : T) (s : Nat) : Prop :=
  ∀ x, 2 ≤ x → ∃ y, Red (f ⬝ C x) (C y) ∧ x*x ≤ y ∧ s ≤ y

def P (j : Nat) := iter tick (j+1) M
def Raises (j : Nat) : Prop :=
  ∀ f s, 2 ≤ s → Acts f s → Acts (P j ⬝ f) (s^(2^(j+1)))

private theorem twice (h : 2 ≤ s) : s+s ≤ s*s := by
  simpa [Nat.mul_two] using Nat.mul_le_mul_left s h

private theorem base (h : Acts f s) (hs : 2 ≤ s) (i : Nat) :
    ∃ y, Red (iter f (i+2) M) (C y) ∧ (i+2)*(i+2) ≤ y ∧ s*s ≤ y := by
  induction i with
  | zero =>
    obtain ⟨a,r,_,ha⟩ := h 2 (by decide)
    obtain ⟨b,t,hb,_⟩ := h a (by omega)
    exact ⟨b,(Red.right _ r).trans t,Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) hb,
      Nat.le_trans (Nat.mul_le_mul ha ha) hb⟩
  | succ i ih =>
    obtain ⟨a,r,ha,_⟩ := ih
    have more := twice hs
    have d := twice (show 2 ≤ i+2 by omega)
    obtain ⟨b,t,hb,_⟩ := h a (by omega)
    exact ⟨b,(Red.right _ r).trans t,
      Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) hb,
      Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) hb⟩

private theorem batch (p : Raises j) (h : Acts f s) (hs : 2 ≤ s) (i : Nat) :
    Acts (iter (P j) i f) (s^((2^(j+1))^i)) := by
  induction i with
  | zero => simpa [iter]
  | succ i ih =>
    have step := p _ _ (Nat.le_trans hs (Nat.le_self_pow (by simp) _)) ih
    rw [Nat.pow_succ (2^(j+1)),Nat.pow_mul]
    exact step

private theorem twoPow (x : Nat) : x ≤ 2^x := Nat.le_of_lt Nat.lt_two_pow_self

theorem raises (j : Nat) : Raises j := by
  induction j with
  | zero =>
    intro f s hs h x hx
    have r := (tick_step M f (C x)).trans
      (((C_iter x M f).left M).trans (iter_C_pow 2 x f M))
    obtain ⟨i,e⟩ := Nat.exists_eq_add_of_le (Nat.le_trans hx (twoPow x))
    rw [e,Nat.add_comm] at r
    obtain ⟨y,t,hy,hz⟩ := base h hs i
    have l := twoPow x
    exact ⟨y,r.trans t,Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) hy,
      by simpa [Nat.pow_two] using hz⟩
  | succ j ih =>
    intro f s hs h x hx
    have r := (tick_step (P j) f (C x)).trans ((C_iter x (P j) f).left M)
    obtain ⟨y,t,_,hy⟩ := batch ih h hs x 2 (by decide)
    have d : 2 ≤ 2^(j+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by omega : 1 ≤ j+1)
    have e : x+x ≤ (2^(j+1))^x :=
      Nat.le_trans (by
        cases x with
        | zero => decide
        | succ x => have l := Nat.lt_two_pow_self (n:=x); rw [Nat.pow_succ]; omega)
        (Nat.pow_le_pow_left d x)
    refine ⟨y,r.trans t,?_,?_⟩
    · have l := Nat.mul_le_mul (twoPow x) (twoPow x)
      rw [← Nat.pow_add] at l
      exact Nat.le_trans l (Nat.le_trans (Nat.pow_le_pow_left hs _)
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) e) hy))
    · have l : 2^(j+1+1) ≤ (2^(j+1))^x := by
        rw [Nat.pow_succ 2 (j+1)]
        exact Nat.le_trans (Nat.mul_le_mul_left _ d)
          (by simpa [Nat.pow_two] using Nat.pow_le_pow_right (by omega : 0 < 2^(j+1)) hx)
      exact Nat.le_trans (Nat.pow_le_pow_right (by omega) l) hy

def up : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => 2^up n a

theorem mono (i : Nat) (le : s ≤ x) : up i s ≤ up i x := by
  induction i with
  | zero => exact le
  | succ i ih => exact Nat.pow_le_pow_right (by decide : 0 < 2) ih

theorem large (i x : Nat) : x ≤ up i x := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (twoPow _)

theorem tail (r : Red v (C x)) (hx : 2 ≤ x) (i : Nat) :
    Red (copies v i M) (C (up i x)) := by
  induction i with
  | zero => exact r
  | succ i ih =>
    refine (ih.left M).trans ?_
    change Red (C (up i x) ⬝ M) (C (2^up i x))
    cases e : up i x with
    | zero => have d := large i x; omega
    | succ k => exact C_pow k 2

theorem inside (hx : 2 ≤ x) :
    ∃ a, Red (C x ⬝ tick ⬝ M ⬝ M ⬝ M) (C a) ∧ up 2 x ≤ a := by
  have act : Acts M 2 := by
    intro y hy
    refine ⟨_,C_pow 1 y, ?_, ?_⟩
    · simp [Nat.pow_two]
    · rw [Nat.pow_two]; have d := twice hy; omega
  cases x with
  | zero => omega
  | succ j =>
    obtain ⟨a,r,_,ha⟩ := raises j M 2 (by decide) act 2 (by decide)
    exact ⟨a,(((C_iter _ _ _).left _).left _).trans r,ha⟩

theorem round (r : Red v (C x)) (hx : 2 ≤ x) :
    ∃ a, Red (block v) (C a) ∧ up 4 x ≤ a := by
  obtain ⟨a,t,h⟩ := inside hx
  have z := ((((r.left tick).left M).left M).left M).trans t
  exact ⟨_,tail z (Nat.le_trans hx (Nat.le_trans (large 2 x) h)) 2,mono 2 h⟩

theorem rounds :
    ∃ p q, HasAnswer wiki p ∧ Red triple (C q ⬝ L) ∧ 6 ≤ p ∧ up 3 p ≤ q := by
  suffices ∀ x, 2 ≤ x → Red (copies M 17 M) (C x) →
      ∃ p q, HasAnswer wiki p ∧ Red triple (C q ⬝ L) ∧ 6 ≤ p ∧ up 3 p ≤ q from
    this _ (large 17 2) (tail (.refl M) (by decide) 17)
  intro x hx r
  obtain ⟨a,t,h⟩ := inside hx
  have z := ((((r.left tick).left M).left M).left M).trans t
  have ha := Nat.le_trans hx (Nat.le_trans (large 2 x) h)
  obtain ⟨b,w,hb⟩ := round (tail z ha 2) (Nat.le_trans ha (large 2 a))
  obtain ⟨q,y,hq⟩ := round w (Nat.le_trans ha (Nat.le_trans (large 6 a) hb))
  exact ⟨up 7 a,q,readout (old_prefix.trans (tail z ha 7)),new_prefix.trans (y.left L),
    Nat.le_trans (by decide : 6 ≤ up 2 2) (Nat.le_trans (mono 2 ha) (large 5 (up 2 a))),
    Nat.le_trans (mono 4 hb) hq⟩

def tree : Nat → T
  | 0 => var 0
  | n+1 => tree n ⬝ tick ⬝ tree n ⬝ tree n

theorem finish (q : Nat) : Red (C q ⬝ L) (lam (tree q)) := by
  have step : Red (iter L q (var 0)) (tree q) := by
    induction q with
    | zero => exact Red.refl _
    | succ i ih =>
      have t := (ih.left tick).left (iter L i (var 0))
      exact (L_step _).trans (((t.trans (.right _ ih)).left _).trans (.right _ ih))
  have e := C_one_arg q L
  rw [show shift 1 0 L = L by rfl] at e
  exact e.trans step.under

theorem final_form (q : Nat) : Closed (lam (tree q)) ∧ Normal (lam (tree q)) := by
  change Scoped 1 (tree q) ∧ Normal (tree q)
  induction q with
  | zero => exact ⟨Nat.zero_lt_succ _, trivial⟩
  | succ i ih =>
    have st : Scoped 1 tick := by simp [Scoped,tick,C,iter]
    have nt : Normal tick := by simp [Normal,tick,C,iter]
    have h : Normal (tree i ⬝ tick) := by
      cases i with
      | zero => exact ⟨ih.2,nt⟩
      | succ _ => exact ⟨ih.2,nt⟩
    exact ⟨⟨⟨⟨ih.1,st⟩,ih.1⟩,ih.1⟩,⟨⟨h,ih.2⟩,ih.2⟩⟩

theorem length (q : Nat) : 2^q < bits (lam (tree q)) := by
  have sz (a b : T) : bits (a ⬝ b) = bits a + bits b + 2 := by
    simp [bits,encode,Nat.add_assoc]
  have h : 2^q < bits (tree q) := by
    induction q with
    | zero => decide
    | succ i ih =>
      rw [tree,sz,sz,sz,Nat.pow_succ]
      omega
  have eq : bits (lam (tree q)) = bits (tree q) + 2 := by rfl
  omega

private theorem room (p : Nat) (hp : 6 ≤ p) : 5*p+6 ≤ 2^p := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hp
  clear hp
  induction i with
  | zero => decide
  | succ i ih => rw [← Nat.add_assoc,Nat.pow_succ]; omega

theorem gap61 :
    ∃ p q, HasAnswer wiki p ∧ Red triple (lam (tree q)) ∧
      Closed (lam (tree q)) ∧ Normal (lam (tree q)) ∧
      2^(2^(2^bits (C p))) < bits (lam (tree q)) := by
  obtain ⟨p,q,h,r,hp,hq⟩ := rounds
  refine ⟨p,q,h,r.trans (finish q),(final_form q).1,(final_form q).2,?_⟩
  rw [numeral_bits]
  exact Nat.lt_of_le_of_lt (Nat.le_trans (mono 3 (room p hp)) (mono 1 hq)) (length q)

theorem ignore_input (a : T) : bits (lam triple) = 63 ∧ Red (lam triple ⬝ a) triple := by
  refine ⟨by decide,(Red.beta _ _).trans ?_⟩
  simp [triple,L,tick,sub,Red.refl]

theorem review61 :
    encode wiki =
      ("0100010110101000011001100000000101011011101100000011100111010".toList.map
        (fun ch => ch == '1')) ∧
    encode triple =
      ("0100011010000101011000000001010110111011000000111001110101010".toList.map
        (fun ch => ch == '1')) ∧
    Closed wiki ∧ bits wiki = 61 ∧ Closed triple ∧ bits triple = 61 ∧
    ∃ p q, HasAnswer wiki p ∧ Red triple (lam (tree q)) ∧
      Closed (lam (tree q)) ∧ Normal (lam (tree q)) ∧
      2^(2^(2^bits (C p))) < bits (lam (tree q)) := by
  refine ⟨by decide,by decide,?_,by decide,?_,by decide,gap61⟩ <;>
    simp [Closed,Scoped,wiki,U,triple,L,tick,C,iter]

end Church.Beta.Sixty
