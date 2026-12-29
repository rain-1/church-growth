import Church.ForestReset

/-! Reports 439 and 440. Interpret finite schedules in an abstract model.
Terms can be open lambda terms modulo beta. The model assumptions include
the two fixed points and the precomposition law. Block equations are open
beta identities, checked separately on syntax. -/
namespace Church.ForestReset
open Ix

structure Model where
  Term : Type
  Ty : Type
  app : Term → Term → Term
  mem : Ty → Term → Prop
  arr : Ty → Ty → Ty
  R : Ty
  H : Ty
  arrow : ∀ {s t x}, mem (arr s t) x ↔ ∀ z, mem s z → mem t (app x z)
  bot : ∀ {x}, mem R x → ∀ t, mem t x
  top : ∀ {x t}, mem t x → mem H x
  fresh : ∀ {x}, (∀ z, mem R z → mem H (app x z)) → mem H x
  D : Term → Term
  pre : ∀ g h u z, 0 < h →
    app (Nat.repeat (app (D g)) h u) z = app u (Nat.repeat (app g) (2*h) z)
  V : Ty
  union : ∀ {x}, mem V x ↔ ∃ t, ∀ z, mem t z → mem t (app x z)
  L : Ty
  fixL : L = arr (arr L H) R

namespace Model
variable (M : Model)

def sub (s t : M.Ty) := ∀ ⦃x⦄, M.mem s x → M.mem t x
def maps (f : M.Term → M.Term) (s t : M.Ty) := ∀ ⦃x⦄, M.mem s x → M.mem t (f x)
def pow (x : M.Term) (h : Nat) := Nat.repeat (M.app x) h
def box (j : Nat) (x : M.Term) := Nat.repeat M.D j x
def A := M.arr M.L M.H
def F (t : M.Ty) := M.arr t M.R
def pad (p : Nat) (t : M.Ty) := Nat.repeat M.F (2*p) t
def Q (t : M.Ty) := M.arr t M.L
def S' (p : Nat) (t : M.Ty) := M.Q (M.pad p t)

theorem mono {s t u v} (h : M.sub t s) (k : M.sub u v) :
    M.sub (M.arr s u) (M.arr t v) :=
  fun _ a => M.arrow.mpr fun z b => k (M.arrow.mp a z (h b))

theorem same (s) : M.sub s s := fun _ h => h

theorem padMono {s t} (h : M.sub s t) (p) : M.sub (M.pad p s) (M.pad p t) := by
  induction p with
  | zero => exact h
  | succ p ih =>
    unfold pad
    rw [Nat.mul_succ]
    exact M.mono (M.mono ih (M.same _)) (M.same _)

theorem power {x s t} (hx : M.mem (M.arr s t) x) (h : M.sub t s)
    {k : Nat} (hk : k > 0) : M.maps (M.pow x k) s t := by
  cases k with
  | zero => omega
  | succ k =>
    induction k with
    | zero => exact fun z a => M.arrow.mp hx z a
    | succ k ih => exact fun z a => M.arrow.mp hx _ (h (ih (by omega) a))

theorem flip {g h s t} (pos : 0 < h) (e : M.maps (M.pow g (2*h)) s t) (u) :
    M.maps (M.pow (M.D g) h) (M.arr t u) (M.arr s u) := by
  intro x hx
  apply M.arrow.mpr
  intro z hz
  unfold pow
  rw [M.pre g h x z pos]
  exact M.arrow.mp hx _ (e hz)

theorem liftPad (p) {g h s t} (pos : 0 < h)
    (e : M.maps (M.pow g (4^p*h)) s t) :
    M.maps (M.pow (M.box (2*p) g) h) (M.pad p s) (M.pad p t) := by
  induction p generalizing h with
  | zero => rw [Nat.pow_zero, Nat.one_mul] at e; exact e
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_assoc] at e
    unfold pad box
    rw [Nat.mul_succ]
    have eq : 4*h = 2*(2*h) := by omega
    rw [eq] at e
    exact M.flip pos (M.flip (by omega) (ih (by omega) e) M.R) M.R

theorem liftPre (p) {g h s t} (pos : 0 < h)
    (e : M.maps (M.pow g (2*(4^p*h))) s t) (u) :
    M.maps (M.pow (M.box (2*p+1) g) h) (M.pad p (M.arr t u)) (M.pad p (M.arr s u)) := by
  have shift : M.box (2*p+1) g = M.box (2*p) (M.D g) := by
    unfold box
    generalize 2*p = n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg M.D ih
  rw [shift]
  exact M.liftPad p pos (M.flip (Nat.mul_pos (Nat.pow_pos (by decide)) pos) e u)

theorem liftD {x t} (h : M.mem (M.arr t t) x) (u) :
    M.mem (M.arr (M.arr t u) (M.arr t u)) (M.D x) :=
  M.arrow.mpr fun _ a => M.flip (by decide : 0 < 1)
    (M.power h (M.same _) (by decide)) u a

theorem liftV {x} (h : M.mem M.V x) (j) : M.mem M.V (M.box j x) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    obtain ⟨t, ht⟩ := M.union.mp ih
    exact M.union.mpr ⟨_, M.arrow.mp (M.liftD (M.arrow.mpr ht) t)⟩

theorem intoV {t x} (h : M.mem (M.F t) x) : M.mem M.V x :=
  M.union.mpr ⟨t, fun z hz => M.bot (M.arrow.mp h z hz) t⟩

theorem padV {p x t} (pos : 0 < p) (h : M.mem (M.pad p t) x) : M.mem M.V x := by
  cases p with
  | zero => omega
  | succ p =>
    unfold pad at h
    rw [Nat.mul_succ] at h
    exact M.intoV h

theorem lv : M.sub M.L M.V := by
  intro x hx
  rw [M.fixL] at hx
  exact M.intoV hx

theorem padL {s} (hs : M.sub M.L s) (p) : M.sub M.L (M.pad p s) := by
  induction p with
  | zero => exact hs
  | succ p ih =>
    intro x hx
    unfold pad
    rw [Nat.mul_succ]
    rw [M.fixL] at hx
    exact M.mono (M.mono ih (fun _ a => M.top a)) (M.same _) hx

theorem qa {s} (hs : M.sub M.L s) : M.sub (M.Q s) M.A :=
  M.mono hs (fun _ a => M.top a)

theorem inner {s} (hs : M.sub s M.A) (t) : M.sub M.L (M.arr s t) := by
  intro x hx
  rw [M.fixL] at hx
  exact M.mono hs (fun _ a => M.bot a _) hx

theorem alternate {x} (h : M.mem (M.arr M.L M.L) x) (p) :
    M.mem (M.arr M.A M.A) (M.box (2*p+1) x) := by
  induction p with
  | zero => exact M.liftD h M.H
  | succ p ih =>
    rw [Nat.mul_succ, show 2*p+2+1 = 2*p+1+2 by omega]
    have hh := M.liftD ih M.R
    change M.mem (M.arr (M.arr (M.arr M.L M.H) M.R) (M.arr (M.arr M.L M.H) M.R)) _ at hh
    rw [← M.fixL] at hh
    exact M.liftD hh M.H

end Model

/-- Height m=2p+2. The two fixed-point assumptions are justified in report 439. -/
structure Base (M : Model) (p : Nat) where
  pos : 0 < p
  s0 : M.Ty
  empty : s0 = M.S' p (M.arr s0 M.R)
  small : M.sub s0 M.A

variable {M : Model} {p : Nat}

namespace Base
variable (B : Base M p)

def S : Ix → M.Ty
| nil => B.s0
| cons v a => M.S' p (M.arr (S a) (S v))

theorem capped (a) : M.sub (B.S a) B.s0 := by
  induction a with
  | nil => exact M.same _
  | cons v a _ ih =>
    have h := M.padMono (M.mono ih (fun _ x => M.bot x (B.S v))) p
    have hh := M.mono h (M.same M.L)
    exact (show M.sub (B.S (.cons v a)) B.s0 from by
      conv => rhs; rw [B.empty]
      exact hh)

theorem ordered {s t} (h : Below s t) : M.sub (B.S s) (B.S t) := by
  induction h with
  | top a => exact B.capped a
  | pair _ _ i j => exact M.mono (M.padMono (M.mono j i) p) (M.same _)

theorem low (s) : M.sub (B.S s) M.A := fun _ h => B.small (B.capped s h)

def J (s t) := M.mem (M.arr (B.S s) (B.S t))

end Base

def width (p : Nat) := 4^p * 4

theorem width_pos (p) : 0 < width p := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)

/-- Open beta identities. f denotes v composed with C. -/
structure Blocks (M : Model) (p : Nat) where
  f : M.Term → M.Term
  X : M.Term
  T : M.Term → M.Term
  Y : M.Term
  Xeq : ∀ x y z, M.app (M.app (M.app X x) y) z =
    M.app (f (f y)) (M.pow (M.box (2*p+1) x) 2 z)
  Teq : ∀ y u z, M.app (M.app (T y) u) z =
    M.app u (M.pow (M.box (2*p+1) X) 4 (M.pow (M.box (2*p+1) y) 2 z))
  Yeq : ∀ x y z a, M.app (M.app (M.app (M.app Y x) y) z) a =
    M.app z (M.pow (M.box (2*p) x) 4
      (M.pow (M.box (2*p+1) X) 4 (M.pow (M.box (2*p+1) (T y)) 2 a)))

namespace Blocks
variable (B : Base M p) (W : Blocks M p)

def Good := M.maps W.f M.V M.R

theorem resetX (good : W.Good) {s t} (ls : M.sub M.L s) (vt : M.sub t M.V) :
    M.mem (M.arr (M.Q s) (M.Q t)) W.X := by
  apply M.arrow.mpr
  intro x hx
  apply M.arrow.mpr
  intro y hy
  have xx : M.mem (M.arr M.L M.L) x := M.mono ls (M.same _) hx
  have yy := good (M.bot (good (vt hy)) M.V)
  change M.mem M.L _
  rw [M.fixL]
  apply M.arrow.mpr
  intro z hz
  rw [W.Xeq]
  exact M.arrow.mp (M.bot yy (M.arr M.A M.R)) _
    (M.power (M.alternate xx p) (M.same _) (by decide : 2 > 0) hz)

include B

theorem resetQ (good : W.Good) {t} (a) :
    M.mem (M.arr (B.S a) (M.S' p t)) W.X := by
  have h : M.mem (M.arr B.s0 (M.S' p t)) W.X := by
    rw [B.empty]
    exact W.resetX good (M.padL (M.inner B.small _) p) (fun _ hx => M.padV B.pos hx)
  exact M.mono (B.capped a) (M.same _) h

theorem stay (good : W.Good) {s} (lo : M.sub M.L s) (vs : M.sub s M.V)
    {y} (hy : M.mem (M.arr (M.Q s) (M.Q s)) y) :
    M.mem (M.arr (M.S' p (M.arr (M.Q s) B.s0)) (M.S' p (M.arr (M.Q s) B.s0))) (W.T y) := by
  apply M.arrow.mpr
  intro u hu
  apply M.arrow.mpr
  intro z hz
  rw [W.Teq]
  have e := M.liftPre p (by decide : 0 < 2)
    (M.power hy (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) B.s0
  have h := M.liftPre p (by decide : 0 < 4)
    (M.power (W.resetX good lo vs) (M.same _)
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) B.s0
  exact M.arrow.mp hu _ (h (e hz))

/-- The final result is allowed to be a new type outside the list family. -/
def target (s r : M.Ty) := M.S' p (M.arr (M.S' p (M.arr s B.s0)) r)

theorem move (good : W.Good) {s y} (hs : M.sub s B.s0)
    (hy : M.mem (M.arr (M.S' p (M.arr s B.s0)) (M.S' p (M.arr s B.s0))) (W.T y))
    {x r t} (e : M.maps (M.pow x (width p)) (M.arr B.s0 r) t) :
    M.mem (M.arr (M.S' p t) (target B s r)) (M.app (M.app W.Y x) y) := by
  apply M.arrow.mpr
  intro z hz
  apply M.arrow.mpr
  intro a ha
  rw [W.Yeq]
  have h₁ := M.liftPre p (by decide : 0 < 2)
    (M.power hy (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) r
  have hx : M.mem (M.arr B.s0 (M.S' p (M.arr s B.s0))) W.X := W.resetQ B good nil
  have cap : M.sub (M.S' p (M.arr s B.s0)) B.s0 := by
    conv => rhs; rw [B.empty]
    exact M.mono (M.padMono (M.mono hs (fun _ a => M.bot a _)) p) (M.same _)
  have h₂ := M.liftPre p (by decide : 0 < 4)
    (M.power hx cap
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) r
  exact M.arrow.mp hz _ (M.liftPad p (by decide : 0 < 4) e (h₂ (h₁ ha)))

theorem stayS (good : W.Good) {a b y} (le : Below b a) (hy : B.J a b y) :
    M.mem (M.arr (M.S' p (M.arr (B.S b) B.s0)) (M.S' p (M.arr (B.S b) B.s0))) (W.T y) := by
  have hh : M.mem (M.arr (B.S b) (B.S b)) y := M.mono (B.ordered le) (M.same _) hy
  cases b with
  | nil =>
    change M.mem (M.arr B.s0 B.s0) y at hh
    change M.mem (M.arr (M.S' p (M.arr B.s0 B.s0)) (M.S' p (M.arr B.s0 B.s0))) (W.T y)
    -- Keep the codomain s0 fixed while unfolding the domain.
    let u := M.pad p (M.arr B.s0 M.R)
    have h : B.s0 = M.Q u := B.empty
    have dd : M.mem (M.arr (M.Q u) (M.Q u)) y := by rw [← h]; exact hh
    have ans := W.stay B good (M.padL (M.inner B.small _) p) (fun _ z => M.padV B.pos z) dd
    change M.mem (M.arr (M.S' p (M.arr (M.Q u) B.s0)) (M.S' p (M.arr (M.Q u) B.s0))) _ at ans
    rw [← h] at ans
    exact ans
  | cons u v =>
    exact W.stay B good (M.padL (M.inner (B.low v) (B.S u)) p) (fun _ z => M.padV B.pos z) hh

theorem rigidPow {n} (hn : M.mem M.R n) (r) :
    M.maps (M.pow n (width p)) (M.arr B.s0 r) (M.arr B.s0 M.R) :=
  M.power (M.bot hn _) (M.mono (M.same _) (fun _ a => M.bot a _)) (width_pos p)

def rules (good : W.Good) {n} (hn : M.mem M.R n) : Rules M.Term (width p) where
  app := M.app
  Y := M.app W.Y
  seed := n
  J := B.J
  normal := M.mem M.H
  rigid := fun _ _ => M.bot hn _
  test := fun hx => M.top hx
  probe := fun h => M.fresh fun z hz => M.top (h z (M.bot hz _))
  weaken := fun h hx => M.mono (M.same _) (B.ordered h) hx
  first := by
    intro a b y le hy
    have h := W.move B good (B.capped b) (W.stayS B good le hy) (rigidPow B hn B.s0)
    have he : B.s0 = M.S' p (M.arr B.s0 M.R) := B.empty
    rw [← he] at h
    exact h
  reset := by
    intro a b r d w x y le hy h
    exact W.move B good (B.capped b) (W.stayS B good le hy)
      (x := x) (t := M.arr (B.S d) (B.S w)) (r := B.S r) (fun z hz => h z hz)

theorem base (good : W.Good) {n} (hn : M.mem M.R n) :
    M.mem M.H (Nat.repeat (M.app W.Y) (2 * width p) n) :=
  normal (W.rules B good hn) (width_pos p) _ (by omega)

theorem last (good : W.Good) {n} (hn : M.mem M.R n) {y}
    (hy : M.mem (M.arr (M.Q M.V) (M.Q M.V)) y) :
    M.mem M.H (M.app (Nat.repeat (M.app W.Y) (2 * width p) n) y) := by
  have lo : M.sub (M.Q M.V) B.s0 := by
    conv => rhs; rw [B.empty]
    exact M.mono (fun _ h => M.padV B.pos h) (M.same _)
  have i := width_pos p
  let k := 2 * width p - 2
  have eq : 2 * width p = k + 1 + 1 := by unfold k; omega
  have e := batch (W.rules B good hn) i k (by omega)
  rw [eq]
  exact M.top (W.move B good lo (W.stay B good M.lv (M.same _) hy)
    (x := Nat.repeat (M.app W.Y) (k+1) n)
    (r := B.S (start (2*width p) (k+1)))
    (t := M.arr (B.S (stack (2*width p) k)) (B.S (out (2*width p) (k+1))))
    (fun z hz => e z hz))

/-- The box p(v), with no expansion of its outer exponent. -/
theorem boxed (good : W.Good) : M.mem M.H (M.box (2*p+3) W.Y) := by
  have hh : M.maps (M.pow W.Y (2 * (4^(p+1) * 1))) M.R M.H := by
    rw [Nat.mul_one, Nat.pow_succ]
    exact fun _ h => W.base B good h
  have h := M.liftPre (p+1) (by decide : 0 < 1) hh M.R
  rw [Nat.mul_succ] at h
  exact M.top (M.arrow.mpr (fun _ z => h z))

omit B in
theorem rigidTest {t n} (ht : M.mem M.V t) (hn : M.mem M.R n) :
    M.mem M.V (M.pow (M.D t) 8 n) := by
  obtain ⟨s, hs⟩ := M.union.mp ht
  apply M.intoV (t := s)
  apply M.arrow.mpr
  intro z hz
  unfold Model.pow
  rw [M.pre _ _ _ _ (by decide)]
  exact M.arrow.mp (M.bot hn (M.arr s M.R)) _
    (M.power (M.arrow.mpr hs) (M.same _) (by decide : 2*8 > 0) hz)

theorem finalArg {t n} (ht : M.mem M.V t) (hn : M.mem M.R n) :
    M.mem (M.arr (M.Q M.V) (M.Q M.V)) (M.pow (M.box (2*p+1) t) 2 n) := by
  apply M.arrow.mpr
  intro w hw
  change M.mem _ (M.app (Nat.repeat (M.app (M.D (M.box (2*p) t))) 2 n) w)
  rw [M.pre _ _ _ _ (by decide)]
  apply M.bot
  apply M.arrow.mp (M.bot hn (M.arr M.H M.R))
  apply M.fresh
  intro z hz
  have e : 2*p = 2*p-1+1 := by have := B.pos; omega
  rw [e]
  change M.mem _ (M.app (Nat.repeat (M.app (M.D (M.box (2*p-1) t))) 4 w) z)
  rw [M.pre _ _ _ _ (by decide)]
  have e' : 2*p-1 = 2*p-2+1 := by have := B.pos; omega
  rw [e']
  exact M.top (M.arrow.mp hw _ (rigidTest (M.liftV ht (2*p-2)) hz))

/-- The next block has parameter N composed with K copies of D(Y(v)).
    Its f' first applies C to the argument. Give the open beta equation
    after a fresh probe, so no extensional equality of terms is needed. -/
def Guards (Z : Blocks M p) :=
  ∀ t, ∃ n u, M.mem M.R n ∧ Z.f t = M.app n u ∧
    ∀ z, M.app u z = M.app (M.box (2*p+2) t) (Nat.repeat (M.app W.Y) (2*width p) z)

theorem guard {Z : Blocks M p} (good : W.Good) (step : W.Guards Z) : Z.Good := by
  intro t ht
  obtain ⟨n, u, hn, e, eq⟩ := step t
  rw [e]
  apply M.arrow.mp (M.bot hn (M.arr M.H M.R))
  apply M.fresh
  intro z hz
  rw [eq]
  apply M.fresh
  intro q hq
  change M.mem _ (M.app (Nat.repeat (M.app (M.D (M.box (2*p+1) t))) 1 _) q)
  rw [M.pre _ _ _ _ (by decide)]
  exact W.last B good hz (finalArg B ht hq)

omit B in
theorem initial {n} (hn : M.mem M.R n)
    (e : ∀ t, W.f t = M.app n (M.box (2*p+2) t)) : W.Good := by
  intro t ht
  rw [e]
  exact M.arrow.mp (M.bot hn (M.arr M.V M.R)) _ (M.liftV ht _)

theorem chain (seq : Nat → Blocks M p) (h : (seq 0).Good)
    (next : ∀ i, (seq i).Guards (seq (i+1))) (j : Nat) :
    M.mem M.H (M.box (2*p+3) (seq j).Y) := by
  apply boxed B
  induction j with
  | zero => exact h
  | succ j ih => exact guard B _ ih (next j)

end Blocks

theorem nested24 (B : Base M 11) (W Z : Blocks M 11) {n}
    (hn : M.mem M.R n) (e : ∀ t, W.f t = M.app n (M.box 24 t))
    (step : W.Guards Z) :
    M.mem M.H (M.box 25 W.Y) ∧ M.mem M.H (M.box 25 Z.Y) := by
  have g := W.initial hn e
  exact ⟨W.boxed B g, Z.boxed B (W.guard B g step)⟩

end Church.ForestReset
