import Church.ForestAlgebra

/-! Report 441. Enlarge the seed class, then transport along alternating
arrow domains. This proves an endomorphism theorem inside the second step.
The theorem does not assert normalization of the whole second step. -/
namespace Church.ForestReset
open Ix

namespace Model
variable (M : Model)

def E (s) := M.arr s s

def turn (s) := M.arr (M.arr s M.H) M.R

def turns (k : Nat) (s) := Nat.repeat M.turn k s

theorem turnL (k) : M.turns k M.L = M.L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change M.turn (M.turns k M.L) = _
    rw [ih]
    exact M.fixL.symm

theorem turnsLift (p) {g h s t} (pos : 0 < h)
    (e : M.maps (M.pow g (4^p*h)) s t) :
    M.maps (M.pow (M.box (2*p) g) h) (M.turns p s) (M.turns p t) := by
  induction p generalizing h with
  | zero => rw [Nat.pow_zero, Nat.one_mul] at e; exact e
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, show 4*h = 2*(2*h) by omega] at e
    rw [Nat.mul_succ]
    exact M.flip pos (M.flip (by omega) (ih (by omega) e) M.H) M.R

theorem even {s x} (hx : M.mem (M.E s) x) (q : Nat) (e : M.turn s = s) :
    M.mem (M.E s) (M.box (2*q) x) := by
  induction q with
  | zero => exact hx
  | succ q ih =>
    have h : M.mem (M.E (M.turn s)) (M.box (2*q+2) x) :=
      M.liftD (M.liftD ih M.H) M.R
    rw [e] at h
    rw [Nat.mul_succ]
    exact h

theorem oddA {x} (hx : M.mem (M.E M.A) x) (q : Nat) :
    M.mem (M.E M.L) (M.box (2*q+1) x) := by
  have h : M.mem (M.E (M.turn M.L)) (M.D x) := M.liftD hx M.R
  have e : M.turn M.L = M.L := M.fixL.symm
  rw [e] at h
  have ans := M.even h q e
  have eq : M.box (2*q+1) x = M.box (2*q) (M.D x) := by
    unfold box
    generalize 2*q = k
    induction k with
    | zero => rfl
    | succ k ih => exact congrArg M.D ih
  rw [eq]
  exact ans

end Model

namespace Algebra
variable (G : Algebra)

theorem lowHigh : G.model.sub G.model.L G.model.A := by
  intro x hx
  apply hx G.model.A
  exact G.model.mono
    (show G.model.sub G.model.L (G.model.arr G.model.A G.model.H) from
      G.model.inner (G.model.same _) _) (fun _ z => G.model.top z)

theorem capPad {s} (hs : G.model.sub s G.model.A) (p) :
    G.model.sub (G.model.pad p s) G.model.A := by
  induction p with
  | zero => exact hs
  | succ p ih =>
    unfold Model.pad
    rw [Nat.mul_succ]
    exact G.model.mono (G.model.inner ih _) (fun _ z => G.model.top z)

def join (s t : G.Carrier) : G.Carrier :=
  ⟨fun x => s.val x ∨ t.val x,
    fun _ h => .inl (s.property.1 h),
    fun _ h => h.elim (fun a => s.property.2 a) (fun a => t.property.2 a)⟩

/-- Solve the empty-index equation in the smaller interval [L,A]. -/
theorem wideBase {p : Nat} (hp : 0 < p) :
    ∃ B : Base G.model p, G.model.sub G.model.L B.s0 := by
  let M := G.model
  let f := fun s => M.S' p (M.arr s M.R)
  let g := fun s => G.join M.L (f s)
  have mono : ∀ ⦃s t⦄, M.sub s t → M.sub (f s) (f t) :=
    fun _ _ h => M.mono (M.padMono (M.mono h (M.same _)) p) (M.same _)
  have gmono : ∀ ⦃s t⦄, G.sub s t → G.sub (g s) (g t) :=
    fun _ _ h _ a => Or.imp id (fun z => mono h z) a
  let s := G.least g
  have eq : s = g s := G.fixed gmono
  have lo : M.sub M.L s := by
    intro x hx
    rw [eq]
    exact Or.inl hx
  have hi : M.sub s M.A := by
    intro x hx
    apply hx M.A
    intro y hy
    exact Or.elim hy (fun a => G.lowHigh a)
      (fun a => M.qa (M.padL (M.inner (M.same _) _) p) a)
  have fit : M.sub M.L (f s) :=
    M.inner (G.capPad (M.mono lo (fun _ a => M.top a)) p) _
  have fix : s = f s := by
    apply Subtype.ext
    apply funext
    intro x
    apply propext
    constructor
    · intro a
      rw [eq] at a
      exact Or.elim a (fun z => fit z) id
    · intro a
      rw [eq]
      exact Or.inr a
  exact ⟨⟨hp, s, fix, hi⟩, lo⟩

end Algebra

namespace Blocks
variable {M : Model} {p : Nat} (B : Base M p) (W : Blocks M p)

theorem lowPow (wide : M.sub M.L B.s0) {n} (hn : M.mem M.L n) :
    M.maps (M.pow n (width p)) (M.arr B.s0 B.s0) (M.arr B.s0 M.R) := by
  have hh : M.sub (M.arr B.s0 B.s0) M.A := M.mono wide (fun _ z => M.top z)
  exact M.power (M.inner hh (M.arr B.s0 M.R) hn)
    (M.mono (M.same _) (fun _ a => M.bot a _)) (width_pos p)

def wideRules (wide : M.sub M.L B.s0) (good : W.Good) {n} (hn : M.mem M.L n) : Rules M.Term (width p) where
  app := M.app
  Y := M.app W.Y
  seed := n
  J := B.J
  normal := M.mem M.H
  rigid := fun a b => M.inner (B.low a) (B.S b) hn
  test := fun hx => M.top hx
  probe := fun h => M.fresh fun z hz => M.top (h z (M.bot hz _))
  weaken := fun h hx => M.mono (M.same _) (B.ordered h) hx
  first := by
    intro a b y le hy
    have h := W.move B good (B.capped b) (W.stayS B good le hy) (lowPow B wide hn)
    have he : B.s0 = M.S' p (M.arr B.s0 M.R) := B.empty
    rw [← he] at h
    exact h
  reset := by
    intro a b r d w x y le hy h
    exact W.move B good (B.capped b) (W.stayS B good le hy)
      (x := x) (t := M.arr (B.S d) (B.S w)) (r := B.S r) (fun z hz => h z hz)

theorem wideSeed (wide : M.sub M.L B.s0) (good : W.Good) {n} (hn : M.mem M.L n) :
    M.mem M.H (Nat.repeat (M.app W.Y) (2 * width p) n) :=
  normal (W.wideRules B wide good hn) (width_pos p) _ (by omega)

theorem wideLast (wide : M.sub M.L B.s0) (good : W.Good) {n} (hn : M.mem M.L n) {y}
    (hy : M.mem (M.arr (M.Q M.V) (M.Q M.V)) y) :
    M.mem M.H (M.app (Nat.repeat (M.app W.Y) (2 * width p) n) y) := by
  have lo : M.sub (M.Q M.V) B.s0 := by
    conv => rhs; rw [B.empty]
    exact M.mono (fun _ h => M.padV B.pos h) (M.same _)
  have i := width_pos p
  let k := 2 * width p - 2
  have eq : 2 * width p = k + 1 + 1 := by unfold k; omega
  have e := batch (W.wideRules B wide good hn) i k (by omega)
  rw [eq]
  exact M.top (W.move B good lo (W.stay B good M.lv (M.same _) hy)
    (x := Nat.repeat (M.app W.Y) (k+1) n)
    (r := B.S (start (2*width p) (k+1)))
    (t := M.arr (B.S (stack (2*width p) k)) (B.S (out (2*width p) (k+1))))
    (fun z hz => e z hz))

end Blocks

namespace Algebra
variable (G : Algebra)

/-- With nonrigid seeds we can type the innermost application at L. -/
theorem wideBridge {p} (hp : 0 < p) {v} (good : (G.blocks p v).Good) :
    G.model.maps (G.model.pow (G.model.box 2 (G.Y p v)) (2*(4^p*1)))
      G.model.L (G.safe p) := by
  obtain ⟨B, wide⟩ := G.wideBase hp
  intro n hn
  let M := G.model
  let y := G.Y p v
  let u := M.pow (M.box 2 y) (2*(4^p*1)) n
  have e (z) : G.app u z = G.app n (Nat.repeat (G.app (G.app G.B y)) (width p) z) := by
    have eq : width p = 2*(2*(4^p*1)) := by unfold width; omega
    rw [eq]
    exact G.pre (G.app G.B y) _ n z
  have nA : M.mem (M.arr M.A M.R) n := by
    change M.mem M.L n at hn
    rw [M.fixL] at hn
    exact hn
  change G.nf u ∧ (G.blocks p u).Good
  constructor
  · apply G.probe
    intro z hz
    rw [e]
    apply G.incl
    apply M.arrow.mp nA
    apply M.arrow.mpr
    intro a ha
    change G.nf (G.app _ a)
    rw [G.pre]
    exact G.incl (G.append hz ((G.blocks p v).wideSeed B wide good ha))
  · intro t ht
    change G.rig (G.app (G.C p u) t)
    rw [G.cLaw, e]
    apply M.arrow.mp nA
    apply M.arrow.mpr
    intro z hz
    change G.nf (G.app _ z)
    rw [G.pre]
    apply G.probe
    intro q hq
    change G.nf (G.app (G.app (G.app G.B (M.box (2*p+1) t)) _) q)
    rw [G.baa]
    exact (G.blocks p v).wideLast B wide good hz (Blocks.finalArg B ht hq)
theorem turnsBottom (p) : G.model.sub (G.model.turns p G.R) G.model.L := by
  let M := G.model
  induction p with
  | zero => exact fun _ h => M.bot h _
  | succ p ih =>
    intro x hx
    have h : M.mem (M.turn M.L) x :=
      M.mono (M.mono ih (M.same M.H)) (M.same M.R) hx
    change M.mem (M.arr (M.arr M.L M.H) M.R) x at h
    rw [← M.fixL] at h
    exact h

/-- The transformation between the two exposed arguments preserves L. -/
theorem middle {p} (hp : 0 < p) {n v} (hn : G.rig n) (good : (G.blocks p v).Good) :
    G.model.maps (fun z =>
      G.model.pow (G.model.box (2*p) (G.comp n (G.P p))) 4
        (G.model.pow (G.model.box (2*p+2) (G.Y p v)) 2 z)) G.model.L G.model.L := by
  let M := G.model
  have b := G.wideBridge hp good
  rw [Nat.mul_one, Nat.mul_comm 2] at b
  have a := G.absorb hp hn
  rw [show 2*(4^p*2) = 4^p*4 by omega] at a
  have left := M.turnsLift p (by decide : 0 < 2) b
  have right := M.turnsLift p (by decide : 0 < 4) a
  rw [G.shifted, Nat.add_comm 2, M.turnL] at left
  exact fun _ hz => G.turnsBottom p (right (left hz))

theorem openStep (p n v u z) : G.app (G.app (G.step p n v) u) z =
    G.app u (G.model.pow (G.model.box (2*p) (G.comp n (G.P p))) 4
      (G.model.pow (G.model.box (2*p+2) (G.Y p v)) 2 z)) := by
  rw [step, G.compose, G.runlaw]
  change G.app (G.app (G.app G.B (G.model.box (2*p+2) (G.Y p v))) _) z = _
  rw [G.baa]
  exact G.pre (G.model.box (2*p) (G.comp n (G.P p))) 2 u _

/-- A single law works for every codomain, not just for endomorphisms. -/
theorem preserve {p} (hp : 0 < p) {n v} (hn : G.rig n) (good : (G.blocks p v).Good)
    (t : G.Carrier) :
    G.model.mem (G.model.E (G.arr G.model.L t)) (G.step p n v) := by
  intro u hu z hz
  rw [G.openStep]
  exact hu _ (G.middle hp hn good hz)

theorem feedback {p} (hp : 0 < p) {n v} (hn : G.rig n) (good : (G.blocks p v).Good) :
    G.model.mem (G.model.E (G.model.E G.model.L)) (G.C p (G.step p n v)) := by
  intro t ht
  change (G.model.E G.model.L).val (G.app (G.C p (G.step p n v)) t)
  rw [G.cLaw]
  exact G.preserve hp hn good G.model.L _ (G.model.even ht (p+1) G.model.fixL.symm)

theorem higherX {p} (hp : 0 < p) {n v} (hn : G.rig n) (good : (G.blocks p v).Good) :
    G.model.mem (G.arr (G.model.E G.model.A) (G.model.E (G.model.E G.model.L)))
      (G.X p (G.step p n v)) := by
  intro x hx y hy z hz
  have step := (G.blocks p (G.step p n v)).Xeq x y z
  change G.app (G.app (G.app (G.X p (G.step p n v)) x) y) z = _ at step
  rw [step]
  have ff := G.feedback hp hn good
  exact ff _ (ff _ hy) _ (G.model.power (G.model.oddA hx p) (G.model.same _) (by decide : 2 > 0) hz)

theorem atSecond24 {n v} (hn : G.rig n) (hv : G.rig v) :
    G.model.mem (G.arr (G.model.E G.model.A) (G.model.E (G.model.E G.model.L)))
      (G.X 11 (G.step 11 n v)) :=
  G.higherX (by decide) hn ((G.blocks 11 v).initial hv (G.cLaw 11 v))

end Algebra
end Church.ForestReset
