import Church.ForestSem

/-! Only the term algebra, the reduction laws and the properties of
rigids and normalizers are supplied here. Build both recursive semantic
types and derive all the open block identities. No quotient by eta. -/
namespace Church.ForestReset

structure Algebra where
  T : Type
  app : T → T → T
  rig : T → Prop
  nf : T → Prop
  incl : ∀ {x}, rig x → nf x
  append : ∀ {x y}, rig x → nf y → rig (app x y)
  probe : ∀ {x}, (∀ z, rig z → nf (app x z)) → nf x
  B : T
  comp : T → T → T
  baa : ∀ a b c, app (app (app B a) b) c = app b (app a (app a c))
  compose : ∀ a b c, app (comp a b) c = app a (app b c)

namespace Algebra
variable (G : Algebra)

def Carrier := {s : G.T → Prop // (∀ ⦃x⦄, G.rig x → s x) ∧ (∀ ⦃x⦄, s x → G.nf x)}
def R : G.Carrier := ⟨G.rig, fun _ h => h, fun _ h => G.incl h⟩
def H : G.Carrier := ⟨G.nf, fun _ h => G.incl h, fun _ h => h⟩
def sub (s t : G.Carrier) := ∀ ⦃x⦄, s.val x → t.val x

def arr (s t : G.Carrier) : G.Carrier :=
  ⟨fun x => ∀ z, s.val z → t.val (G.app x z),
    fun _ h _ a => t.property.1 (G.append h (s.property.2 a)),
    fun _ h => G.probe fun z hz => t.property.2 (h z (s.property.1 hz))⟩

def V : G.Carrier :=
  ⟨fun x => ∃ s, (G.arr s s).val x,
    fun _ h => ⟨G.R, (G.arr G.R G.R).property.1 h⟩,
    fun _ ⟨s, h⟩ => (G.arr s s).property.2 h⟩

def least (f : G.Carrier → G.Carrier) : G.Carrier :=
  ⟨fun x => ∀ s, G.sub (f s) s → s.val x,
    fun _ h s _ => s.property.1 h,
    fun _ h => h G.H (fun _ hx => (f G.H).property.2 hx)⟩

theorem fixed {f : G.Carrier → G.Carrier}
    (mono : ∀ ⦃s t⦄, G.sub s t → G.sub (f s) (f t)) :
    G.least f = f (G.least f) := by
  have pre : G.sub (f (G.least f)) (G.least f) :=
    fun _ h s hs => hs (mono (s := G.least f) (t := s) (fun _ a => a s hs) h)
  exact Subtype.ext (funext fun _ => propext ⟨fun h => h _ (mono pre), fun h => pre h⟩)

theorem pre (g : G.T) (h : Nat) (u z : G.T) :
    G.app (Nat.repeat (G.app (G.app G.B g)) h u) z =
    G.app u (Nat.repeat (G.app g) (2*h) z) := by
  induction h generalizing z with
  | zero => rfl
  | succ h ih =>
    change G.app (G.app (G.app G.B g) _) z = _
    rw [G.baa, ih, Nat.mul_succ]
    suffices hh : ∀ k, Nat.repeat (G.app g) k (G.app g (G.app g z)) =
        Nat.repeat (G.app g) (k+2) z from congrArg (G.app u) (hh _)
    intro k
    induction k with
    | zero => rfl
    | succ _ hk => exact congrArg (G.app g) hk

abbrev model : Model where
  Term := G.T
  Ty := G.Carrier
  app := G.app
  mem := fun s => s.val
  arr := G.arr
  R := G.R
  H := G.H
  arrow := Iff.rfl
  bot := fun h t => t.property.1 h
  top := fun {_ t} h => t.property.2 h
  fresh := fun h => G.probe h
  D := G.app G.B
  pre := fun g h u z _ => G.pre g h u z
  V := G.V
  union := Iff.rfl
  L := G.least fun s => G.arr (G.arr s G.H) G.R
  fixL := G.fixed fun _ _ le _ a x hx => a x (fun y hy => hx y (le hy))

def base {p : Nat} (hp : 0 < p) : Base G.model p := by
  let M := G.model
  let f := fun s => M.S' p (M.arr s M.R)
  have mono : ∀ ⦃s t⦄, G.sub s t → G.sub (f s) (f t) :=
    fun _ _ h => M.mono (M.padMono (M.mono h (M.same _)) p) (M.same _)
  have cap : M.sub (f M.A) M.A := M.qa (M.padL (M.inner (M.same _) _) p)
  exact ⟨hp, G.least f, G.fixed mono, fun _ h => h M.A cap⟩

/-- f composed with j copies of g, with no eta rule at j=0. -/
def post (g : G.T) : Nat → G.T → G.T
| 0, f => f
| j+1, f => post g j (G.comp f g)

theorem postlaw (g : G.T) (j) (f x) :
    G.app (G.post g j f) x = G.app f (Nat.repeat (G.app g) j x) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih => rw [post, ih, G.compose]; rfl

/-- The actual U = (D B)^(m/2) in the word of report 431. -/
def C (p) := Nat.repeat (G.app (G.app G.B G.B)) (p+1)
def X (p) (v) := G.C p (G.app G.B (G.C p v))
def Tm (p) (v) := G.C p (Nat.repeat (G.app G.B) (2*p+3) (G.X p v))
def Y (p) (v) := G.C p (G.app G.B (G.Tm p v))

theorem cLaw (p v x) :
    G.app (G.C p v) x = G.app v (Nat.repeat (G.app G.B) (2*p+2) x) :=
  G.pre G.B (p+1) v x

theorem tLaw (p v y u z) : G.app (G.app (G.app (G.Tm p v) y) u) z =
    G.app u (G.model.pow (G.model.box (2*p+1) (G.X p v)) 4
      (G.model.pow (G.model.box (2*p+1) y) 2 z)) := by
  unfold Tm
  rw [G.cLaw]
  change G.app (G.app (G.app (G.app G.B _) (G.app G.B _)) _) _ = _
  rw [G.baa, G.baa]
  exact G.pre (G.model.box (2*p+1) (G.X p v)) 2 u _

def blocks (p) (v : G.T) : Blocks G.model p where
  f := G.app (G.C p v)
  X := G.X p v
  T := G.app (G.Tm p v)
  Y := G.Y p v
  Xeq := by
    intro x y z
    change G.app (G.app (G.app (G.C p _) _) _) _ = _
    rw [G.cLaw p (G.app G.B (G.C p v)) x, G.baa]
    change G.app (G.app (G.app G.B _) _) _ = _
    rw [G.baa]
    rfl
  Teq := G.tLaw p v
  Yeq := by
    intro x y z a
    change G.app (G.app (G.app (G.app (G.C p _) _) _) _) _ = _
    rw [G.cLaw p (G.app G.B (G.Tm p v)) x, G.baa]
    change G.app (G.app (G.app (G.app G.B _) _) _) _ = _
    rw [G.baa, G.tLaw]
    exact G.pre (G.model.box (2*p) x) 2 z _

def guard (p) (n v) := G.post (G.app G.B (G.Y p v)) (width p) n
def boxed (p v) := Nat.repeat (G.app G.B) (2*p+3) (G.Y p v)

theorem guards (p v) {n} (hn : G.rig n) :
    (G.blocks p v).Guards (G.blocks p (G.guard p n v)) := by
  intro t
  change ∃ n u, G.rig n ∧ G.app (G.C p (G.guard p _ v)) t = G.app n u ∧ _
  rw [G.cLaw, guard, G.postlaw]
  exact ⟨n, _, hn, rfl, fun z => G.pre _ _ _ z⟩

def nest (p : Nat) (n : Nat → G.T) : Nat → G.T
| 0 => n 0
| i+1 => G.guard p (n (i+1)) (nest p n i)

theorem guardedChain {p} (hp : 0 < p) (n : Nat → G.T) (hn : ∀ i, G.rig (n i)) (j) :
    G.nf (G.boxed p (G.nest p n j)) :=
  Blocks.chain (G.base hp) (fun i => G.blocks p (G.nest p n i))
    ((G.blocks p (n 0)).initial (hn 0) (G.cLaw p (n 0)))
    (fun i => G.guards p _ (hn (i+1))) j

theorem at24 {n q} (hn : G.rig n) (hq : G.rig q) :
    G.nf (G.boxed 11 n) ∧ G.nf (G.boxed 11 (G.guard 11 q n)) :=
  nested24 (G.base (by decide)) (G.blocks 11 n) (G.blocks 11 (G.guard 11 q n)) hn (G.cLaw 11 n) (G.guards 11 n hq)

/-- A positive composition power. -/
def run (g : G.T) (j : Nat) := G.post g j g

theorem runlaw (g j x) :
    G.app (G.run g j) x = Nat.repeat (G.app g) (j+1) x :=
  G.postlaw g j g x

def half (p) :=
  let u := G.run (G.app G.B G.B) p
  G.comp (G.run G.B (2*p+2)) (G.comp u (G.comp G.B u))

def P (p) := G.comp (G.half p) (G.half p)

theorem halfLaw (p v) :
    G.app (G.half p) v = Nat.repeat (G.app G.B) (2*p+3) (G.X p v) := by
  simp only [half, G.compose, G.runlaw]
  rfl

theorem blockLaw (p v) : G.app (G.P p) v = G.boxed p v := by
  rw [P, G.compose, G.halfLaw, G.halfLaw]
  rfl

/-- The intermediate type records the condition needed to use P. -/
def safe (p : Nat) : G.Carrier :=
  ⟨fun v => G.nf v ∧ (G.blocks p v).Good,
   fun v h => ⟨G.incl h, (G.blocks p v).initial h (G.cLaw p v)⟩,
   fun _ h => h.1⟩

theorem absorb {p} (hp : 0 < p) {n} (hn : G.rig n) :
    G.model.maps (G.model.pow (G.comp n (G.P p)) (2*(4^p*2))) (G.safe p) G.R := by
  have h : G.model.mem (G.model.arr (G.safe p) G.R) (G.comp n (G.P p)) := by
    apply G.model.arrow.mpr
    intro v hv
    change G.rig (G.app (G.comp n (G.P p)) v)
    rw [G.compose, G.blockLaw]
    exact G.append hn ((G.blocks p v).boxed (G.base hp) hv.2)
  exact G.model.power h (fun _ a => (G.safe p).property.1 a)
    (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))

theorem bridge {p} (hp : 0 < p) {v} (good : (G.blocks p v).Good) :
    G.model.maps (G.model.pow (G.model.box 2 (G.Y p v)) (2*(4^p*1))) G.R (G.safe p) := by
  intro n hn
  let y := G.Y p v
  let u := G.model.pow (G.model.box 2 y) (2*(4^p*1)) n
  have e (z) : G.app u z = G.app n (Nat.repeat (G.app (G.app G.B y)) (width p) z) := by
    have eq : width p = 2*(2*(4^p*1)) := by unfold width; omega
    rw [eq]
    exact G.pre (G.app G.B y) _ n z
  have B := G.base hp
  change G.nf u ∧ (G.blocks p u).Good
  constructor
  · apply G.probe
    intro z hz
    rw [e]
    apply G.incl
    apply G.append hn
    apply G.probe
    intro a ha
    rw [G.pre]
    exact G.incl (G.append hz ((G.blocks p v).base B good ha))
  · apply (G.blocks p v).guard B good
    intro t
    change ∃ n u', G.rig n ∧ G.app (G.C p u) t = G.app n u' ∧ _
    rw [G.cLaw, e]
    exact ⟨n, _, hn, rfl, fun z => G.pre _ _ _ z⟩

def step (p n v) :=
  G.comp (G.boxed p v) (G.run (G.model.box (2*p+1) (G.comp n (G.P p))) 1)

theorem shifted (j k) (t) :
    G.model.box j (G.model.box k t) = G.model.box (k+j) t := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg G.model.D ih

/-- Pass the safe type between two odd lifts of the same height. -/
theorem stepNormal {p} (hp : 0 < p) {n v} (hn : G.rig n) (good : (G.blocks p v).Good) :
    G.nf (G.step p n v) := by
  have left := G.model.liftPre p (by decide : 0 < 1) (G.bridge hp good) G.R
  have right := G.model.liftPre p (by decide : 0 < 2) (G.absorb hp hn) G.R
  rw [G.shifted, show 2+(2*p+1) = 2*p+3 by omega] at left
  apply G.probe
  intro z hz
  rw [step, G.compose, G.runlaw]
  exact G.model.top (left (right (G.model.bot hz _)))

theorem firstStep24 {n v} (hn : G.rig n) (hv : G.rig v) : G.nf (G.step 11 n v) :=
  G.stepNormal (by decide : 0 < 11) hn ((G.blocks 11 v).initial hv (G.cLaw 11 v))

end Algebra
end Church.ForestReset
