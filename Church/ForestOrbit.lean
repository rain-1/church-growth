import Church.ForestGate

/-! Report 446. Track the result on both a phase and its enlargement.
All positive iterates of the inner operator satisfy the same rule. -/
namespace Church.ForestReset
namespace Model
variable (M : Model)

/-- The last 2p arrows of a phase observation, with p = k+3.
The omitted three inner codomains are H,H,L. -/
def shell (k : Nat) (a t s) :=
  M.arr (M.arr (M.Q (M.turns (k+1) (M.arr s (M.E M.L)))) a) t

theorem boxFront (j : Nat) (g) : M.box (j+1) g = M.box j (M.D g) := by
  induction j with
  | zero => rfl
  | succ j ih => exact congrArg M.D ih

theorem factor (k h : Nat) : 4^(k+1+2)*h = 2*(4^(k+1)*(2*(2*(2*h)))) := by
  rw [Nat.pow_add, show 4^2 = 2*2*2*2 by decide]
  ac_rfl

theorem shellLift (k : Nat) (a t) {g h s u} (pos : 0 < h)
    (e : M.maps (M.pow g (4^(k+1+2)*h)) s u) :
    M.maps (M.pow (M.box (2*(k+1+2)) g) h) (M.shell k a t s) (M.shell k a t u) := by
  rw [factor] at e
  have pos2 := Nat.mul_pos (by decide : 0 < 2) pos
  have pos4 := Nat.mul_pos (by decide : 0 < 2) pos2
  have pos8 := Nat.mul_pos (by decide : 0 < 2) pos4
  have i := M.flip (Nat.mul_pos (Nat.pow_pos (by decide)) pos8) e (M.E M.L)
  have f := M.turnsLift (k+1) pos8 i
  rw [← M.boxFront] at f
  rw [show 2*(k+1+2) = 2*(k+1)+1+1+1+1 by omega]
  exact M.flip pos (M.flip pos2 (M.flip pos4 f M.L) a) t

theorem shellPair (k : Nat) (a t) {g f h s u} (pos : 0 < h)
    (e : M.maps (fun z => M.pow g (4^(k+1+2)*h) (M.pow f (4^(k+1+2)*h) z)) s u) :
    M.maps (fun z => M.pow (M.box (2*(k+1+2)) g) h (M.pow (M.box (2*(k+1+2)) f) h z))
      (M.shell k a t s) (M.shell k a t u) := by
  rw [factor] at e
  have pos2 := Nat.mul_pos (by decide : 0 < 2) pos
  have pos4 := Nat.mul_pos (by decide : 0 < 2) pos2
  have pos8 := Nat.mul_pos (by decide : 0 < 2) pos4
  have i := M.flipPair (Nat.mul_pos (Nat.pow_pos (by decide)) pos8) e (M.E M.L)
  have l := M.turnsPair (k+1) pos8 i
  rw [← M.boxFront, ← M.boxFront] at l
  rw [show 2*(k+1+2) = 2*(k+1)+1+1+1+1 by omega]
  exact M.flipPair pos (M.flipPair pos2 (M.flipPair pos4 l M.L) a) t

end Model

namespace Algebra
variable (G : Algebra) {k : Nat}

/-- The two types differ only at the outermost arrow result. -/
def Phase.test {G : Algebra} (q : G.Phase (.loop k)) := G.arr q.op G.H

theorem unwrap (q : G.Phase (.loop k)) (t) :
    G.arr q.op t = G.model.shell k q.a t (G.model.Q (G.arr q.swap.test G.H)) := by
  unfold Phase.op
  rw [q.left]
  rfl

def softSafe (p : Nat) (hp : 0 < p) : G.Carrier :=
  ⟨fun u => G.nf u ∧ G.SoftGuard p u, fun u hu => ⟨G.incl hu, fun _ ht =>
    G.model.bot ((G.blocks p u).initial hu (G.cLaw p u)
      (G.model.turnsV (t := G.arr (G.floorType p) G.O) hp ht)) _⟩,
    fun _ h => h.1⟩

theorem softAbsorb {p} (hp : 0 < p) {n} (hn : G.rig n) :
    G.model.maps (G.model.pow (G.comp n (G.P p)) (4^p*4)) (G.softSafe p hp) G.R := by
  have h : G.model.mem (G.arr (G.softSafe p hp) G.R) (G.comp n (G.P p)) := by
    intro v hv
    change G.rig (G.app (G.comp n (G.P p)) v)
    rw [G.compose]
    exact G.append hn (G.softBox hv.2)
  exact G.model.power h (fun _ e => (G.softSafe p hp).property.1 e) (width_pos p)

/-- The extra observation on op → H is what renews the bridge. -/
def Phase.post {G : Algebra} (q : G.Phase (.loop k)) (z : G.T) :=
  G.model.mem (G.model.E q.seeds) z ∧
  G.model.mem (G.model.E q.test) z ∧ G.model.mem (G.model.E q.swap.test) z

def Phase.ready {G : Algebra} (q : G.Phase (.loop k)) (y : G.T) :=
  G.nf y ∧ G.model.maps (G.model.pow y (width (k+1+2))) G.R q.seeds

def Phase.live {G : Algebra} (q : G.Phase (.loop k)) (x : G.T) :=
  ∀ y, q.ready y → q.post (G.app x y)

theorem readyOfSeed (q : G.Phase (.loop k)) {y}
    (hy : G.model.mem (G.model.E q.seeds) y) : q.ready y :=
  ⟨G.model.top hy, fun _ h => G.model.power hy (G.model.same _) (width_pos _) (q.seeds.property.1 h)⟩

theorem repeatLive (q : G.Phase (.loop k)) {x y}
    (hx : q.live x) (hy : q.ready y) {j : Nat} (hj : 0 < j) :
    q.post (G.model.pow x j y) := by
  cases j with
  | zero => omega
  | succ i =>
    induction i with
    | zero => exact hx y hy
    | succ i ih => exact hx _ (G.readyOfSeed q (ih (by omega)).1)

def Probed (p : Nat) (a : G.T) :=
  G.rig a ∨ ∃ t, (G.gate p).val t ∧ a = G.model.box (2*p+2) t

theorem readyProbe {a v} (good : (G.blocks (k+1+2) v).Good) (ha : G.Probed (k+1+2) a) :
    (G.diagram (.loop k)).ready (G.supply (k+1+2) v a) := by
  let q := G.diagram (.loop k)
  have hp : 0 < (Schedule.loop k).height := Nat.succ_pos _
  apply G.readyOfSeed q
  rcases ha with h | ⟨t, ht, rfl⟩
  · intro z hz
    change q.seeds.val (G.app (Nat.repeat (G.app (G.app G.B (G.Y (k+1+2) v)))
      (width (k+1+2)) a) z)
    rw [G.pre]
    exact q.seeds.property.1 (G.append h (q.seeds.property.2 (G.seedPower hp q good hz _)))
  · exact G.suppliedSeed hp q good (G.tunedCompatible true ht)

/-- This condition on the actual probes suffices for one application of X'. -/
def Phase.passes {G : Algebra} (q : G.Phase (.loop k)) (v x : G.T) :=
  ∀ a, G.Probed (k+1+2) a →
    (G.arr q.test G.H).val (G.model.pow x (width (k+1+2)) (G.supply (k+1+2) v a))

theorem livePasses {v x} (good : (G.blocks (k+1+2) v).Good)
    (hx : (G.diagram (.loop k)).live x) :
    (G.diagram (.loop k)).passes v x ∧ (G.diagram (.loop k)).swap.passes v x := by
  let q := G.diagram (.loop k)
  have e (a) (ha : G.Probed (k+1+2) a) :=
    G.repeatLive q hx (G.readyProbe good ha) (width_pos (k+1+2))
  exact ⟨fun a h z hz => q.test.property.2 ((e a h).2.1 z hz),
    fun a h z hz => q.swap.test.property.2 ((e a h).2.2 z hz)⟩

theorem renew (q : G.Phase (.loop k)) {v x} (hx : q.passes v x) :
    let p := k+1+2
    G.model.maps (fun z => G.model.pow (G.model.box 2 (G.Y p v)) (4^p*2)
      (G.model.pow (G.model.D x) (4^p*2) z)) (G.model.Q (G.arr q.test G.H))
      (G.softSafe p (Nat.succ_pos _)) := by
  intro p z hz
  let M := G.model
  let y := G.Y p v
  let u := M.pow (M.box 2 y) (4^p*2) (M.pow (M.D x) (4^p*2) z)
  have act (a) (ha : G.Probed p a) : M.mem M.L (G.app u a) := by
    have e : G.app u a = G.app z (M.pow x (width p) (G.supply p v a)) := by
      have eq : width p = 2*(4^p*2) := by unfold width; omega
      unfold supply
      rw [eq]
      exact (G.pre (G.app G.B y) _ _ a).trans (G.pre x _ z _)
    rw [e]
    exact hz _ (hx a ha)
  change G.nf u ∧ G.SoftGuard p u
  constructor
  · exact G.probe fun a ha => M.top (act a (.inl ha))
  · intro t ht
    change M.mem M.L (G.app (G.C p u) t)
    rw [G.cLaw]
    exact act _ (.inr ⟨t, ht, rfl⟩)

/-- The outermost codomain is arbitrary. Using q.op gives one
phase endomorphism. Using H recovers the missing test for the next step. -/
theorem observe (q : G.Phase (.loop k)) {n v x y} (hn : G.rig n)
    (good : (G.blocks (k+1+2) v).Good) (hx : q.swap.passes v x) (hy : q.ready y)
    (t : G.Carrier) :
    let p := k+1+2
    G.model.mem (G.model.E (G.arr q.op t))
      (G.app (G.app (G.X p (G.step p n v)) x) y) := by
  intro p
  let M := G.model
  have hp : 0 < (Schedule.loop k).height := Nat.succ_pos _
  let f := G.C p (G.step p n v)
  have sup : M.maps (M.pow (G.app f y) (width p)) G.R q.swap.test := by
    have e := G.reenter hp q (G.enter hp q hn good hy.2)
    exact fun _ h _ z => q.swap.op.property.2 ((e h).2 _ z)
  have b := M.shellPair k q.a t (by decide : 0 < 2) (G.renew q.swap hx)
  have shift : M.box (2*p) (M.D x) = M.box (2*p+1) x :=
    (G.shifted (2*p) 1 x).trans (by rw [Nat.add_comm 1])
  rw [G.shifted, Nat.add_comm 2, shift] at b
  have a := M.shellLift k q.a t (by decide : 0 < 4)
    (G.softAbsorb (Nat.succ_pos (k+1+1)) hn)
  have l : M.maps (M.pow (M.box 2 (G.app f y)) (4^p*1)) G.R
      (M.Q (G.arr q.swap.test G.H)) := by
    have e : M.maps (M.pow (G.app f y) (2*(2*(4^p*1)))) G.R q.swap.test := by
      rw [show 2*(2*(4^p*1)) = width p by unfold width; omega]
      exact sup
    have pos : 0 < 4^p*1 := Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)
    have h := M.flip pos (M.flip (Nat.mul_pos (by decide) pos) e M.H) M.L
    exact fun _ z => h (M.bot z _)
  have c := M.shellLift k q.a t (by decide : 0 < 1) l
  rw [G.shifted, Nat.add_comm 2] at c
  rw [G.unwrap]
  intro z hz
  have eq := (G.blocks p (G.step p n v)).Xeq x y z
  change G.app (G.app (G.app (G.X p (G.step p n v)) x) y) z = _ at eq
  rw [eq]
  change (M.shell k q.a t (M.Q (G.arr q.swap.test G.H))).val
    (G.app (G.app (G.C p (G.step p n v)) (G.app f y)) _)
  rw [G.cLaw, G.openStep]
  exact c (a (b hz))

theorem nextLive {n v x} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hx : (G.diagram (.loop k)).live x) :
    (G.diagram (.loop k)).live (G.app (G.X (k+1+2) (G.step (k+1+2) n v)) x) := by
  let q := G.diagram (.loop k)
  obtain ⟨left, right⟩ := G.livePasses good hx
  intro y hy
  have swap : q.swap.ready y := ⟨hy.1, fun _ h => ⟨(hy.2 h).2, (hy.2 h).1⟩⟩
  have a := G.observe q hn good right hy
  have b := G.observe q.swap hn good left swap
  exact ⟨fun _ h => ⟨a q.op _ h.1, b q.swap.op _ h.2⟩, a G.H, b G.H⟩

theorem rigidLive (k : Nat) {r} (hr : G.rig r) : (G.diagram (.loop k)).live r := by
  let q := G.diagram (.loop k)
  intro y hy
  have f := G.append hr hy.1
  exact ⟨G.model.bot f (G.model.E q.seeds), G.model.bot f (G.model.E q.test),
    G.model.bot f (G.model.E q.swap.test)⟩

theorem liveNormal {x} (hx : (G.diagram (.loop k)).live x) : G.nf x := by
  let q := G.diagram (.loop k)
  apply G.probe
  intro r hr
  exact G.model.top (hx r (G.readyOfSeed q (G.model.bot hr _))).1

theorem liveRuns {n v r} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hr : G.rig r) (j : Nat) :
    (G.diagram (.loop k)).live
      (G.model.pow (G.X (k+1+2) (G.step (k+1+2) n v)) j r) := by
  induction j with
  | zero => exact G.rigidLive k hr
  | succ j ih => exact G.nextLive hn good ih

theorem liveEnters {v x} (good : (G.blocks (k+1+2) v).Good)
    (hx : (G.diagram (.loop k)).live x) : G.Enters (k+1+2) v x := by
  let q := G.diagram (.loop k)
  have low : G.sub G.model.L q.test :=
    G.model.inner (s := q.op) (G.model.mono (s := q.c) (t := G.model.L)
      (u := q.a) (v := G.H) (fun _ z => q.ca (by rw [q.ra]; exact G.rowLow _ _ z))
      (fun _ z => G.model.top z)) G.H
  intro a ha z hz
  exact (G.livePasses good hx).1 a ha _ (low hz)

theorem orbitX {n v r} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hr : G.rig r) (j : Nat) :
    G.model.mem (G.model.E (G.model.E G.model.L))
      (G.model.pow (G.X (k+1+2) (G.step (k+1+2) n v)) j r) := by
  cases j with
  | zero => exact G.model.bot hr _
  | succ i =>
    exact G.gateX (Nat.succ_pos _) hn good (G.liveEnters good (G.liveRuns hn good hr i))

theorem orbit24 {n v r} (hn : G.rig n) (hv : G.rig v) (hr : G.rig r) (j : Nat) :
    G.nf (Nat.repeat (G.app (G.X 11 (G.step 11 n v))) j r) :=
  G.model.top (G.orbitX (k := 8) hn ((G.blocks 11 v).initial hv (G.cLaw 11 v)) hr j)

/-- The input carrier is uniform in the parameters at one height. -/
theorem mixedOrbit {r} (hr : G.rig r) (n v : Nat → G.T)
    (hn : ∀ i, G.rig (n i)) (hv : ∀ i, (G.blocks (k+1+2) (v i)).Good)
    (xs : Nat → G.T) (zero : xs 0 = r)
    (step : ∀ i, xs (i+1) =
      G.app (G.X (k+1+2) (G.step (k+1+2) (n i) (v i))) (xs i)) (j : Nat) :
    G.nf (xs j) := by
  apply G.liveNormal (k := k)
  induction j with
  | zero => rw [zero]; exact G.rigidLive k hr
  | succ i ih => rw [step]; exact G.nextLive (hn i) (hv i) ih

theorem third24 {n v r} (hn : G.rig n) (hv : G.rig v) (hr : G.rig r) :
    let x := G.X 11 (G.step 11 n v)
    G.nf (G.app x (G.app x (G.app x r))) :=
  G.orbit24 hn hv hr 3

end Algebra
end Church.ForestReset
