import Church.ForestPhase

/-! Reports 444 and 445. The residual test of 442 at level one for all operators
that preserve two particular carriers. The repetition count is arbitrary. -/
namespace Church.ForestReset.Algebra
variable (G : Algebra) {p : Schedule}

def Phase.store {G : Algebra} (q : G.Phase p) := G.model.turns (p.height+1) q.seeds

theorem seedPower (hp : 0 < p.height) (q : G.Phase p) {v} (good : (G.blocks p.height v).Good)
    {z} (hz : q.seeds.val z) (j : Nat) :
    q.seeds.val (G.model.pow (G.Y p.height v) j z) := by
  induction j with
  | zero => exact hz
  | succ j ih => exact G.phaseY hp q good _ ih

theorem seedBridge (hp : 0 < p.height) (q : G.Phase p) {v} (good : (G.blocks p.height v).Good) :
    G.model.maps (G.model.pow (G.model.box 2 (G.Y p.height v)) (4^p.height*2))
      (G.model.turn q.seeds) (G.safe p.height) := by
  intro n hn
  let M := G.model
  let y := G.Y p.height v
  let u := M.pow (M.box 2 y) (4^p.height*2) n
  have e (z) : G.app u z = G.app n (Nat.repeat (G.app (G.app G.B y)) (width p.height) z) := by
    have eq : width p.height = 2*(4^p.height*2) := by unfold width; omega
    rw [eq]
    exact G.pre (G.app G.B y) _ n z
  change G.nf u ∧ (G.blocks p.height u).Good
  constructor
  · apply G.probe
    intro z hz
    rw [e]
    apply G.incl
    apply hn
    intro a ha
    change G.nf (G.app _ a)
    rw [G.pre]
    exact G.incl (G.append hz (q.seeds.property.2 (G.seedPower hp q good ha _)))
  · intro t ht
    change G.rig (G.app (G.C p.height u) t)
    rw [G.cLaw, e]
    apply hn
    intro z hz
    change G.nf (G.app _ z)
    rw [G.pre]
    apply G.probe
    intro r hr
    change G.nf (G.app (G.app (G.app G.B (M.box (2*p.height+1) t)) _) r)
    rw [G.baa]
    have i : 2*width p.height = 2*width p.height-1+1 := by have := width_pos p.height; omega
    rw [i]
    exact G.phaseLast hp q good (G.seedPower hp q good hz _) (Blocks.finalArg (G.base hp) ht hr)

theorem deepMiddle (hp : 0 < p.height) (q : G.Phase p) {n v} (hn : G.rig n)
    (good : (G.blocks p.height v).Good) :
    G.model.maps (fun z =>
      G.model.pow (G.model.box (2*p.height) (G.comp n (G.P p.height))) 4
        (G.model.pow (G.model.box (2*p.height+2) (G.Y p.height v)) 2 z)) q.store
      (G.model.turns (p.height+1) G.R) := by
  let M := G.model
  have a := G.absorb hp hn
  rw [show 2*(4^p.height*2) = 4^p.height*4 by omega] at a
  have left := M.turnsLift p.height (by decide : 0 < 2) (G.seedBridge hp q good)
  rw [G.shifted, Nat.add_comm 2] at left
  have right := M.turnsLift p.height (by decide : 0 < 4) a
  have shift (t) : M.turns p.height (M.turn t) = M.turns (p.height+1) t := by
    unfold Model.turns
    generalize p.height = j
    induction j with
    | zero => rfl
    | succ j ih => exact congrArg M.turn ih
  rw [shift] at left
  conv => rhs; rw [← shift]
  have sub : M.sub M.R (M.turn M.R) := fun _ h => M.bot h _
  exact fun _ h => M.turnsMono sub p.height (right (left h))

/-- The box result only needs the orbit of the parameter on rigids. -/
theorem enter (hp : 0 < p.height) (q : G.Phase p) {n v y} (hn : G.rig n)
    (good : (G.blocks p.height v).Good)
    (e : G.model.maps (G.model.pow y (width p.height)) G.R q.seeds) :
    G.model.mem (G.model.E q.store) (G.app (G.C p.height (G.step p.height n v)) y) := by
  let M := G.model
  have lift := M.turnsLift (p.height+1) (g := y) (by decide : 0 < 1)
    (by rw [Nat.mul_one, Nat.pow_succ]; exact e :
      M.maps (M.pow y (4^(p.height+1)*1)) G.R q.seeds)
  rw [Nat.mul_succ] at lift
  intro z hz
  change q.store.val (G.app (G.app (G.C p.height (G.step p.height n v)) y) z)
  rw [G.cLaw, G.openStep]
  exact lift (G.deepMiddle hp q hn good hz)

theorem reenter (hp : 0 < p.height) (q : G.Phase p) {y}
    (hy : G.model.mem (G.model.E q.store) y) :
    G.model.maps (G.model.pow y (width p.height)) G.R q.seeds :=
  fun _ h => G.folded hp q
    (G.model.power hy (G.model.same _) (width_pos p.height) (q.store.property.1 h))

theorem rigidLift (q : G.Phase p) {r} (hr : G.rig r) :
    G.model.mem (G.model.E q.store) (G.model.box (2*p.height+1) r) := by
  let M := G.model
  have h : M.mem (M.E (M.turn q.seeds)) (M.D r) :=
    M.liftD (M.bot hr (M.E (M.arr q.seeds M.H))) M.R
  suffices hh : ∀ j, M.mem (M.E (M.turns (j+1) q.seeds)) (M.box (2*j+1) r) from hh p.height
  intro j
  induction j with
  | zero => exact h
  | succ j ih =>
    rw [Nat.mul_succ, show 2*j+2+1 = 2*j+1+2 by omega]
    exact M.liftD (M.liftD ih M.H) M.R

theorem initialX (hp : 0 < p.height) (q : G.Phase p) {n v r y} (hn : G.rig n)
    (good : (G.blocks p.height v).Good) (hr : G.rig r)
    (e : G.model.maps (G.model.pow y (width p.height)) G.R q.seeds) :
    G.model.mem (G.model.E q.store) (G.app (G.app (G.X p.height (G.step p.height n v)) r) y) := by
  have ff := G.enter hp q hn good (G.reenter hp q (G.enter hp q hn good e))
  intro z hz
  have eq := (G.blocks p.height (G.step p.height n v)).Xeq r y z
  change G.app (G.app (G.app (G.X p.height (G.step p.height n v)) r) y) z = _ at eq
  rw [eq]
  exact ff _ (G.model.power (G.rigidLift q hr) (G.model.same _) (by decide : 2 > 0) hz)

/-- The two domains that an insertion must preserve. -/
def Phase.compatible {G : Algebra} (q : G.Phase p) (t : G.T) :=
  G.model.mem (G.model.E (G.arr q.op G.H)) t ∧
  G.model.mem (G.model.E (G.arr q.swap.op G.H)) t

theorem climb {s t} (e : G.model.mem (G.model.E s) t) (j) :
    G.model.mem (G.model.E (G.model.turns j s)) (G.model.box (2*j) t) := by
  induction j with
  | zero => exact e
  | succ j ih =>
    rw [Nat.mul_succ]
    exact G.model.liftD (G.model.liftD ih G.H) G.R

theorem insertOne (hp : 0 < p.height) (q : G.Phase p) {t}
    (ht : G.model.mem (G.model.E (G.arr q.swap.op G.H)) t) :
    G.model.mem (G.model.E q.level) (G.model.box (2*p.height+2) t) := by
  let M := G.model
  have e : M.mem (M.E (M.stack p q.swap.op)) (M.box (2*p.height-1) t) := by
    have dt := M.liftD ht M.R
    cases p with
    | plain i =>
      cases i with
      | zero => exact False.elim (Nat.lt_irrefl 0 hp)
      | succ i =>
        have hh := G.climb dt i
        have shift : ∀ j, M.turns j (M.turn q.swap.op) = M.turns (j+1) q.swap.op := by
          intro j
          induction j with
          | zero => rfl
          | succ _ ih => exact congrArg M.turn ih
        rw [Schedule.height, Model.stack, ← shift, show 2*(i+1)-1 = 1+2*i by omega, ← G.shifted]
        exact hh
    | tuned i b =>
      have d3 := M.liftD (M.liftD (M.liftD ht (M.outTy b)) M.L) (M.E M.L)
      have hh := G.climb d3 (i+1)
      rw [Schedule.height, Model.stack, show 2*(i+1+2)-1 = 3+2*(i+1) by omega, ← G.shifted]
      exact hh
  have c : M.mem (M.E q.c) (M.box (2*p.height) t) := by
    rw [q.left, show 2*p.height = 2*p.height-1+1 by omega]
    exact M.liftD e M.L
  exact M.liftD (M.liftD c q.a) q.op

theorem insert (hp : 0 < p.height) (q : G.Phase p) {t} (ht : q.compatible t) :
    G.model.mem (G.model.E q.seeds) (G.model.box (2*p.height+2) t) :=
  fun _ h => ⟨G.insertOne hp q ht.2 _ h.1, G.insertOne hp q.swap ht.1 _ h.2⟩

theorem suppliedSeed (hp : 0 < p.height) (q : G.Phase p) {v t}
    (good : (G.blocks p.height v).Good) (ht : q.compatible t) :
    G.model.mem (G.model.E q.seeds) (G.supply p.height v (G.model.box (2*p.height+2) t)) := by
  intro z hz
  change q.seeds.val (G.app (Nat.repeat (G.app (G.app G.B (G.Y p.height v))) (width p.height) _) z)
  rw [G.pre]
  exact G.insert hp q ht _ (G.seedPower hp q good hz _)

theorem mixed (hp : 0 < p.height) (q : G.Phase p) {n v r t}
    (hn : G.rig n) (good : (G.blocks p.height v).Good) (hr : G.rig r)
    (ht : q.compatible t) (j : Nat) (hj : 0 < j) :
    G.model.mem (G.model.E q.store)
      (G.model.pow (G.app (G.X p.height (G.step p.height n v)) r) j
        (G.supply p.height v (G.model.box (2*p.height+2) t))) := by
  cases j with
  | zero => omega
  | succ j =>
    induction j with
    | zero =>
      have e := G.suppliedSeed hp q good ht
      exact G.initialX hp q hn good hr (fun _ z =>
        G.model.power e (G.model.same _) (width_pos p.height) (q.seeds.property.1 z))
    | succ j ih =>
      exact G.initialX hp q hn good hr (G.reenter hp q (ih (by omega)))

/-- The test at i=1 from report 442, restricted to the two arrows. -/
theorem firstResidual (hp : 0 < p.height) (q : G.Phase p) {n v r t}
    (hn : G.rig n) (good : (G.blocks p.height v).Good) (hr : G.rig r) (ht : q.compatible t) :
    G.model.mem G.model.A
      (G.model.pow (G.app (G.X p.height (G.step p.height n v)) r) (width p.height)
        (G.supply p.height v (G.model.box (2*p.height+2) t))) := by
  have mixed := G.mixed hp q hn good hr ht _ (width_pos p.height)
  have low (s : G.Phase p) : G.model.sub G.model.L s.level := by
    have ll : G.sub G.model.L s.a := by rw [s.ra]; exact G.rowLow p _
    have c : G.model.sub G.model.L s.c := fun _ h => s.ca (ll h)
    exact G.model.inner (G.model.mono c (fun _ h => G.model.top h)) _
  have lo : G.model.sub G.model.L q.store :=
    G.model.turnsL (s := q.seeds) (fun _ h => ⟨low q h, low q.swap h⟩) (p.height+1)
  exact G.model.mono lo (fun _ a => G.model.top a) mixed

theorem universal {t : G.T} (h : ∀ s, G.model.mem (G.model.E s) t) (q : G.Phase p) :
    q.compatible t := ⟨h _, h _⟩

theorem boxUniversal {t : G.T} (h : ∀ s, G.model.mem (G.model.E s) t) (q : G.Phase p) :
    q.compatible (G.model.D t) := ⟨G.model.liftD (h _) G.H, G.model.liftD (h _) G.H⟩

theorem at24Insert {n v r t : G.T} (hn : G.rig n) (hv : G.rig v)
    (hr : G.rig r) (ht : (G.diagram (.plain 11)).compatible t) :
    G.model.mem G.model.A
      (G.model.pow (G.app (G.X 11 (G.step 11 n v)) r) 16777216
        (G.supply 11 v (G.model.box 24 t))) :=
  G.firstResidual (p := .plain 11) (by decide : 0 < 11) (G.diagram (.plain 11)) hn
    ((G.blocks 11 v).initial hv (G.cLaw 11 v)) hr ht

end Church.ForestReset.Algebra
