import Church.ForestOuter

/-! Report 449. Replace a universal type by a closed family of actual
probes. The separator from report 448 passes every one of them. -/
namespace Church.ForestReset.Algebra
variable (G : Algebra) {p : Nat}

theorem diagonal {d} (hd : ∀ x, G.app d x = G.app x x) : G.V.val d := by
  let M := G.model
  refine ⟨M.L, ?_⟩
  intro x hx
  rw [hd]
  have ax := G.lowHigh hx
  change M.mem M.L x at hx
  rw [M.fixL] at hx
  exact M.bot (M.arrow.mp hx x ax) M.L

/-- Each output may choose its own carrier. Here we can name one uniformly. -/
theorem unionX {v} (good : (G.blocks p v).Good) :
    G.model.mem (G.model.E (G.model.E G.V)) (G.X p v) := by
  let M := G.model
  let W := G.blocks p v
  intro x hx y hy
  let s := M.turns p (M.F M.V)
  refine ⟨s, ?_⟩
  intro z hz
  change M.mem s (G.app (G.app (G.app (G.X p v) x) y) z)
  have e := W.Xeq x y z
  change G.app (G.app (G.app (G.X p v) x) y) z = _ at e
  rw [e]
  have h := good (M.bot (good hy) M.V)
  have i := M.stackPre (.plain p) (by decide : 0 < 2)
    (M.power (s := M.V) (t := M.V) (x := x) hx (M.same _)
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) M.R
  exact M.bot (G.append h (M.top (i hz))) _

theorem lastOn (hp : 0 < p) {v z y s} (good : (G.blocks p v).Good)
    (hz : (G.diagram (.plain p)).seeds.val z) (cap : G.model.sub s G.model.A)
    (keep : G.model.mem (G.model.E s) (G.X p v)) (hy : G.model.mem (G.model.E s) y) :
    G.nf (G.app (G.app (G.Y p v) z) y) := by
  let M := G.model
  let q := G.diagram (.plain p)
  let W := G.blocks p v
  have go : M.maps (M.pow z (width p)) (G.arr G.O q.a) q.op :=
    fun _ h => M.power (s := q.op) (t := q.op) hz.1 (M.same _) (width_pos p)
      (M.mono (s := G.O) (t := q.c) q.co (M.same q.a) h)
  exact M.top (W.relayA (p := .plain p) (W.resetX good (M.same _) (M.turnsV hp))
    cap (W.hold (p := .plain p) keep hy) go)

/-- No assumption on the first input, even when it fails to normalize. -/
def Ignores (u : G.T) := ∀ w, G.model.mem (G.model.E G.V) (G.app u w)

theorem ignoresDiagonal {u d} (hd : ∀ x, G.app d x = G.app x x)
    (hu : ∀ b c, G.app (G.app u b) c = d) : G.Ignores u := by
  intro b c _
  change G.V.val (G.app (G.app u b) c)
  rw [hu]
  exact G.diagonal hd

theorem probeOnSeeds (hp : 0 < p) {v u r a} (good : (G.blocks p v).Good)
    (hr : (G.diagram (.plain p)).seeds.val r) (hu : G.Ignores u)
    (ha : G.rig a ∨ ∃ t, a = G.model.box (2*p+2) t) :
    G.nf (G.app (G.app (G.supply p v a) r) u) := by
  let M := G.model
  let q := G.diagram (.plain p)
  change G.nf (G.app (G.app (Nat.repeat (G.app (G.app G.B (G.Y p v))) (width p) a) r) u)
  rw [G.pre]
  rcases ha with h | ⟨t, rfl⟩
  · have nu : G.nf u := G.probe (fun z _ => M.top (hu z))
    exact G.incl (G.append (G.append h
      (q.seeds.property.2 (G.seedPower (p := .plain p) hp q good hr _))) nu)
  · change G.nf (G.app (G.app (G.app G.B (M.box (2*p+1) t)) _) u)
    rw [G.baa]
    have i : 2*width p = 2*width p-1+1 := by have := width_pos p; omega
    rw [i]
    have h := G.seedPower (p := .plain p) hp q good hr (2*width p-1)
    have cap : M.sub (M.E G.V) M.A := M.mono M.lv (fun _ z => M.top z)
    apply G.lastOn hp good h cap (G.unionX good)
    intro w _
    change M.mem (M.E G.V)
      (G.app (Nat.repeat (G.app (G.app G.B (M.box (2*p) t))) 2 u) w)
    rw [G.pre]
    exact hu _

def ProbeReset (p : Nat) (v x : G.T) :=
  ∀ a, G.Probed p a → G.rig (G.model.pow x (width p) (G.supply p v a))

theorem closeProbe (hp : 0 < p) {v x u r} (good : (G.blocks p v).Good) (hr : G.rig r)
    (hu : G.Ignores u) (hx : ∀ a, G.app x a = G.app r (G.app (G.app a r) u)) :
    G.ProbeReset p v x := by
  intro a ha
  have first : G.rig (G.app x (G.supply p v a)) := by
    rw [hx]
    apply G.append hr
    apply G.probeOnSeeds hp good ((G.diagram (.plain p)).seeds.property.1 hr) hu
    rcases ha with h | ⟨t, _, e⟩
    · exact .inl h
    · exact .inr ⟨t, e⟩
  have nu := G.probe (x := u) fun w _ => G.model.top (hu w)
  have f (i) : G.rig (G.model.pow x (i+1) (G.supply p v a)) := by
    induction i with
    | zero => exact first
    | succ i ih =>
      change G.rig (G.app x (G.model.pow x (i+1) (G.supply p v a)))
      rw [hx]
      exact G.append hr (G.incl (G.append (G.append ih (G.incl hr)) nu))
  have e := f (width p-1)
  rw [Nat.sub_add_cancel (width_pos p)] at e
  exact e

variable {k : Nat}

def exactType (k : Nat) (v : G.T) (good : (G.blocks (k+1+2) v).Good) : G.Carrier :=
  let q := G.diagram (.loop k)
  ⟨fun x => G.nf x ∧ q.passes v x ∧ q.swap.passes v x,
    fun _ h => ⟨G.incl h, G.livePasses good (G.rigidLive k h)⟩,
    fun _ h => h.1⟩

theorem liveExact {v} (good : (G.blocks (k+1+2) v).Good) :
    G.sub (G.liveType k) (G.exactType k v good) :=
  fun _ h => ⟨G.liveNormal h, G.livePasses good h⟩

theorem exactLive {v n x} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hx : (G.exactType k v good).val x) :
    (G.liveType k).val (G.app (G.X (k+1+2) (G.step (k+1+2) n v)) x) := by
  let q := G.diagram (.loop k)
  obtain ⟨left, right⟩ := hx.2
  intro y hy
  have swap : q.swap.ready y := ⟨hy.1, fun _ h => ⟨(hy.2 h).2, (hy.2 h).1⟩⟩
  have a := G.observe q hn good right hy
  have b := G.observe q.swap hn good left swap
  exact ⟨fun _ h => ⟨a q.op _ h.1, b q.swap.op _ h.2⟩, a G.H, b G.H⟩

theorem exactRuns {n v x} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hx : (G.exactType k v good).val x) (j : Nat) :
    G.nf (G.model.pow (G.X (k+1+2) (G.step (k+1+2) n v)) j x) := by
  have f : G.model.mem (G.model.E (G.exactType k v good))
      (G.X (k+1+2) (G.step (k+1+2) n v)) :=
    fun _ h => G.liveExact good (G.exactLive hn good h)
  cases j with
  | zero => exact hx.1
  | succ j => exact G.model.top (G.model.power f (G.model.same _) (Nat.succ_pos j) hx)

theorem constantExact {v r u x} (good : (G.blocks (k+1+2) v).Good) (hr : G.rig r)
    (hu : G.Ignores u) (hx : ∀ a, G.app x a = G.app r (G.app (G.app a r) u)) :
    (G.exactType k v good).val x := by
  let q := G.diagram (.loop k)
  have reset := G.closeProbe (Nat.succ_pos _) good hr hu hx
  have nf : G.nf x := by
    apply G.probe
    intro w hw
    rw [hx]
    have nu := G.probe (x := u) fun a _ => G.model.top (hu a)
    exact G.incl (G.append hr (G.incl (G.append (G.append hw (G.incl hr)) nu)))
  exact ⟨nf, fun a h => (G.arr q.test G.H).property.1 (reset a h),
    fun a h => (G.arr q.swap.test G.H).property.1 (reset a h)⟩

theorem separator24 {n v r d u x} (hn : G.rig n) (hv : G.rig v) (hr : G.rig r)
    (hd : ∀ b, G.app d b = G.app b b) (hu : ∀ b c, G.app (G.app u b) c = d)
    (hx : ∀ a, G.app x a = G.app r (G.app (G.app a r) u)) (j : Nat) :
    G.nf (Nat.repeat (G.app (G.X 11 (G.step 11 n v))) j x) := by
  have good := (G.blocks 11 v).initial hv (G.cLaw 11 v)
  exact G.exactRuns (k := 8) hn good (G.constantExact good hr (G.ignoresDiagonal hd hu) hx) j

end Church.ForestReset.Algebra
