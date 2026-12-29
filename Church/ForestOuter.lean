import Church.ForestOrbit

/-! Report 448. The same invariant is usable under the next two blocks. -/
namespace Church.ForestReset.Algebra
variable (G : Algebra) {k : Nat}

def liveType (k : Nat) : G.Carrier :=
  ⟨(G.diagram (.loop k)).live, fun _ h => G.rigidLive k h, fun _ h => G.liveNormal h⟩

def postType (k : Nat) : G.Carrier :=
  let q := G.diagram (.loop k)
  ⟨q.post, fun _ h => ⟨G.model.bot h (G.model.E q.seeds), G.model.bot h (G.model.E q.test),
    G.model.bot h (G.model.E q.swap.test)⟩, fun _ h => G.model.top h.1⟩

def lane (k : Nat) (s t) := G.arr (G.model.turns (k+1+2) (G.arr (G.liveType k) s)) t

theorem intoLane (k) (s) : G.sub (G.liveType k) (G.lane k s (G.postType k)) := by
  intro x hx y hy
  let q := G.diagram (.loop k)
  have e : G.model.mem (G.model.E G.R) y :=
    fun _ h => hy _ ((G.arr (G.model.turns (k+2) (G.arr (G.liveType k) s)) G.H).property.1 h)
  exact hx _ ⟨G.model.top e, fun _ h => q.seeds.property.1
    (G.model.power e (G.model.same _) (width_pos _) h)⟩

theorem outerT {n v y} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k)) (s t) :
    let p := k+1+2
    G.model.mem (G.model.E (G.lane k s t)) ((G.blocks p (G.step p n v)).T y) := by
  intro p
  let M := G.model
  let W := G.blocks p (G.step p n v)
  have h : M.mem (M.E (G.liveType k)) W.X := fun _ e => G.nextLive hn good e
  have f : M.maps (M.pow y (2*(4^p*2))) (G.liveType k) (G.liveType k) := by
    rw [show 2*(4^p*2) = width p by unfold width; omega]
    exact hy
  have a := M.stackPre (.plain p) (by decide : 0 < 2) f s
  have b := M.stackPre (.plain p) (by decide : 0 < 4)
    (M.power h (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) s
  intro z hz u hu
  change t.val (M.app (M.app (W.T y) z) u)
  rw [W.Teq]
  exact hz _ (b (a hu))

theorem runsT {n v y z} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k))
    (hz : G.rig z) (j : Nat) :
    let p := k+1+2
    G.nf (G.model.pow ((G.blocks p (G.step p n v)).T y) j z) := by
  intro p
  have e := G.outerT hn good hy G.R G.R
  cases j with
  | zero => exact G.incl hz
  | succ i => exact G.model.top (G.model.power e (G.model.same _) (Nat.succ_pos i)
      ((G.lane k G.R G.R).property.1 hz))

theorem outerY {n v x y s t} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k))
    (hx : G.model.maps (G.model.pow x (width (k+1+2))) (G.arr (G.liveType k) s) t)
    (b c : G.Carrier) :
    let p := k+1+2
    let l := G.lane k b (G.postType k)
    G.model.mem (G.arr (G.arr (G.model.turns p t) c)
      (G.arr (G.model.turns p (G.arr l s)) c))
      (G.app (G.app (G.Y p (G.step p n v)) x) y) := by
  intro p l
  let M := G.model
  let W := G.blocks p (G.step p n v)
  have h : M.mem (M.E (G.liveType k)) W.X := fun _ e => G.nextLive hn good e
  have ty := G.outerT hn good hy b (G.postType k)
  have a := M.stackPre (.plain p) (by decide : 0 < 2)
    (M.power ty (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) s
  have f : M.maps (M.pow W.X (2*(4^p*4))) (G.liveType k) l :=
    fun _ e => G.intoLane k b
      (M.power h (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))) e)
  have d := M.stackPre (.plain p) (by decide : 0 < 4) f s
  have e := M.turnsLift p (by decide : 0 < 4) hx
  intro z hz u hu
  change c.val (M.app (M.app (M.app (M.app W.Y x) y) z) u)
  rw [W.Yeq]
  exact hz _ (e (d (a hu)))

theorem outerY24 {n v r} (hn : G.rig n) (hv : G.rig v) (hr : G.rig r) :
    G.nf (G.app (G.Y 11 (G.step 11 n v)) r) := by
  have good := (G.blocks 11 v).initial hv (G.cLaw 11 v)
  apply G.probe
  intro y hy
  have e (z) {u} (hu : G.rig u) : G.model.maps (G.model.pow u (width 11)) z z :=
    G.model.power (G.model.bot hu (G.model.E z)) (G.model.same _) (width_pos 11)
  exact G.model.top (G.outerY (k := 8) hn good (e (G.liveType 8) hy)
    (e (G.arr (G.liveType 8) G.H) hr) G.H G.H)

end Church.ForestReset.Algebra
