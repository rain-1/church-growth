import Church.ForestProbes

/-! Report 450. Transport the test arguments of Y' using the ordinary
two-phase diagram inside the newer one. -/
namespace Church.ForestReset
namespace Model
variable (M : Model)

/-- The last 2p-1 arrows in an endomorphism of a phase operator. -/
def rim (k : Nat) (a t s) :=
  M.arr (M.arr (M.Q (M.turns (k+1) s)) a) t

theorem rimLift (k : Nat) (a t) {g h s u} (pos : 0 < h)
    (e : M.maps (M.pow g (4^(k+1)*(2*(2*(2*h))))) s u) :
    M.maps (M.pow (M.box (2*(k+1)+3) g) h) (M.rim k a t u) (M.rim k a t s) := by
  have pos2 := Nat.mul_pos (by decide : 0 < 2) pos
  have pos4 := Nat.mul_pos (by decide : 0 < 2) pos2
  have pos8 := Nat.mul_pos (by decide : 0 < 2) pos4
  have l := M.turnsLift (k+1) pos8 e
  exact M.flip pos (M.flip pos2 (M.flip pos4 l M.L) a) t

theorem faceLift (k : Nat) (a t) {g h s u} (pos : 0 < h)
    (e : M.maps (M.pow g (4^(k+1+2)*h)) s u) :
    M.maps (M.pow (M.box (2*(k+1+2)) g) h)
      (M.rim k a t (M.F s)) (M.rim k a t (M.F u)) := by
  rw [factor] at e
  have pos2 := Nat.mul_pos (by decide : 0 < 2) pos
  have pos4 := Nat.mul_pos (by decide : 0 < 2) pos2
  have pos8 := Nat.mul_pos (by decide : 0 < 2) pos4
  have i := M.flip (Nat.mul_pos (Nat.pow_pos (by decide)) pos8) e M.R
  have f := M.rimLift k a t pos i
  rw [← M.boxFront] at f
  exact f

def middle (k : Nat) (a s) := M.turn (M.arr (M.Q (M.turns (k+1) s)) a)

theorem middlePre (k : Nat) (a) {g h s u} (pos : 0 < h)
    (e : M.maps (M.pow g (2*(4^(k+1+2)*h))) s u) :
    M.maps (M.pow (M.box (2*(k+1+2)+1) g) h)
      (M.middle k a (M.arr u M.H)) (M.middle k a (M.arr s M.H)) := by
  rw [M.boxFront]
  have i := M.flip (Nat.mul_pos (Nat.pow_pos (by decide)) pos) e M.H
  rw [factor] at i
  have pos2 := Nat.mul_pos (by decide : 0 < 2) pos
  have pos4 := Nat.mul_pos (by decide : 0 < 2) pos2
  have pos8 := Nat.mul_pos (by decide : 0 < 2) pos4
  have pos16 := Nat.mul_pos (by decide : 0 < 2) pos8
  rw [Nat.mul_left_comm 2] at i
  have l := M.turnsLift (k+1) pos16 i
  exact M.flip pos (M.flip pos2 (M.flip pos4 (M.flip pos8 l M.L) a) M.H) M.R

end Model

namespace Algebra
variable (G : Algebra) {k : Nat}

def plain (k) := G.diagram (.plain (k+1+2))
def Phase.port {G : Algebra} (q : G.Phase (.plain (k+1+2))) :=
  G.arr (G.model.turn q.op) G.H
def Phase.room {G : Algebra} (q : G.Phase (.plain (k+1+2))) :=
  G.arr (G.model.middle k q.a (G.arr (G.liveType k) G.H)) G.H

theorem rimEq (q : G.Phase (.plain (k+1+2))) :
    q.level = G.model.rim k q.a q.op (G.model.F q.swap.port) := by
  change G.arr (G.arr q.c q.a) q.op = _
  rw [q.left]
  have shift (s) (i : Nat) :
      G.model.turns (i+2) s = G.model.turns i (G.model.turns 2 s) := by
    rw [Nat.add_comm i]
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg G.model.turn ih
  change G.arr (G.arr (G.model.Q (G.model.turns (k+1+2) q.swap.op)) q.a) q.op = _
  rw [shift]
  rfl

theorem liveRoom (q : G.Phase (.plain (k+1+2))) :
    G.sub (G.liveType k) q.room := by
  intro x hx y hy
  let M := G.model
  have e : M.mem (M.E G.R) y := fun _ h => hy _
    ((G.arr (G.arr (M.Q (M.turns (k+1) (G.arr (G.liveType k) G.H))) q.a) G.H).property.1 h)
  exact (G.postType k).property.2 (hx _ ⟨M.top e, fun _ h =>
    (G.diagram (.loop k)).seeds.property.1 (M.power e (M.same _) (width_pos _) h)⟩)

theorem roomPort (q : G.Phase (.plain (k+1+2))) : G.sub q.room q.port := by
  let M := G.model
  have l : M.sub (G.liveType k) q.swap.port := by
    intro x hx y hy
    have e : M.mem (M.E G.R) y := fun _ h => hy _ ((G.arr q.swap.op G.H).property.1 h)
    exact (G.postType k).property.2 (hx _ ⟨M.top e, fun _ h =>
      (G.diagram (.loop k)).seeds.property.1 (M.power e (M.same _) (width_pos _) h)⟩)
  have st : M.sub (M.turns 2 q.swap.op) (G.arr (G.liveType k) G.H) :=
    M.mono l (fun _ z => M.top z)
  have shift (s) (i : Nat) : M.turns (i+2) s = M.turns i (M.turns 2 s) := by
    rw [Nat.add_comm i]
    induction i with
    | zero => rfl
    | succ i ih => exact congrArg M.turn ih
  have cap : M.sub (M.turns (k+1+2) q.swap.op)
      (M.turns (k+1) (G.arr (G.liveType k) G.H)) := by
    rw [shift]
    exact M.turnsMono st _
  have sub : M.sub q.op (G.arr (M.Q (M.turns (k+1) (G.arr (G.liveType k) G.H))) q.a) := by
    change M.sub (G.arr q.c q.a) _
    rw [q.left]
    exact M.mono (M.mono cap (M.same _)) (M.same _)
  exact M.mono (M.turnsMono sub 1) (M.same _)

theorem roomT (q : G.Phase (.plain (k+1+2))) {n v y} (hn : G.rig n)
    (good : (G.blocks (k+1+2) v).Good)
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k)) :
    let p := k+1+2
    G.model.mem (G.model.E q.room) ((G.blocks p (G.step p n v)).T y) := by
  intro p
  let M := G.model
  let W := G.blocks p (G.step p n v)
  have h : M.mem (M.E (G.liveType k)) W.X := fun _ e => G.nextLive hn good e
  have f : M.maps (M.pow y (2*(4^p*2))) (G.liveType k) (G.liveType k) := by
    rw [show 2*(4^p*2) = width p by unfold width; omega]
    exact hy
  have a := M.middlePre k q.a (by decide : 0 < 2) f
  have b := M.middlePre k q.a (by decide : 0 < 4)
    (M.power h (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))))
  intro z hz u hu
  change M.mem M.H (M.app (M.app (W.T y) z) u)
  rw [W.Teq]
  exact hz _ (b (a hu))

def back (p : Nat) (n v x y z : G.T) :=
  let M := G.model
  let W := G.blocks p (G.step p n v)
  M.pow (M.box (2*p) (W.T y)) 4 (M.pow (M.box (2*p) W.X) 8
    (M.pow (M.box (2*p-1) x) 8 z))

theorem backLevel (q : G.Phase (.plain (k+1+2))) {n v x y} (hn : G.rig n)
    (good : (G.blocks (k+1+2) v).Good)
    (hx : G.model.maps (G.model.pow x (width (k+1+2))) (G.model.F G.R) (G.model.F q.swap.port))
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k)) :
    G.model.maps (G.back (k+1+2) n v x y) q.level q.level := by
  let p := k+1+2
  let M := G.model
  let W := G.blocks p (G.step p n v)
  have h : M.mem (M.E (G.liveType k)) W.X := fun _ e => G.nextLive hn good e
  have e : 4^(k+1)*(2*(2*(2*8))) = width (k+1+2) := by
    unfold width
    rw [Nat.pow_add 4 (k+1) 2, Nat.mul_assoc]
  rw [← e] at hx
  have a := M.rimLift k q.a q.op (by decide : 0 < 8) hx
  have b := M.faceLift k q.a q.op (g := W.X) (s := G.R) (u := q.swap.room)
    (by decide : 0 < 8) (fun _ u => G.liveRoom q.swap
      (M.power h (M.same _) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide))
        ((G.liveType k).property.1 u)))
  have c := M.faceLift k q.a q.op (g := W.T y) (s := q.swap.room) (u := q.swap.port)
    (by decide : 0 < 4) (fun _ u => G.roomPort q.swap
      (M.power (G.roomT q.swap hn good hy) (M.same _) (width_pos _) u))
  rw [G.rimEq]
  unfold back
  rw [show 2*(k+1+2)-1 = 2*(k+1)+3 by omega]
  exact fun _ u => c (b (a u))

theorem backSeeds {n v x y} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hx : G.rig x)
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k)) :
    G.model.maps (G.back (k+1+2) n v x y) (G.plain k).seeds (G.plain k).seeds := by
  let M := G.model
  let q := G.plain k
  have e (s) : M.maps (M.pow x (width (k+1+2))) (M.F G.R) (M.F s) := by
    have h : M.maps (M.pow x (width (k+1+2))) G.H G.R :=
      M.power (M.bot hx (M.arr G.H G.R)) (fun _ z => M.top z) (width_pos _)
    exact fun _ u => M.bot (h (M.top u)) _
  exact fun _ u => ⟨G.backLevel q hn good (e _) hy u.1, G.backLevel q.swap hn good (e _) hy u.2⟩

def front (p : Nat) (n v x y u : G.T) :=
  let M := G.model
  let W := G.blocks p (G.step p n v)
  M.pow (M.box (2*p) x) 4 (M.pow (M.box (2*p+1) W.X) 4
    (M.pow (M.box (2*p+1) (W.T y)) 2 u))

theorem duality (hp : 0 < p) (n v x y u z : G.T) :
    G.app (G.front p n v x y u) z = G.app u (G.back p n v x y z) := by
  let M := G.model
  let W := G.blocks p (G.step p n v)
  let a := M.box (2*p-1) x
  let b := M.box (2*p) W.X
  let c := M.box (2*p) (W.T y)
  have e : M.box (2*p) x = M.D a := by
    unfold a
    conv => lhs; rw [show 2*p = 2*p-1+1 by omega]
    rfl
  change M.app (M.pow (M.box (2*p) x) 4 (M.pow (M.D b) 4 (M.pow (M.D c) 2 u))) z = _
  rw [e]
  simp only [Model.pow, M.pre _ _ _ _ (by decide : 0 < 4), M.pre _ _ _ _ (by decide : 0 < 2)]
  rfl

theorem reach {n v x y} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good) (hx : G.rig x)
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k))
    (s t : G.Carrier) :
    let p := k+1+2
    let a := G.arr (G.plain k).seeds s
    G.model.mem (G.model.E (G.arr a t)) (G.app (G.app (G.Y p (G.step p n v)) x) y) := by
  intro p a
  let M := G.model
  let W := G.blocks p (G.step p n v)
  intro z hz u hu
  change t.val (M.app (M.app (M.app (M.app W.Y x) y) z) u)
  rw [W.Yeq]
  apply hz
  intro w hw
  change s.val (G.app (G.front p n v x y u) w)
  rw [G.duality (Nat.succ_pos _)]
  exact hu _ (G.backSeeds hn good hx hy hw)

def evaluated (u : G.T) (hu : G.Ignores u) : G.Carrier :=
  ⟨fun w => G.nf w ∧ G.nf (G.app w u),
    fun _ h => ⟨G.incl h, G.incl (G.append h (G.probe fun a _ => G.model.top (hu a)))⟩,
    fun _ h => h.1⟩

def reader (k : Nat) (u : G.T) (hu : G.Ignores u) :=
  G.arr (G.arr (G.plain k).seeds (G.evaluated u hu)) G.R

theorem readAt {u r z} (hr : G.rig r) (hu : G.Ignores u)
    (hz : ∀ a, G.app z a = G.app r (G.app (G.app a r) u)) :
    (G.reader k u hu).val z := by
  intro a ha
  change G.rig (G.app z a)
  rw [hz]
  exact G.append hr (ha _ ((G.plain k).seeds.property.1 hr)).2

theorem readerExact {u v} (hu : G.Ignores u) (good : (G.blocks (k+1+2) v).Good) :
    G.sub (G.reader k u hu) (G.exactType k v good) := by
  let p := k+1+2
  let M := G.model
  let q := G.plain k
  let a := G.arr q.seeds (G.evaluated u hu)
  have hp : 0 < p := Nat.succ_pos _
  have supply (t) (ht : G.Probed p t) : a.val (G.supply p v t) := by
    intro w hw
    constructor
    · change G.nf (G.app (Nat.repeat (G.app (G.app G.B (G.Y p v))) (width p) t) w)
      rw [G.pre]
      rcases ht with h | ⟨b, hb, rfl⟩
      · exact G.incl (G.append h
          (q.seeds.property.2 (G.seedPower (p := .plain p) hp q good hw _)))
      · apply G.probe
        intro r hr
        change G.nf (G.app (G.app (G.app G.B (M.box (2*p+1) b)) _) r)
        rw [G.baa]
        have i : 2*width p = 2*width p-1+1 := by have := width_pos p; omega
        rw [i]
        exact G.phaseLast (p := .plain p) hp q good
          (G.seedPower (p := .plain p) hp q good hw _)
          (Blocks.finalArg (G.base hp)
            (M.turnsV (t := G.arr (G.floorType p) G.O) hp hb) hr)
    · apply G.probeOnSeeds hp good hw hu
      rcases ht with h | ⟨b, _, e⟩
      · exact .inl h
      · exact .inr ⟨b, e⟩
  intro z hz
  have act (t) (ht : G.Probed p t) : G.rig (M.pow z (width p) (G.supply p v t)) :=
    M.power (s := a) (t := G.R) hz (fun _ h => a.property.1 h) (width_pos p) (supply t ht)
  let d := G.diagram (.loop k)
  exact ⟨(G.reader k u hu).property.2 hz, fun t h => (G.arr d.test G.H).property.1 (act t h),
    fun t h => (G.arr d.swap.test G.H).property.1 (act t h)⟩

theorem mixedReader {n v x y u z} (hn : G.rig n) (good : (G.blocks (k+1+2) v).Good)
    (hx : G.rig x)
    (hy : G.model.maps (G.model.pow y (width (k+1+2))) (G.liveType k) (G.liveType k))
    (hu : G.Ignores u) (hz : (G.reader k u hu).val z) (i j : Nat) :
    let p := k+1+2
    let a := G.step p n v
    G.nf (G.model.pow (G.X p a) j
      (G.model.pow (G.app (G.app (G.Y p a) x) y) i z)) := by
  intro p a
  apply G.exactRuns hn good
  apply G.readerExact hu good
  cases i with
  | zero => exact hz
  | succ i =>
    exact G.model.power (G.reach hn good hx hy (G.evaluated u hu) G.R)
      (G.model.same _) (Nat.succ_pos i) hz

end Algebra
end Church.ForestReset
