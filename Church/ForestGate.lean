import Church.ForestInsert

/-! Report 445. A smaller guard at the outside and a change of
two codomains on the inside remove the remaining hypothesis at x₁. -/
namespace Church.ForestReset.Algebra
variable (G : Algebra) {p : Nat}

def floorType (p : Nat) := G.rowType (.plain p) G.O

def gate (p : Nat) := G.model.turns p (G.arr (G.floorType p) G.O)

theorem floorFixed (p : Nat) : G.floorType p = G.model.Q (G.gate p) := by
  let s := G.floorType p
  let f := G.cell (.plain p) G.O
  have eq : s = f (f s) := G.rowFixed (.plain p) G.O
  have lo : G.sub G.model.L (f s) :=
    G.cellLow (G.rowLow (.plain p) G.O) _
  have sub : G.sub s (f s) := by
    intro x h
    apply h (f s)
    intro z hz
    rcases hz with h | h
    · exact lo h
    · change (f (f (f s))).val z at h
      rw [← eq] at h
      exact h
  have cap : G.sub (f s) s := by
    conv => rhs; rw [eq]
    exact G.cellMono (G.model.same _) sub _
  exact Subtype.ext (funext fun _ => propext ⟨fun h => sub h, fun h => cap h⟩)

def Guard (p v) := G.model.maps (G.app (G.C p v)) (G.gate p) G.R

/-- Report 446. It suffices to obtain a function that becomes rigid
on A. This is the intermediate result of the recurrent bridge. -/
def SoftGuard (p v) := G.model.maps (G.app (G.C p v)) (G.gate p) G.model.L

theorem gateReset {v s w} (good : G.SoftGuard p v)
    (lo : G.sub (G.floorType p) s) (hi : G.sub w G.O) :
    (G.arr G.O (G.cell (.plain p) w s)).val (G.X p v) := by
  intro x hx y hy
  have h : (G.gate p).val y := G.model.turnsMono (G.model.mono (s := s) (t := G.floorType p) (u := w) (v := G.O) lo hi) p hy
  have lg : G.model.sub G.model.L (G.gate p) :=
    G.model.turnsL (G.model.inner (s := G.floorType p)
      (fun _ z => G.lowO (G.rowCap (.plain p) G.O z)) G.O) p
  have yy := good (lg (good h))
  rw [G.model.fixL] at yy
  change G.model.mem G.model.L _
  rw [G.model.fixL]
  apply G.model.arrow.mpr
  intro z hz
  have eq := (G.blocks p v).Xeq x y z
  change G.app (G.app (G.app (G.X p v) x) y) z = _ at eq
  change G.rig (G.app (G.app (G.app (G.X p v) x) y) z)
  rw [eq]
  exact G.model.arrow.mp yy _
    (G.model.power (G.model.alternate hx p) (G.model.same _) (by decide : 2 > 0) hz)

theorem gateExchange (q : G.Phase (.plain p)) {v x}
    (good : G.SoftGuard p v) (hx : q.swap.level.val x) :
    q.level.val (G.app (G.Y p v) x) := by
  have cap : G.sub q.b G.O := fun _ h => q.do' (q.db h)
  have lo : G.sub (G.floorType p) q.a := by rw [q.ra]; exact G.rowAnti _ cap
  have next : G.sub (G.floorType p) (G.cell (.plain p) G.O q.a) := by
    conv => lhs; rw [G.floorFixed]
    exact G.cellMono (a := G.O) (b := G.O) (fun _ x => x) lo (.plain p)
  apply G.exchangeWith q _ (G.gateReset good lo (fun _ x => x)) hx
  have eq : q.a = G.rowFn (.plain p) q.b q.a := by rw [q.ra, ← G.rowFixed]
  intro y hy
  change q.a.val _
  rw [eq]
  exact G.gateReset good next cap _ (q.co (q.ca hy))

theorem softBox {v} (good : G.SoftGuard p v) : G.nf (G.app (G.P p) v) := by
  let q := G.diagram (.plain p)
  have h : G.model.mem (G.model.E q.seeds) (G.Y p v) :=
    fun _ e => ⟨G.gateExchange q good e.2, G.gateExchange q.swap good e.1⟩
  have hh : G.model.maps (G.model.pow (G.Y p v) (2 * (4^(p+1) * 1))) G.model.R G.model.H :=
    fun _ e => G.model.top (G.model.power h (G.model.same _)
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))
      (q.seeds.property.1 e))
  have a := G.model.liftPre (p+1) (by decide : 0 < 1) hh G.model.R
  rw [Nat.mul_succ] at a
  rw [G.blockLaw]
  exact G.model.top (G.model.arrow.mpr (fun _ z => a z))


theorem gateBox {v} (good : G.Guard p v) : G.nf (G.app (G.P p) v) :=
  G.softBox (fun _ h => G.model.bot (good h) _)

/- For an outer threshold U = G^(k+3)(S → O), the inner ceiling
is Q(G^(k+1)(S → O)). It is preserved by every modified cell. -/
variable {k : Nat}

def ceiling (k : Nat) :=
  G.model.Q (G.model.turns (k+1) (G.arr (G.floorType (k+1+2)) G.O))

theorem ceilingLow (k) : G.sub G.model.L (G.ceiling k) :=
  G.model.inner (G.model.turnsA (G.model.mono (s := G.floorType (k+1+2)) (u := G.O)
    (G.rowLow (.plain (k+1+2)) G.O) (fun _ z => G.model.top z)) (k+1)) G.model.L

theorem underGate {s} (hs : G.sub s (G.ceiling k)) (v) :
    G.sub (G.gate (k+1+2)) (G.model.turn (G.arr s v)) := by
  let a := G.model.turns (k+1) (G.arr (G.floorType (k+1+2)) G.O)
  have st : G.sub (G.model.turn a) (G.arr s v) :=
    G.model.mono (s := G.arr a G.H) (t := s) (fun _ h =>
      G.model.mono (G.model.same a) (fun _ z => G.model.top z) (hs h))
      (fun _ z => G.model.bot z v)
  exact G.model.turnsMono (s := G.model.turn a) (t := G.arr s v) st 1

theorem ceilingStep (b : Bool) {s} (hs : G.sub s (G.ceiling k)) (v) :
    G.sub (G.cell (.tuned k b) v s) (G.ceiling k) := by
  have h : G.sub (G.model.Q (G.model.bottomPair b (G.arr s v))) (G.floorType (k+1+2)) := by
    conv => rhs; rw [G.floorFixed]
    have incl : G.sub (G.gate (k+1+2)) (G.model.bottomPair b (G.arr s v)) :=
      fun _ e _ t => G.model.bot (G.underGate hs v e _ t) (G.model.outTy b)
    exact G.model.mono incl (G.model.same _)
  have a : G.sub (G.arr (G.floorType (k+1+2)) G.O) (G.model.widePair b (G.arr s v)) :=
    G.model.mono h (G.model.same _)
  exact G.model.mono (G.model.turnsMono (s := G.arr (G.floorType (k+1+2)) G.O) (t := G.model.widePair b (G.arr s v)) a (k+1)) (G.model.same _)

theorem ceilingRow (b : Bool) (k v) : G.sub (G.rowType (.tuned k b) v) (G.ceiling k) :=
  fun _ h => h _ (fun _ z => Or.elim z (fun t => G.ceilingLow k t)
    (fun t => G.ceilingStep b (G.ceilingStep b (fun _ x => x) G.O) v t))

theorem ceilingBoth (b : Bool) (k) :
    G.sub (G.diagram (.tuned k b)).c (G.ceiling k) ∧
    G.sub (G.diagram (.tuned k b)).d (G.ceiling k) := by
  let q := G.diagram (.tuned k b)
  have a : G.sub q.a (G.ceiling k) := by rw [q.ra]; exact G.ceilingRow b k _
  have hb : G.sub q.b (G.ceiling k) := G.ceilingRow b k _
  have step {x y s} (hx : G.sub x (G.ceiling k)) (hs : G.sub s (G.ceiling k)) :
      G.sub (G.join x (G.cell (.tuned k b) y s)) (G.ceiling k) :=
    fun _ h => Or.elim h (fun u => hx u) (fun u => G.ceilingStep b hs y u)
  have c : G.sub q.c (G.ceiling k) :=
    fun _ h => h _ (step (y := q.b) a (step (y := q.a) hb (fun _ z => z)))
  exact ⟨c, step (y := q.a) hb c⟩

theorem tunedCompatible (b : Bool) {t} (ht : (G.gate (k+1+2)).val t) :
    (G.diagram (.tuned k b)).compatible t := by
  let q := G.diagram (.tuned k b)
  obtain ⟨h, e⟩ := G.ceilingBoth b k
  exact ⟨fun _ z => G.model.bot (G.underGate h q.a ht _ z) (G.arr q.op G.H),
    fun _ z => G.model.bot (G.underGate e q.b ht _ z) (G.arr q.swap.op G.H)⟩

theorem gateCompatible {t} (ht : (G.gate (k+1+2)).val t) :
    (G.diagram (.wide k)).compatible t := G.tunedCompatible false ht

def gateSafe (p : Nat) (hp : 0 < p) : G.Carrier :=
  ⟨fun u => G.nf u ∧ G.Guard p u, fun u hu => ⟨G.incl hu, fun _ ht =>
    (G.blocks p u).initial hu (G.cLaw p u)
      (G.model.turnsV (t := G.arr (G.floorType p) G.O) hp ht)⟩,
    fun _ h => h.1⟩

theorem gateAbsorb (hp : 0 < p) {n} (hn : G.rig n) :
    G.model.maps (G.model.pow (G.comp n (G.P p)) (4^p*4)) (G.gateSafe p hp) G.R := by
  have h : G.model.mem (G.arr (G.gateSafe p hp) G.R) (G.comp n (G.P p)) := by
    intro v hv
    change G.rig (G.app (G.comp n (G.P p)) v)
    rw [G.compose]
    exact G.append hn (G.gateBox hv.2)
  exact G.model.power h (fun _ e => (G.gateSafe p hp).property.1 e) (width_pos p)

def Enters (p v x) :=
  ∀ a, (G.rig a ∨ ∃ t, (G.gate p).val t ∧ a = G.model.box (2*p+2) t) →
    G.model.mem G.model.A (G.model.pow x (width p) (G.supply p v a))

theorem gateBridge (hp : 0 < p) {v x} (hx : G.Enters p v x) :
    G.model.maps (fun z => G.model.pow (G.model.box 2 (G.Y p v)) (4^p*2)
      (G.model.pow (G.model.D x) (4^p*2) z)) G.model.L (G.gateSafe p hp) := by
  intro z hz
  let M := G.model
  let y := G.Y p v
  let u := M.pow (M.box 2 y) (4^p*2) (M.pow (M.D x) (4^p*2) z)
  have e (a) : G.app u a = G.app z (M.pow x (width p) (G.supply p v a)) := by
    have eq : width p = 2*(4^p*2) := by unfold width; omega
    unfold supply
    rw [eq]
    exact (G.pre (G.app G.B y) _ _ a).trans (G.pre x _ z _)
  have hz' : M.mem (M.arr M.A M.R) z := by
    change M.mem M.L z at hz
    rw [M.fixL] at hz
    exact hz
  have act (a) (ha : G.rig a ∨ ∃ t, (G.gate p).val t ∧ a = G.model.box (2*p+2) t) : G.rig (G.app u a) := by
    rw [e]
    exact M.arrow.mp hz' _ (hx a ha)
  change G.nf u ∧ G.Guard p u
  constructor
  · exact G.probe fun a ha => G.incl (act a (.inl ha))
  · intro t ht
    change G.rig (G.app (G.C p u) t)
    rw [G.cLaw]
    exact act _ (.inr ⟨t, ht, rfl⟩)

theorem gateX {p} (hp : 0 < p) {n v x} (hn : G.rig n)
    (good : (G.blocks p v).Good) (hx : G.Enters p v x) :
    G.model.mem (G.model.E (G.model.E G.model.L)) (G.app (G.X p (G.step p n v)) x) := by
  let M := G.model
  have b := M.turnsPair p (by decide : 0 < 2) (G.gateBridge hp hx)
  have shift : M.box (2*p) (M.D x) = M.box (2*p+1) x :=
    (G.shifted (2*p) 1 x).trans (by rw [Nat.add_comm 1])
  rw [G.shifted, shift, Nat.add_comm 2, M.turnL] at b
  have a := G.gateAbsorb hp hn
  have g := M.turnsLift p (by decide : 0 < 4) a
  intro y hy z hz
  have eq := (G.blocks p (G.step p n v)).Xeq x y z
  change G.app (G.app (G.app (G.X p (G.step p n v)) x) y) z = _ at eq
  rw [eq]
  let t := G.app (G.C p (G.step p n v)) y
  change M.mem M.L (G.app (G.app (G.C p (G.step p n v)) t) _)
  rw [G.cLaw, G.openStep]
  have ht := G.feedback hp hn good y hy
  exact M.even ht (p+1) M.fixL.symm _ (G.turnsBottom p (g (b hz)))

theorem twiceX (k : Nat) {n v r} (hn : G.rig n)
    (good : (G.blocks (k+1+2) v).Good) (hr : G.rig r) :
    let j := k+1+2
    let x := G.X j (G.step j n v)
    G.model.mem (G.model.E (G.model.E G.model.L)) (G.app x (G.app x r)) := by
  let j := k+1+2
  have hp : 0 < j := by unfold j; omega
  let M := G.model
  let q := G.diagram (.wide k)
  apply G.gateX hp hn good
  intro a ha
  rcases ha with h | ⟨t, ht, rfl⟩
  · have e := G.focusedX hp hn good (G.acceptsEndo (x := r) hp good
      (M.bot hr (M.E M.A)))
    have sy : M.mem (M.E M.L) (G.supply j v a) := by
      intro z hz
      change M.mem M.L (G.app (Nat.repeat (G.app (G.app G.B (G.Y j v))) (width j) a) z)
      rw [G.pre]
      obtain ⟨B, wide⟩ := G.wideBase hp
      exact M.bot (G.append h ((G.blocks j v).wideSeed B wide good hz)) _
    have sub : M.sub (M.E M.L) M.A := M.mono (M.same _) (fun _ u => M.top u)
    exact sub (M.power e (M.same _) (width_pos j) sy)
  · exact G.firstResidual (p := .wide k) hp q hn good hr (G.gateCompatible (k := k) ht)

theorem twice24 {n v r} (hn : G.rig n) (hv : G.rig v) (hr : G.rig r) :
    let x := G.X 11 (G.step 11 n v)
    G.model.mem (G.model.E (G.model.E G.model.L)) (G.app x (G.app x r)) :=
  G.twiceX 8 hn ((G.blocks 11 v).initial hv (G.cLaw 11 v)) hr

theorem twice24Normal {n v r} (hn : G.rig n) (hv : G.rig v) (hr : G.rig r) :
    let x := G.X 11 (G.step 11 n v)
    G.nf (G.app x (G.app x r)) :=
  G.model.top (G.twice24 hn hv hr)

end Church.ForestReset.Algebra
