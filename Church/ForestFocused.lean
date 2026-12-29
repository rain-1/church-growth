import Church.ForestArrow

/-! Report 442. Two families of test arguments suffice in place of
preservation on a whole carrier. Pair the lifts before typing them. -/
namespace Church.ForestReset
namespace Model
variable (M : Model)

theorem flipPair {g f h s t} (pos : 0 < h)
    (e : M.maps (fun z => M.pow f (2*h) (M.pow g (2*h) z)) s t) (u) :
    M.maps (fun z => M.pow (M.D g) h (M.pow (M.D f) h z))
      (M.arr t u) (M.arr s u) := by
  intro x hx
  apply M.arrow.mpr
  intro z hz
  simp only [pow, M.pre _ _ _ _ pos]
  exact M.arrow.mp hx _ (e hz)

theorem turnsPair (p) {g f h s t} (pos : 0 < h)
    (e : M.maps (fun z => M.pow g (4^p*h) (M.pow f (4^p*h) z)) s t) :
    M.maps (fun z => M.pow (M.box (2*p) g) h (M.pow (M.box (2*p) f) h z))
      (M.turns p s) (M.turns p t) := by
  induction p generalizing h with
  | zero => rw [Nat.pow_zero, Nat.one_mul] at e; exact e
  | succ p ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, show 4*h = 2*(2*h) by omega] at e
    rw [Nat.mul_succ]
    exact M.flipPair pos (M.flipPair (by omega) (ih (by omega) e) M.H) M.R

end Model

namespace Algebra
variable (G : Algebra)

def Input (p : Nat) (a : G.T) :=
  G.rig a ∨ ∃ t, G.model.mem G.V t ∧ a = G.model.box (2*p+2) t

def supply (p v a) :=
  G.model.pow (G.model.D (G.Y p v)) (width p) a

def Accepts (p : Nat) (v x : G.T) :=
  ∀ a, G.Input p a → G.model.mem G.model.A (G.model.pow x (width p) (G.supply p v a))

theorem supplied {p} (hp : 0 < p) {v} (good : (G.blocks p v).Good) {a}
    (ha : G.Input p a) : G.model.mem G.model.A (G.supply p v a) := by
  obtain ⟨B, wide⟩ := G.wideBase hp
  intro z hz
  change G.nf (G.app (Nat.repeat (G.app (G.app G.B (G.Y p v))) (width p) a) z)
  rw [G.pre]
  rcases ha with h | ⟨t, ht, rfl⟩
  · exact G.incl (G.append h ((G.blocks p v).wideSeed B wide good hz))
  · apply G.probe
    intro q hq
    change G.nf (G.app (G.app (G.app G.B (G.model.box (2*p+1) t)) _) q)
    rw [G.baa]
    exact (G.blocks p v).wideLast B wide good hz (Blocks.finalArg B ht hq)

theorem acceptsEndo {p} (hp : 0 < p) {v x} (good : (G.blocks p v).Good)
    (hx : G.model.mem (G.model.E G.model.A) x) : G.Accepts p v x :=
  fun _ ha => G.model.power hx (G.model.same _) (width_pos p) (G.supplied hp good ha)

theorem pairBridge {p v x} (hx : G.Accepts p v x) :
    G.model.maps (fun z => G.model.pow (G.model.box 2 (G.Y p v)) (4^p*2)
      (G.model.pow (G.model.D x) (4^p*2) z)) G.model.L (G.safe p) := by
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
  have act (a) (ha : G.Input p a) : G.rig (G.app u a) := by
    rw [e]
    exact M.arrow.mp hz' _ (hx a ha)
  change G.nf u ∧ (G.blocks p u).Good
  constructor
  · exact G.probe fun a ha => G.incl (act a (.inl ha))
  · intro t ht
    change G.rig (G.app (G.C p u) t)
    rw [G.cLaw]
    exact act _ (.inr ⟨t, ht, rfl⟩)

theorem focusedX {p} (hp : 0 < p) {n v x} (hn : G.rig n)
    (good : (G.blocks p v).Good) (hx : G.Accepts p v x) :
    G.model.mem (G.model.E (G.model.E G.model.L)) (G.app (G.X p (G.step p n v)) x) := by
  let M := G.model
  have b := M.turnsPair p (by decide : 0 < 2) (G.pairBridge hx)
  have shift : M.box (2*p) (M.D x) = M.box (2*p+1) x :=
    (G.shifted (2*p) 1 x).trans (by rw [Nat.add_comm 1])
  rw [G.shifted, shift, Nat.add_comm 2, M.turnL] at b
  have a := G.absorb hp hn
  rw [show 2*(4^p*2) = 4^p*4 by omega] at a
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

/-- k may be any term preserving every carrier. In particular take I. -/
theorem tester {p : Nat} (hp : 0 < p) {k u r}
    (hk : ∀ s, G.model.mem (G.model.E s) k) (hr : G.rig r)
    (hu : ∀ b, G.app u b = G.app r (G.app b k))
    {t} (ht : G.model.mem G.V t) :
    G.model.mem (G.model.E (G.model.Q G.V)) (G.model.pow (G.model.box (2*p+1) t) 2 u) := by
  let M := G.model
  intro w hw
  change M.mem (M.Q G.V) (G.app (Nat.repeat (G.app (G.app G.B (M.box (2*p) t))) 2 u) w)
  rw [G.pre, hu]
  apply M.bot
  apply G.append hr
  have eq : 2*p = 2*p-2+2 := by omega
  rw [eq]
  change G.nf (G.app (Nat.repeat (G.app (G.app G.B (M.box (2*p-2+1) t))) 4 w) k)
  rw [G.pre]
  obtain ⟨s, hs⟩ := M.union.mp (M.liftV ht (2*p-2))
  have lift := M.liftD (M.arrow.mpr hs) s
  exact M.top (t := M.L) (hw _ (M.union.mpr ⟨s, M.arrow.mp
    (M.power lift (M.same _) (by decide : 2*4 > 0) (hk s))⟩))

theorem testAccepts {p} (hp : 0 < p) {v} (good : (G.blocks p v).Good) {k u r x}
    (hk : ∀ s, G.model.mem (G.model.E s) k) (hr : G.rig r)
    (hu : ∀ b, G.app u b = G.app r (G.app b k))
    (hx : ∀ a, G.app x a = G.app r (G.app (G.app a r) u)) :
    G.Accepts p v x := by
  have ku : G.nf k := G.model.top (hk G.R)
  have un : G.nf u := by
    apply G.probe
    intro b hb
    rw [hu]
    exact G.incl (G.append hr (G.incl (G.append hb ku)))
  have xx : G.model.mem (G.model.E G.R) x := by
    intro a ha
    change G.rig (G.app x a)
    rw [hx]
    exact G.append hr (G.incl (G.append (G.append ha (G.incl hr)) un))
  intro a ha
  have first : G.rig (G.app x (G.supply p v a)) := by
    rw [hx]
    apply G.append hr
    change G.nf (G.app (G.app (Nat.repeat (G.app (G.app G.B (G.Y p v))) (width p) a) r) u)
    rw [G.pre]
    rcases ha with h | ⟨t, ht, rfl⟩
    · exact G.incl (G.append (G.append h ((G.blocks p v).base (G.base hp) good hr)) un)
    · change G.nf (G.app (G.app (G.app G.B (G.model.box (2*p+1) t)) _) u)
      rw [G.baa]
      exact (G.blocks p v).last (G.base hp) good hr (G.tester hp hk hr hu ht)
  suffices h : ∀ j, G.rig (G.model.pow x (j+1) (G.supply p v a)) by
    have e := h (width p-1)
    rw [Nat.sub_add_cancel (width_pos p)] at e
    exact G.model.bot e _
  intro j
  induction j with
  | zero => exact first
  | succ j ih => exact xx _ ih

/-- For all but the first use of X, the rigid family is automatic. -/
def Residual (p : Nat) (v x : G.T) :=
  ∀ t, G.model.mem G.V t →
    G.model.mem G.model.A (G.model.pow x (width p)
      (G.supply p v (G.model.box (2*p+2) t)))

theorem secondFamily {p} (hp : 0 < p) {v x} (good : (G.blocks p v).Good)
    (hx : G.model.mem (G.model.E (G.model.E G.model.L)) x) :
    G.Accepts p v x ↔ G.Residual p v x := by
  constructor
  · exact fun h t ht => h _ (.inr ⟨t, ht, rfl⟩)
  intro h a ha
  rcases ha with hr | ⟨t, ht, rfl⟩
  · obtain ⟨B, wide⟩ := G.wideBase hp
    have e : G.model.mem (G.model.E G.model.L) (G.supply p v a) := by
      intro z hz
      change G.model.mem G.model.L (G.app
        (Nat.repeat (G.app (G.app G.B (G.Y p v))) (width p) a) z)
      rw [G.pre]
      exact G.model.bot (G.append hr ((G.blocks p v).wideSeed B wide good hz)) _
    have sub : G.model.sub (G.model.E G.model.L) G.model.A :=
      G.model.mono (G.model.same _) (fun _ q => G.model.top q)
    exact sub (G.model.power hx (G.model.same _) (width_pos p) e)
  · exact h t ht

/-- Only use a residual hypothesis at positive indices. -/
theorem orbit {p} (hp : 0 < p) {n v r} (hn : G.rig n)
    (good : (G.blocks p v).Good) (hr : G.rig r) (j : Nat)
    (h : ∀ i, 0 < i → i < j → G.Residual p v
      (G.model.pow (G.X p (G.step p n v)) i r)) :
    G.model.mem (G.model.E (G.model.E G.model.L))
      (G.model.pow (G.X p (G.step p n v)) j r) := by
  induction j with
  | zero => exact G.model.bot hr _
  | succ j ih =>
    apply G.focusedX hp hn good
    cases j with
    | zero => exact G.acceptsEndo hp good (G.model.bot hr _)
    | succ i =>
      have e := ih (fun q hq hq' => h q hq (by omega))
      exact (G.secondFamily hp good e).mpr (h (i+1) (by omega) (by omega))

end Algebra
end Church.ForestReset
