import Church.ForestFocused

/-! Reports 443 and 445. Solve the positive tail before closing the antitone pair.
The same types support all lengths and all Good parameters. -/
namespace Church.ForestReset
namespace Model
variable (M : Model)

theorem turnsMono {s t} (h : M.sub s t) (p) : M.sub (M.turns p s) (M.turns p t) := by
  induction p with
  | zero => exact h
  | succ p ih => exact M.mono (M.mono ih (M.same _)) (M.same _)

theorem turnsV {p t} (pos : 0 < p) : M.sub (M.turns p t) M.V := by
  cases p with
  | zero => omega
  | succ p => exact fun _ h => M.intoV (t := M.arr (M.turns p t) M.H) h

theorem turnsL {s} (hs : M.sub M.L s) (p) : M.sub M.L (M.turns p s) := by
  have h := M.turnsMono hs p
  rw [M.turnL] at h
  exact h

end Model

/-- The tuned schedules change the second pair to LO. In report 446 the first pair can also be HH. -/
inductive Schedule
| plain (p : Nat)
| tuned (k : Nat) (openResult : Bool)

abbrev Schedule.wide (k) := Schedule.tuned k false
abbrev Schedule.loop (k) := Schedule.tuned k true

def Schedule.height : Schedule → Nat
| .plain p => p
| .tuned k _ => k+1+2

namespace Model
variable (M : Model)

def outTy (b : Bool) := if b then M.H else M.R
def bottomPair (b : Bool) (s) := M.arr (M.arr s M.H) (M.outTy b)
def widePair (b : Bool) (s) := M.arr (M.arr (M.bottomPair b s) M.L) (M.E M.L)

def stack : Schedule → M.Ty → M.Ty
| .plain p, s => M.turns p s
| .tuned k b, s => M.turns (k+1) (M.widePair b s)

theorem stackMono {s t} (h : M.sub s t) (p) : M.sub (M.stack p s) (M.stack p t) := by
  cases p with
  | plain p => exact M.turnsMono h p
  | tuned k b =>
    have e : M.sub (M.bottomPair b s) (M.bottomPair b t) :=
      M.mono (M.mono h (M.same _)) (M.same _)
    exact M.turnsMono (M.mono (M.mono e (M.same _)) (M.same _)) (k+1)

theorem turnsA {s} (hs : M.sub s M.A) (p) : M.sub (M.turns p s) M.A := by
  induction p with
  | zero => exact hs
  | succ p ih => exact M.mono (M.inner ih M.H) (fun _ z => M.top z)

theorem stackA {s} (hs : M.sub s M.A) (p) : M.sub (M.stack p s) M.A := by
  cases p with
  | plain p => exact M.turnsA hs p
  | tuned k b =>
    have e : M.sub (M.bottomPair b s) M.A := M.mono (M.inner hs M.H) (fun _ z => M.top z)
    exact M.turnsA (M.mono (M.inner e M.L) (fun _ z => M.top z)) (k+1)

theorem stackL {s} (hs : M.sub M.L s) (p) : M.sub M.L (M.stack p s) := by
  cases p with
  | plain p => exact M.turnsL hs p
  | tuned k b =>
    have e : M.sub M.L (M.bottomPair b s) :=
      M.inner (M.mono hs (M.same _)) (M.outTy b)
    exact M.turnsL (M.inner (M.qa e) (M.E M.L)) (k+1)

theorem stackV {p : Schedule} {t} (hp : 0 < p.height) : M.sub (M.stack p t) M.V := by
  cases p with
  | plain p => exact M.turnsV hp
  | tuned k b => exact M.turnsV (Nat.succ_pos k)

theorem stackLift (p : Schedule) {g h s t} (pos : 0 < h)
    (e : M.maps (M.pow g (4^p.height*h)) s t) :
    M.maps (M.pow (M.box (2*p.height) g) h) (M.stack p s) (M.stack p t) := by
  cases p with
  | plain p => exact M.turnsLift p pos e
  | tuned k b =>
    rw [Schedule.height, Nat.pow_add] at e
    rw [Schedule.height, stack, stack, Nat.mul_add]
    let j := 4^(k+1)*h
    have hj : 0 < j := Nat.mul_pos (Nat.pow_pos (by decide)) pos
    have eq : 4^(k+1)*4^2*h = 2*(2*(2*(2*j))) := by
      unfold j
      rw [Nat.mul_assoc, Nat.mul_left_comm (4^(k+1)) (4^2)]
      rw [show 4^2 = 16 by decide]
      omega
    rw [eq] at e
    have hj2 := Nat.mul_pos (by decide : 0 < 2) hj
    have hj4 := Nat.mul_pos (by decide : 0 < 2) hj2
    have a := M.flip hj4 (M.flip (Nat.mul_pos (by decide : 0 < 2) hj4) e M.H) (M.outTy b)
    have b := M.flip hj (M.flip (Nat.mul_pos (by decide : 0 < 2) hj) a M.L) (M.E M.L)
    have shift : M.box (2*(k+1)+2*2) g = M.box (2*(k+1)) (M.box 4 g) := by
      generalize 2*(k+1) = i
      rw [Nat.add_comm i]
      induction i with
      | zero => rfl
      | succ i ih => exact congrArg M.D ih
    rw [shift]
    exact M.turnsLift (k+1) pos b

theorem stackPre (p : Schedule) {g h s t} (pos : 0 < h)
    (e : M.maps (M.pow g (2*(4^p.height*h))) s t) (u) :
    M.maps (M.pow (M.box (2*p.height+1) g) h) (M.stack p (M.arr t u)) (M.stack p (M.arr s u)) := by
  have shift : M.box (2*p.height+1) g = M.box (2*p.height) (M.D g) := by
    unfold box
    generalize 2*p.height = n
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg M.D ih
  rw [shift]
  exact M.stackLift p pos (M.flip (Nat.mul_pos (Nat.pow_pos (by decide)) pos) e u)

def link (p : Schedule) (s) := M.Q (M.stack p s)

end Model

namespace Blocks
variable {M : Model} {p : Schedule} (W : Blocks M p.height)
theorem hold {s} (hx : M.mem (M.E s) W.X)
    {y} (hy : M.mem (M.arr s s) y) :
    M.mem (M.arr (M.link p (M.arr s (M.E M.L))) (M.link p (M.arr s (M.E M.L)))) (W.T y) := by
  apply M.arrow.mpr
  intro u hu
  apply M.arrow.mpr
  intro z hz
  rw [W.Teq]
  have e := M.stackPre p (by decide : 0 < 2)
    (M.power hy (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) (M.E M.L)
  have h := M.stackPre p (by decide : 0 < 4)
    (M.power hx (M.same _)
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) (M.E M.L)
  exact M.arrow.mp hu _ (h (e hz))

/-- The final result is allowed to be a new type outside the list family. -/
def arrival (p : Schedule) (s r : M.Ty) := M.link p (M.arr (M.link p (M.arr s (M.E M.L))) r)

theorem relayA {s y} (hx : M.mem (M.arr (M.E M.L) (M.link p (M.arr s (M.E M.L)))) W.X) (hs : M.sub s M.A)
    (hy : M.mem (M.arr (M.link p (M.arr s (M.E M.L))) (M.link p (M.arr s (M.E M.L)))) (W.T y))
    {x r t} (e : M.maps (M.pow x (width p.height)) (M.arr (M.E M.L) r) t) :
    M.mem (M.arr (M.link p t) (arrival (M := M) p s r)) (M.app (M.app W.Y x) y) := by
  apply M.arrow.mpr
  intro z hz
  apply M.arrow.mpr
  intro a ha
  rw [W.Yeq]
  have h₁ := M.stackPre p (by decide : 0 < 2)
    (M.power hy (M.same _) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) r
  have cap : M.sub (M.link p (M.arr s (M.E M.L))) (M.E M.L) := by
    exact M.mono (M.stackL (M.inner hs _) p) (M.same _)
  have h₂ := M.stackPre p (by decide : 0 < 4)
    (M.power hx cap
      (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) (by decide)))) r
  exact M.arrow.mp hz _ (M.stackLift p (by decide : 0 < 4) e (h₂ (h₁ ha)))

theorem relay {s y} (hx : M.mem (M.arr (M.E M.L) (M.link p (M.arr s (M.E M.L)))) W.X) (hs : M.sub s (M.E M.L))
    (hy : M.mem (M.arr (M.link p (M.arr s (M.E M.L))) (M.link p (M.arr s (M.E M.L)))) (W.T y))
    {x r t} (e : M.maps (M.pow x (width p.height)) (M.arr (M.E M.L) r) t) :
    M.mem (M.arr (M.link p t) (arrival (M := M) p s r)) (M.app (M.app W.Y x) y) :=
  W.relayA (p := p) hx (fun _ z => M.qa (M.same _) (hs z)) hy e

end Blocks

namespace Algebra
variable (G : Algebra) {p : Schedule}

def O := G.model.E G.model.L

theorem lowO : G.model.sub G.O G.model.A := G.model.qa (G.model.same _)

def cell (p) (v s : G.Carrier) := G.model.link p (G.arr s v)

theorem cellMono {a b s t} (h : G.sub b a) (k : G.sub s t) (p) :
    G.sub (G.cell p a s) (G.cell p b t) :=
  G.model.mono (G.model.stackMono (G.model.mono k h) p) (G.model.same _)

theorem cellCap {s} (hs : G.sub s G.O) (v) : G.sub (G.cell p v s) G.O :=
  G.model.mono (G.model.stackL (G.model.inner (fun _ x => G.lowO (hs x)) _) _) (G.model.same _)

def rowFn (p : Schedule) (q s : G.Carrier) := G.cell p q (G.cell p G.O s)

theorem cellLow {s} (hs : G.sub G.model.L s) (v) : G.sub G.model.L (G.cell p v s) := by
  let M := G.model
  exact M.inner (M.stackA (M.mono (s := s) (t := M.L) hs (fun _ z => M.top z)) p) M.L

def rowType (p : Schedule) (q : G.Carrier) :=
  G.least fun s => G.join G.model.L (G.rowFn p q s)

theorem rowJoin (p : Schedule) (q) :
    G.rowType p q = G.join G.model.L (G.rowFn p q (G.rowType p q)) :=
  G.fixed fun _ _ h _ a => Or.imp id
    (fun z => G.cellMono (G.model.same _) (G.cellMono (G.model.same _) h p) p z) a

theorem rowLow (p : Schedule) (q) : G.sub G.model.L (G.rowType p q) := by
  rw [G.rowJoin]
  exact fun _ h => .inl h

theorem rowFixed (p : Schedule) (q) : G.rowType p q = G.rowFn p q (G.rowType p q) := by
  have lo : G.sub G.model.L (G.rowFn p q (G.rowType p q)) :=
    G.cellLow (G.cellLow (G.rowLow p q) _) _
  conv => lhs; rw [G.rowJoin]
  exact Subtype.ext (funext fun _ => propext ⟨fun h => Or.elim h (fun u => lo u) id, Or.inr⟩)

theorem rowCap (p : Schedule) (q) : G.sub (G.rowType p q) G.O :=
  fun _ x => x _ (fun _ z => Or.elim z (fun h => G.model.inner G.lowHigh _ h)
    (fun h => G.cellCap (G.cellCap (fun _ z => z) _) _ h))

theorem rowAnti (p : Schedule) {a b} (h : G.sub b a) : G.sub (G.rowType p a) (G.rowType p b) := by
  intro x hx
  apply hx (G.rowType p b)
  conv => rhs; rw [G.rowJoin p b]
  exact fun _ z => Or.imp id (fun e => G.cellMono h (G.model.same _) p e) z

structure Phase (p : Schedule) where
  a : G.Carrier
  b : G.Carrier
  c : G.Carrier
  d : G.Carrier
  ra : a = G.rowType p b
  rb : b = G.rowType p a
  ca : G.sub a c
  db : G.sub b d
  co : G.sub c G.O
  do' : G.sub d G.O
  left : c = G.cell p b d
  right : d = G.cell p a c

def Phase.swap {G : Algebra} (q : G.Phase p) : G.Phase p :=
  ⟨q.b,q.a,q.d,q.c,q.rb,q.ra,q.db,q.ca,q.do',q.co,q.right,q.left⟩

theorem closeTail {a b c d} (ra : a = G.rowType p b) (lo : G.sub a c)
    (ac : G.sub a G.O) (cap : G.sub (G.cell p a c) d)
    (e : c = G.join a (G.cell p b d)) : c = G.cell p b d := by
  have t : G.sub (G.cell p G.O a) d :=
    fun _ h => cap (G.cellMono ac lo p h)
  have f : a = G.rowFn p b a := by rw [ra, ← G.rowFixed]
  have sub : G.sub a (G.cell p b d) := by
    conv => lhs; rw [f]
    exact G.cellMono (G.model.same _) t _
  conv => lhs; rw [e]
  exact Subtype.ext (funext fun _ => propext ⟨fun h => Or.elim h (fun u => sub u) id, Or.inr⟩)

def diagram (p : Schedule) : G.Phase p := by
  let f := G.rowType p
  let a := G.least (fun s => f (f s))
  let b := f a
  have ra : a = G.rowType p b := G.fixed fun _ _ h => G.rowAnti p (G.rowAnti p h)
  have ao : G.sub a G.O := by rw [ra]; exact G.rowCap p _
  have bo : G.sub b G.O := G.rowCap p _
  let next := fun x y s => G.join x (G.cell p y s)
  let c := G.least (fun s => next a b (next b a s))
  let d := next b a c
  have mono {x y s t} (k : G.sub s t) : G.sub (next x y s) (next x y t) :=
    fun _ h => Or.imp id (fun z => G.cellMono (G.model.same _) k p z) h
  have ec : c = next a b d := G.fixed fun _ _ h => mono (mono h)
  have ac : G.sub a c := by rw [ec]; exact fun _ h => .inl h
  have bd : G.sub b d := fun _ h => .inl h
  have dc : G.sub (G.cell p b d) c := by
    conv => rhs; rw [ec]
    exact fun _ h => .inr h
  have cd : G.sub (G.cell p a c) d := fun _ h => .inr h
  have step {x y s} (hx : G.sub x G.O) (hs : G.sub s G.O) : G.sub (next x y s) G.O :=
    fun _ h => Or.elim h (fun z => hx z) (fun z => G.cellCap hs _ z)
  have co : G.sub c G.O := fun _ h => h G.O (step ao (step bo (fun _ z => z)))
  exact ⟨a,b,c,d,ra,rfl,ac,bd,co,step bo co,G.closeTail ra ac ao cd ec,
    G.closeTail (b := a) rfl bd bo dc rfl⟩

def Phase.op {G : Algebra} (q : G.Phase p) := G.arr q.c q.a
def Phase.level {G : Algebra} (q : G.Phase p) := G.model.E q.op

theorem exchangeWith (q : G.Phase p) {v x}
    (inner : (G.model.E q.a).val (G.X p.height v))
    (outer : (G.arr G.O (G.cell p G.O q.a)).val (G.X p.height v))
    (hx : q.swap.level.val x) :
    q.level.val (G.app (G.Y p.height v) x) := by
  let M := G.model
  let W := G.blocks p.height v
  have ca : G.sub q.a G.O := fun _ h => q.co (q.ca h)
  have eq : q.a = G.rowFn p q.b q.a := by rw [q.ra, ← G.rowFixed]
  intro y hy
  have yy : M.mem (M.E q.a) y := fun z h => hy z (q.ca h)
  have st := W.hold (p := p) (s := q.a) inner yy
  have go : M.maps (M.pow x (width p.height)) (G.arr G.O q.b) q.swap.op :=
    fun _ z => M.power (s := q.swap.op) (t := q.swap.op) hx (M.same _) (width_pos p.height)
      (M.mono (s := G.O) (t := q.d) q.do' (M.same q.b) z)
  have ans := W.relay (p := p) outer (s := q.a) ca st go
  intro z hz
  change M.mem q.a _
  rw [eq]
  rw [q.left] at hz
  exact M.arrow.mp ans _ hz

theorem exchange (hp : 0 < p.height) (q : G.Phase p)
    {v x} (good : (G.blocks p.height v).Good) (hx : q.swap.level.val x) :
    q.level.val (G.app (G.Y p.height v) x) := by
  let M := G.model
  let W := G.blocks p.height v
  have ca : G.sub q.a G.O := fun _ h => q.co (q.ca h)
  have eq : q.a = G.rowFn p q.b q.a := by rw [q.ra, ← G.rowFixed]
  apply G.exchangeWith q _ (W.resetX good (M.same _) (M.stackV hp)) hx
  have h := W.resetX good (M.same _) (M.stackV (t := G.arr (G.cell p G.O q.a) q.b) hp)
  intro x hx
  change q.a.val _
  rw [eq]
  exact h _ (ca hx)

def Phase.seeds {G : Algebra} (q : G.Phase p) : G.Carrier :=
  ⟨fun z => q.level.val z ∧ q.swap.level.val z,
    fun _ h => ⟨q.level.property.1 h, q.swap.level.property.1 h⟩,
    fun _ h => q.level.property.2 h.1⟩

theorem phaseY (hp : 0 < p.height) (q : G.Phase p) {v} (good : (G.blocks p.height v).Good) :
    (G.model.E q.seeds).val (G.Y p.height v) :=
  fun _ h => ⟨G.exchange hp q good h.2, G.exchange hp q.swap good h.1⟩

theorem allRuns (hp : 0 < p.height) {v} (good : (G.blocks p.height v).Good) {z} (hz : G.rig z)
    (n : Nat) : G.nf (Nat.repeat (G.app (G.Y p.height v)) n z) := by
  let q := G.diagram p
  suffices hh : q.seeds.val (Nat.repeat (G.app (G.Y p.height v)) n z) from
    q.seeds.property.2 hh
  induction n with
  | zero => exact q.seeds.property.1 hz
  | succ n ih => exact G.phaseY hp q good _ ih

theorem at24All {z v} (hz : G.rig z) (hv : G.rig v) (n) :
    G.nf (Nat.repeat (G.app (G.Y 11 v)) n z) :=
  G.allRuns (p := .plain 11) (by decide : 0 < 11) ((G.blocks 11 v).initial hv (G.cLaw 11 v)) hz n

theorem phaseLast (hp : 0 < p.height) (q : G.Phase p) {v z}
    (good : (G.blocks p.height v).Good) (hz : q.seeds.val z)
    {y} (hy : G.model.mem (G.model.E (G.model.Q G.V)) y) :
    G.nf (G.app (G.app (G.Y p.height v) z) y) := by
  let M := G.model
  let W := G.blocks p.height v
  have go : M.maps (M.pow z (width p.height)) (G.arr G.O q.a) q.op :=
    fun _ h => M.power (s := q.op) (t := q.op) hz.1 (M.same _) (width_pos p.height)
      (M.mono (s := G.O) (t := q.c) q.co (M.same q.a) h)
  have lo : M.sub (M.Q M.V) (M.E M.L) := M.mono M.lv (M.same _)
  exact M.top (W.relay (p := p) (W.resetX good (M.same _) (M.stackV hp)) lo
    (W.hold (p := p) (W.resetX good M.lv (M.same _)) hy) go)

theorem angle {s t} (e : G.model.sub s (G.arr t G.H)) (i) :
    G.model.sub (G.model.turns i s) (G.arr (G.model.turns i t) G.H) := by
  induction i with
  | zero => exact e
  | succ i ih =>
    let M := G.model
    have h : M.sub (M.turns (i+1) t) (G.arr (M.turns i s) G.H) :=
      M.mono ih (fun _ a => M.top a)
    exact M.mono h (fun _ a => M.top a)

theorem stackAngle {s t} (hp : 0 < p.height) (h : G.model.sub s (G.arr t G.H)) :
    G.model.sub (G.model.turns p.height s) (G.model.Q (G.model.stack p t)) := by
  let M := G.model
  cases p with
  | plain i =>
    cases i with
    | zero => exact False.elim (Nat.lt_irrefl 0 hp)
    | succ i =>
      have k := G.angle h i
      exact M.mono (M.mono k (fun _ a => M.top a)) (fun _ a => M.bot a _)
  | tuned i b =>
    have k : M.sub (M.turns 2 s) (G.arr (M.widePair b t) G.H) := by
      have u : M.sub (M.turn s) (M.Q (M.bottomPair b t)) :=
        M.mono (M.mono h (fun _ a => M.top a)) (fun _ a => M.bot a _)
      exact M.mono (M.mono u (fun _ a => M.top a)) (fun _ a => M.top a)
    have f := G.angle k i
    have e : M.turns i (M.turns 2 s) = M.turns (i+2) s := by
      rw [Nat.add_comm i]
      clear hp f
      induction i with
      | zero => rfl
      | succ _ ih => exact congrArg M.turn ih
    rw [e] at f
    exact M.mono (M.mono f (fun _ a => M.top a)) (fun _ a => M.bot a _)

theorem seated (hp : 0 < p.height) (q : G.Phase p) :
    G.sub (G.model.turns (p.height+1) q.seeds) q.level := by
  let M := G.model
  have h : M.sub (M.turns p.height q.seeds) q.c := by
    conv => rhs; rw [q.left]
    change M.sub (M.turns p.height q.seeds) (M.Q (M.stack p q.swap.op))
    have hh : M.sub q.seeds (G.arr q.swap.op G.H) :=
      fun _ z => M.mono (M.same _) (fun _ a => M.top a) z.2
    exact G.stackAngle hp hh
  have u : M.sub q.op (G.arr (M.turns p.height q.seeds) G.H) :=
    M.mono h (fun _ a => M.top a)
  exact M.mono u (fun _ a => M.bot a _)

theorem folded (hp : 0 < p.height) (q : G.Phase p) :
    G.sub (G.model.turns (p.height+1) q.seeds) q.seeds :=
  fun _ h => ⟨G.seated hp q h, G.seated hp q.swap (G.model.turnsMono
    (show G.model.sub q.seeds q.swap.seeds from fun _ z => ⟨z.2,z.1⟩) (p.height+1) h)⟩

end Algebra
end Church.ForestReset
