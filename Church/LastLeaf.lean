import Church.Context540
import Church.Fan

/-! Report 545. After an exceptional leaf only zero roots are possible.
After admitting reverse-zero, restrict the fold from 0 to 1 as below. -/
namespace Church.LastLeaf
open T Context540
local infixl:70 " ⊙ " => T.app
variable {s : Bool} {h d j k : Nat} {a b f y : T} {flag : Bool}

/-- All immediate children are below their internal cap. -/
def Low (h d : Nat) : T → Prop
  | atom _ => True
  | app f a => root f ≤ cap h (d+1) ∧ Low h d a

def Clean (s : Bool) (h d : Nat) : T → Prop
  | atom _ => True
  | app f a => (s = true ∨ 0 < root f → Low h d a) ∧ Clean s h (d+1) f ∧ Clean s h d a

theorem internal (p : Good h d true a) : root a ≤ cap h d := by
  induction a with
  | atom => exact p
  | app _ _ _ ih => exact ih p.2

private theorem inc (h d : Nat) : cap h d ≤ cap h (d+5) := by
  unfold cap
  split <;> split <;> omega

theorem low_shift (p : Low h d a) : Low h (d+5) a := by
  induction a with
  | atom => trivial
  | app f a _ ih => exact ⟨Nat.le_trans p.1 (inc h (d+1)), ih p.2⟩

theorem clean_shift (p : Clean s h d a) : Clean s h (d+5) a := by
  induction a generalizing d with
  | atom => trivial
  | app f a ih ia =>
    exact ⟨fun pos => low_shift (p.1 pos), ih p.2.1, ia p.2.2⟩

structure Law (s : Bool) (h : Nat) (a b : T) : Prop where
  roots : root b ≤ root a
  low : ∀ {d}, Low h d a → Low h d b
  good : ∀ {d flag}, Good h d flag a → Clean s h d a → Good h d flag b
  clean : ∀ {d}, Good h d false a → Clean s h d a → Clean s h d b

theorem Law.op (p : Law s h a b) (t : T) : Law s h (a ⊙ t) (b ⊙ t) :=
  ⟨Nat.le_refl _, fun q => ⟨Nat.le_trans p.roots q.1,q.2⟩,
    fun g c => ⟨p.good g.1 c.2.1,g.2⟩,
    fun g c => ⟨fun r => c.1 (r.imp_right (fun v => Nat.lt_of_lt_of_le v p.roots)), p.clean g.1 c.2.1,c.2.2⟩⟩

theorem Law.arg (p : Law s h a b) (t : T) : Law s h (t ⊙ a) (t ⊙ b) :=
  ⟨p.roots, fun q => ⟨q.1,p.low q.2⟩, fun g c => ⟨g.1,p.good g.2 c.2.2⟩,
    fun g c => ⟨fun r => p.low (c.1 r), c.2.1,p.clean (weaken g.2) c.2.2⟩⟩

theorem low_rep (ha : root a ≤ cap h (d+1)) (hb : Low h d b) (k : Nat) :
    Low h d (rep a k b) := by
  induction k with
  | zero => exact hb
  | succ k ih => exact ⟨ha,ih⟩

theorem repeat_ok (ha : root a ≤ cap h (d+1)) (ca : Clean s h (d+1) a)
    (cb : Clean s h d b) (q : s = true ∨ 0 < root a → Low h d b) (k : Nat) :
    Clean s h d (rep a k b) := by
  induction k with
  | zero => exact cb
  | succ k ih => exact ⟨fun r => low_rep ha (q r) k,ca,ih⟩

theorem many (h j k : Nat) (a b : T) : Law s h (atom j ⊙ a ⊙ b) (rep a k b) := by
  refine ⟨Nat.le_of_eq (root_rep a b k),fun q => low_rep (a:=a) q.1 q.2 k,?_,?_⟩
  · intro d flag g _
    have ga : Good h (d+1) false a := weaken g.1.2
    have gb : Good h d true b := g.2
    apply weaken
    induction k with
    | zero => exact gb
    | succ k ih => exact ⟨ga,ih⟩
  · exact fun g c => repeat_ok (internal g.1.2) c.2.1.2.2 c.2.2 c.1 k

theorem forward (hh : 5 ≤ h) (j : Nat) (a b y : T) :
    Law s h (triple (atom (j+1)) a b y) (triple (grow y j 2) a b y) := by
  refine ⟨Nat.le_refl _, fun q => q,
    fun g _ => (Edit.forward j a b y).preserve hh g,?_⟩
  intro d g c
  have link : Clean s h (d+3) (grow y j 2) :=
    ⟨fun _ => trivial,⟨fun _ => trivial,clean_shift c.2.2,trivial⟩,trivial⟩
  exact ⟨c.1,⟨c.2.1.1,⟨fun _ => c.2.1.2.1.1 (.inr (Nat.zero_lt_succ j)),link,c.2.1.2.1.2.2⟩,
    c.2.1.2.2⟩,c.2.2⟩

theorem backward (hh : 5 ≤ h) (a b y : T) (ok : (s = true ∨ 0 < j) ∨ ∀ d, Low h (d+2) a) :
    Law s h (triple (grow y j 2) a b y) (triple (atom (j+1)) a b y) := by
  refine ⟨Nat.le_refl _,fun q => q,
    fun g _ => (Edit.backward j a b y).preserve hh g,?_⟩
  intro d g c
  exact ⟨c.1,⟨c.2.1.1,⟨fun _ => ok.elim c.2.1.2.1.1 (fun t => t d),trivial,c.2.1.2.1.2.2⟩,c.2.1.2.2⟩,c.2.2⟩

theorem ordinary (hh : 5 ≤ h) (e : Edit a b) : Law true h a b := by
  induction e with
  | lower l => exact ⟨l,fun _ => trivial,fun g _ => Nat.le_trans l g,fun _ _ => trivial⟩
  | erase f a => exact ⟨Nat.le_refl _,fun q => q.2,fun g _ => weaken g.2,fun _ c => c.2.2⟩
  | op a _ ih => exact ih.op a
  | arg f _ ih => exact ih.arg f
  | many j k a b => exact many h j k a b
  | forward j a b y => exact forward hh j a b y
  | backward j a b y => exact backward hh a b y (.inl (.inl rfl))

theorem last (hh : 5 ≤ h) (p : Reach h a) : Clean true h 0 a := by
  induction p with
  | start => simp [start,triple,Clean,Low]
  | step q e ih => exact (ordinary hh e).clean (limit hh q) ih

theorem single (p : Clean s h d (rep a (k+2) b)) :
    root a ≤ cap h (d+1) := by
  by_cases z : 0 < root a
  · exact (p.1 (.inr z)).1
  · omega

theorem inverse (h k : Nat) (a b : T) :
    Law false h (rep a (k+2) b) (atom 0 ⊙ a ⊙ b) := by
  have low {d : Nat} (q : Low h d (rep a k b)) : Low h d b := by
    induction k with
    | zero => exact q
    | succ _ ih => exact ih q.2
  have clean {d : Nat} (q : Clean false h d (rep a k b)) : Clean false h d b := by
    clear low
    induction k with
    | zero => exact q
    | succ _ ih => exact ih q.2.2
  refine ⟨Nat.le_of_eq (root_rep a b _).symm,fun q => ⟨q.1,low q.2.2⟩,?_,?_⟩
  · intro d flag g c
    apply (guard_zero g).mpr
    have q := single c
    have z := g.1
    cases a with
    | atom => exact q
    | app => exact z
  · intro d g c
    have tail (r : false = true ∨ 0 < root a) : Low h d b := low (c.1 r).2
    exact ⟨tail,⟨by simp [root],trivial,c.2.1⟩, clean c.2.2.2.2⟩

theorem lower (h : Nat) (p : j ≤ k) : Law s h (atom k) (atom j) :=
  ⟨p,fun _ => trivial,fun g _ => Nat.le_trans p g,fun _ _ => trivial⟩

theorem erase (h : Nat) (f a : T) : Law s h (f ⊙ a) a :=
  ⟨Nat.le_refl _,fun q => q.2,fun g _ => weaken g.2,fun _ c => c.2.2⟩

theorem relax (p : Clean true h d a) : Clean false h d a := by
  induction a generalizing d with
  | atom => trivial
  | app f a ih ia =>
    exact ⟨fun _ => p.1 (.inl rfl),ih p.2.1,ia p.2.2⟩

/-- Arbitrary initial positive folds, followed by contextual edits
including reverse-zero and guarded positive folds. -/
inductive Route (h : Nat) : T → Prop where
  | old {a : T} (p : Reach h a) : Route h a
  | step {a b : T} (r : Route h a) (e : Law false h a b) : Route h b

theorem bounded (hh : 5 ≤ h) (p : Route h a) :
    Good h 0 false a ∧ Clean false h 0 a := by
  induction p with
  | old q => exact ⟨limit hh q,relax (last hh q)⟩
  | step _ e ih => exact ⟨e.good ih.1 ih.2,e.clean ih.1 ih.2⟩

/-- Exact local obstruction for the only remaining kind of fold. -/
theorem exception (p : Clean false h d (triple (grow y 0 2) a b y)) :
    Clean false h d (triple (atom 1) a b y) ↔ Low h (d+2) a := by
  constructor
  · intro q; exact q.2.1.2.1.1 (.inr (by decide))
  · intro q
    exact ⟨p.1,⟨p.2.1.1,⟨fun _ => q,trivial,p.2.1.2.1.2.2⟩,p.2.1.2.2⟩,p.2.2⟩

end Church.LastLeaf
