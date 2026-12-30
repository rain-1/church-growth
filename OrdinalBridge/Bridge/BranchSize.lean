import Bridge.Uniform

/-! Report 537. The number of constructors in a branch can be bounded
without looking at any index. A collapse inserts a linear context each time. -/
namespace Church.Buchholz
open Term

/-- Count all principals in all lists, ignoring their indices. -/
def nodes : Term → Nat
  | nil => 0
  | cons _ a t => nodes a + nodes t + 1

theorem nodes_plus (a : Term) : nodes (plusOne a) = nodes a + 1 := by
  induction a with
  | nil => rfl
  | cons i a t _ ih => simp only [plusOne, nodes, ih]; omega

theorem nesting_nodes (a : Term) : nesting a ≤ nodes a := by
  induction a <;> simp only [nesting, nodes] <;> omega

theorem cost_nodes (a : Term) : cost a ≤ nodes a + 1 := by
  induction a with
  | nil => exact Nat.le_refl _
  | cons i a t ia it =>
    have := nesting_nodes a
    simp only [cost, nodes]
    omega

variable {u : Nat} {C : Term → Term}

theorem Path.nodes_fill (p : Path u C) (a : Term) :
    nodes (C a) = nodes (C nil) + nodes a := by
  induction p with
  | hole => exact (Nat.zero_add _).symm
  | wrap _ _ ih => simp only [D, nodes, ih]; omega
  | pre _ _ _ ih => simp only [nodes, ih]; omega

theorem nodes_seed (p : Path u C) (t : Nat) :
    nodes (seed u C t) = t * nodes (C (cap u)) + 1 := by
  induction t with
  | zero => simp [seed, one, D, nodes]
  | succ t ih =>
    rw [seed, D, nodes, p.nodes_fill (seed u C t), ih, Nat.succ_mul, p.nodes_fill (cap u)]
    simp only [cap, D, nodes]
    omega

theorem nodes_copies (i : Nat) (a : Term) (t : Nat) :
    nodes (copies i a t) = t * (nodes a + 1) := by
  induction t with
  | zero => simp [copies, nodes]
  | succ t ih => rw [copies, nodes, ih, Nat.succ_mul]; omega

private def Small (a : Term) (v : View) : Prop :=
  ∀ f, v = .lim f → ∀ t, nodes (f t) ≤ (t+1) * nodes a

private theorem nodes_wrap {a : Term} {v : View} (g : Good a v) (h : Small a v)
    (i : Nat) : Small (D i a) (wrapView i v) := by
  intro f eq t
  cases g with
  | zero => cases i <;> cases eq
  | succ s =>
    cases eq
    simp only [nodes_copies, D, nodes, nodes_plus, Nat.succ_mul, Nat.mul_succ]
    omega
  | @openHole u C p =>
    simp only [wrapView] at eq
    split at eq
    · cases eq
      (simp only [collapse, D, nodes])
      rw [p.nodes_fill (seed u C t), nodes_seed p t,
        p.nodes_fill (cap u)]
      simp only [cap, D, nodes, Nat.succ_mul, Nat.mul_succ]
      omega
    · cases eq
  | lim b =>
    cases eq
    have := h _ rfl t
    simp only [D, nodes, Nat.add_zero, Nat.mul_succ]
    omega

private theorem nodes_cons {a b : Term} {x y : View} (ga : Good a x) (gb : Good b y)
    (ha : Small a x) (hb : Small b y) (i : Nat) :
    Small (cons i a b) (consView i a x y) := by
  cases gb with
  | zero => exact nodes_wrap ga ha i
  | succ s => intro f eq; cases eq
  | openHole p => intro f eq; cases eq
  | lim b =>
    intro f eq t
    cases eq
    have := hb _ rfl t
    simp only [nodes, Nat.mul_succ, Nat.mul_add]
    have ge : nodes a ≤ (t+1) * nodes a := Nat.le_mul_of_pos_left (nodes a) (Nat.succ_pos t)
    omega

private theorem nodes_view (a : Term) : Small a (view a) := by
  induction a with
  | nil => intro f eq; cases eq
  | cons i a t ha ht => exact nodes_cons (view_good a) (view_good t) ha ht i

theorem nodes_step_tight {a : Term} (oa : OT a) (ca : a < D 1 nil) (nz : a ≠ nil)
    (lim : ∀ s, a ≠ plusOne s) (t : Nat) : nodes (step a t) ≤ (t+1) * nodes a := by
  rcases view_countable oa ca nz with ⟨s, _, eq⟩|⟨f, eq, _⟩
  · exact False.elim (lim s eq)
  · simp only [step,eq]
    exact nodes_view a f eq t

theorem nodes_step {a : Term} (oa : OT a) (ca : a < D 1 nil) (nz : a ≠ nil)
    (lim : ∀ s, a ≠ plusOne s) (t : Nat) : nodes (step a t) ≤ (t+2) * nodes a :=
  Nat.le_trans (nodes_step_tight oa ca nz lim t)
    (Nat.mul_le_mul_right _ (Nat.le_succ (t+1)))

end Church.Buchholz
