import Bridge.Confluence

/-! Any path reaching a normal form must build its entire depth, even
with the best choice of redex at every contraction. Each ordinary
contraction can at most double depth. -/
namespace Church.Beta
open T

def depth : T → Nat
  | var _ => 1
  | lam t => depth t + 1
  | app f x => max (depth f) (depth x) + 1

@[simp] theorem depth_shift (x : T) (k d : Nat) : depth (shift k d x) = depth x := by
  induction x generalizing d with
  | var => simp only [shift]; split <;> rfl
  | lam _ ih => simp only [shift,depth,ih]
  | app _ _ f a => simp only [shift,depth,f,a]

theorem depth_sub (a x : T) (d : Nat) : depth (sub x d a) ≤ depth a + depth x := by
  induction a generalizing d with
  | var =>
    simp only [sub]
    split
    · simp [depth]
    split <;> simp [depth]
  | lam _ ih =>
    simp only [sub,depth]
    have := ih (d+1)
    omega
  | app _ _ f a =>
    simp only [sub,depth]
    have := f d
    have := a d
    omega

theorem depth_C (n : Nat) : depth (C n) = n+3 := by
  have it : depth (iter (var 1) n (var 0)) = n+1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [iter, depth, depth, ih]
      omega
  simp only [C,depth,it]

/-- Exactly one β-contraction, at an arbitrary position. -/
inductive Single : T → T → Prop
  | beta (t x : T) : Single (app (lam t) x) (sub x 0 t)
  | left {a b} : Single a b → (c : T) → Single (app a c) (app b c)
  | right {a b} (c : T) : Single a b → Single (app c a) (app c b)
  | under {a b} : Single a b → Single (lam a) (lam b)

inductive Path : T → T → Nat → Prop
  | done (a : T) : Path a a 0
  | cons {a b c : T} {k : Nat} : Single a b → Path b c k → Path a c (k+1)

variable {a b c : T} {k m : Nat}

theorem Single.red (h : Single a b) : Red a b := by
  induction h with
  | beta => exact .beta _ _
  | left _ _ ih => exact ih.left _
  | right _ _ ih => exact .right _ ih
  | under _ ih => exact .under ih

theorem Path.red (h : Path a b k) : Red a b := by
  induction h with
  | done => exact .refl _
  | cons f _ ih => exact f.red.trans ih

private theorem Path.concat (h : Path a b k) (g : Path b c m) : Path a c (m+k) := by
  induction h with
  | done => exact g
  | cons f _ ih => exact .cons f (ih g)

private theorem Path.map (h : Path a b k) (f : T → T)
    (step : ∀ {u v}, Single u v → Single (f u) (f v)) : Path (f a) (f b) k := by
  induction h with
  | done => exact .done _
  | cons g _ ih => exact .cons (step g) ih

theorem Red.path (h : Red a b) : ∃ k, Path a b k := by
  induction h with
  | refl => exact ⟨_,.done _⟩
  | beta => exact ⟨_,.cons (.beta _ _) (.done _)⟩
  | trans _ _ f g => exact ⟨_,f.choose_spec.concat g.choose_spec⟩
  | left _ x ih => exact ⟨_,ih.choose_spec.map (fun t => app t x) (fun u => .left u x)⟩
  | right x _ ih => exact ⟨_,ih.choose_spec.map (app x) (fun u => .right x u)⟩
  | under _ ih => exact ⟨_,ih.choose_spec.map lam (fun u => .under u)⟩

theorem Single.depth_bound (h : Single a b) : depth b ≤ 2 * depth a := by
  induction h with
  | beta t x =>
    have := depth_sub t x 0
    simp only [depth]
    omega
  | left | right | under => simp only [depth]; omega

theorem Path.depth_bound (h : Path a b k) : depth b ≤ 2^k * depth a := by
  induction h with
  | done => simp
  | @cons a b c k f _ ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans ih (Nat.mul_le_mul_left _ f.depth_bound)

/-- A bound for *every* successful reduction, given any one witness.
Each application in the output numeral raises the depth by one. -/
theorem Path.numeral_bound {p : Nat} (h : Path a b k)
    (hb : Normal b) (w : Red a (C p)) :
    p + 3 ≤ 2^k * depth a := by
  have eq := h.red.normal_unique w hb (numeral_normal p)
  have := h.depth_bound
  rwa [eq,depth_C] at this

theorem depth61 : depth (linear 2) = 16 := by decide

theorem Path.bound61 {p n : Nat} (h : Path (app (linear 2) (C n)) b k)
    (hb : Normal b) (w : Red (app (linear 2) (C n)) (C p)) :
    p + 3 ≤ 2^k * (max 16 (n+3) + 1) := by
  simpa only [depth,depth_C,depth61] using h.numeral_bound hb w

end Church.Beta
