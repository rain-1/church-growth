import Church.Evaluation

/-!
Parallel contraction preserves the exact count of any completed run.
The proof strips the uncontracted application spine and separately checks
the saturated redex. No reduction strategy is assumed for its arguments.
-/
namespace Church
open T
local infixl:70 " ⊙ " => T.app
local notation "Z" => T.atom 0

inductive Par (n c : Nat) : T → T → Prop where
  | atom (j : Nat) : Par n c (T.atom j) (T.atom j)
  | app {a a' b b' : T} :
      Par n c a a' → Par n c b b' → Par n c (a ⊙ b) (a' ⊙ b')
  | zero {a a' b b' : T} : Par n c a a' → Par n c b b' →
      Par n c (Z ⊙ a ⊙ b) (rep a' n b')
  | pos (j : Nat) {a a' b b' y y' : T} :
      Par n c a a' → Par n c b b' → Par n c y y' →
      Par n c (triple (T.atom (j+1)) a b y) (triple (grow y' j c) a' b' y')

variable {a b d a' b' y y' : T} {n c j k : Nat}

theorem Par.refl (n c : Nat) (a : T) : Par n c a a := by
  induction a with
  | atom => exact .atom _
  | app _ _ f x => exact .app f x

theorem Par.repeat (h : Par n c a a') (g : Par n c b b') (k : Nat) :
    Par n c (rep a k b) (rep a' k b') := by
  induction k with
  | zero => exact g
  | succ k ih => exact .app h ih

theorem Par.growing (h : Par n c a a') (j m : Nat) :
    Par n c (grow a j m) (grow a' j m) := by
  induction m with
  | zero => exact h
  | succ m ih => exact .app ih (.atom _)

theorem Par.tripleGrow (ha : Par n c a a') (hb : Par n c b b')
    (hy : Par n c y y') (j : Nat) :
    Par n c (triple (grow y j c) a b y) (triple (grow y' j c) a' b' y') :=
  .app (.app (.app (hy.growing _ _) ha) hb) hy

/-- A nonnegative excess means the spine has at least as many arguments as
the first redex needs. Further applications must be handled by congruence. -/
private def excess : T → Int
  | atom 0 => -2
  | atom (_+1) => -3
  | app f _ => excess f + 1

private theorem excess_plug (a : T) (xs : List T) :
    excess (plug a xs) = excess a + xs.length := by
  induction xs generalizing a with
  | nil => simp [plug]
  | cons x xs ih =>
    rw [plug, ih, excess, List.length_cons]
    omega

private theorem par_outer (h : Par n c (a ⊙ b) d) (he : 0 ≤ excess a) :
    ∃ a' b', Par n c a a' ∧ Par n c b b' ∧ d = a' ⊙ b' := by
  cases h with
  | app f x => exact ⟨_, _, f, x, rfl⟩
  | zero => simp [excess] at he
  | pos => simp [excess] at he

private theorem fromEnd {motive : List T → Prop} (xs : List T)
    (nil : motive []) (snoc : ∀ ys x, motive ys → motive (ys ++ [x])) : motive xs := by
  suffices hh : ∀ ls : List T, motive ls.reverse by simpa using hh xs.reverse
  intro ls
  induction ls with
  | nil => exact nil
  | cons x ls ih => rw [List.reverse_cons]; exact snoc _ x ih

private theorem par_spine {xs : List T} (h : Par n c (plug a xs) d) (he : 0 ≤ excess a) :
    ∃ a' ys, Par n c a a' ∧ d = plug a' ys ∧
      ∀ p q, Par n c p q → Par n c (plug p xs) (plug q ys) := by
  induction xs using fromEnd generalizing d with
  | nil => exact ⟨_, [], h, rfl, fun _ _ e => e⟩
  | snoc xs x ih =>
    rw [plug_end] at h
    obtain ⟨u, v, hu, hv, rfl⟩ := par_outer h (by rw [excess_plug]; omega)
    obtain ⟨a', ys, ha, rfl, liftP⟩ := ih hu
    refine ⟨a', ys ++ [v], ha, (plug_end ..).symm, ?_⟩
    intro p q e
    rw [plug_end, plug_end]
    exact .app (liftP p q e) hv

theorem Run.par (r : Run n c a k) (p : Par n c a b) : Run n c b k := by
  induction r generalizing b with
  | done =>
    cases p
    exact .done
  | save r ih =>
    cases p with
    | app f x =>
      cases f
      exact .save (ih x)
  | zero a x xs r ih =>
    obtain ⟨t, ys, h, rfl, liftP⟩ := par_spine p (by simp [excess])
    cases h with
    | app f hx =>
      cases f with
      | app z ha =>
        cases z
        exact .zero _ _ _ (ih (liftP _ _ (ha.repeat hx n)))
    | zero ha hx => exact ih (liftP _ _ (ha.repeat hx n))
  | pos j a x y xs r ih =>
    obtain ⟨t, ys, h, rfl, liftP⟩ := par_spine p (by simp [triple, excess])
    cases h with
    | app f hy =>
      cases f with
      | app g hx =>
        cases g with
        | app z ha =>
          cases z
          exact .pos _ _ _ _ _ (ih (liftP _ _ (ha.tripleGrow hx hy j)))
    | pos _ ha hx hy => exact ih (liftP _ _ (ha.tripleGrow hx hy j))

end Church
