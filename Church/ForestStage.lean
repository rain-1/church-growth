import Church.ForestAlgebra

/-! Report 452. The exact meaning of V and two finite induction tests. -/
namespace Church.ForestReset.Algebra
variable (G : Algebra)

theorem iteratesIff (d : G.T) :
    G.V.val d ↔ ∀ (r : G.T), G.rig r → ∀ n, G.nf (Nat.repeat (G.app d) n r) := by
  constructor
  · rintro ⟨s, hs⟩ r hr n
    apply s.property.2
    induction n with
    | zero => exact s.property.1 hr
    | succ _ ih => exact hs _ ih
  · intro h
    let s : G.Carrier :=
      ⟨fun x => ∃ r, G.rig r ∧ ∃ n, x = Nat.repeat (G.app d) n r,
       fun x hx => ⟨x, hx, 0, rfl⟩, by
        rintro _ ⟨r, hr, n, rfl⟩
        exact h r hr n⟩
    refine ⟨s, ?_⟩
    rintro _ ⟨r, hr, n, rfl⟩
    exact ⟨r, hr, n+1, rfl⟩

def stage (d : G.T) (n : Nat) (x : G.T) :=
  ∃ r, G.rig r ∧ ∃ j ≤ n, x = Nat.repeat (G.app d) j r

theorem unrollStage {d x n} (hx : G.stage d (n+1) x) :
    G.rig x ∨ ∃ a, G.stage d n a ∧ x = G.app d a := by
  obtain ⟨r, hr, j, hj, rfl⟩ := hx
  cases j with
  | zero => exact .inl hr
  | succ j => exact .inr ⟨_, ⟨r, hr, j, Nat.le_of_succ_le_succ hj, rfl⟩, rfl⟩

/-- Choose observations on one fixed input, all pairs, or both. -/
theorem stageTest (d u : G.T) (one pairs : Prop) (hu : one → G.nf u)
    (step : ∀ (s : G.T → Prop),
      (∀ a, s a → G.nf a) →
      (one → ∀ a, s a → G.rig (G.app a u)) →
      (pairs → ∀ a, s a → ∀ b, s b → G.rig (G.app a b)) →
      ∀ a, s a →
      G.nf (G.app d a) ∧ (one → G.rig (G.app (G.app d a) u)) ∧
      (pairs → ∀ b, s b → G.rig (G.app (G.app d a) b) ∧
        G.rig (G.app (G.app d a) (G.app d b)))) :
    G.V.val d := by
  have inv (n) :
      (∀ a, G.stage d n a → G.nf a) ∧
      (one → ∀ a, G.stage d n a → G.rig (G.app a u)) ∧
      (pairs → ∀ a, G.stage d n a → ∀ b, G.stage d n b → G.rig (G.app a b)) := by
    induction n with
    | zero =>
      have rigid : ∀ a, G.stage d 0 a → G.rig a := by
        rintro _ ⟨r, hr, j, hj, rfl⟩
        rw [Nat.eq_zero_of_le_zero hj]
        exact hr
      exact ⟨fun _ h => G.incl (rigid _ h), fun i _ h => G.append (rigid _ h) (hu i),
        fun _ _ h _ g => G.append (rigid _ h) (G.incl (rigid _ g))⟩
    | succ n ih =>
      have next := step (G.stage d n) ih.1 ih.2.1 ih.2.2
      have nf : ∀ a, G.stage d (n+1) a → G.nf a := by
        intro a ha
        rcases G.unrollStage ha with r | ⟨x, h, rfl⟩
        · exact G.incl r
        · exact (next _ h).1
      refine ⟨nf, ?_, ?_⟩
      · intro i a ha
        rcases G.unrollStage ha with r | ⟨x, h, rfl⟩
        · exact G.append r (hu i)
        · exact (next _ h).2.1 i
      · intro p a ha b hb
        rcases G.unrollStage ha with r | ⟨x, h, rfl⟩
        · exact G.append r (nf b hb)
        rcases G.unrollStage hb with t | ⟨y, g, rfl⟩
        · exact ((next _ h).2.2 p b ⟨b, t, 0, Nat.zero_le _, rfl⟩).1
        · exact ((next _ h).2.2 p y g).2
  exact (G.iteratesIff d).mpr (fun r hr n => (inv n).1 _ ⟨r, hr, n, Nat.le_refl _, rfl⟩)

end Church.ForestReset.Algebra
