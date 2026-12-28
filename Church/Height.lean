import Church.Raw

/-! The sharp uniform depth ceiling of report 354, for every raw label.
The upper bound is about the projection calculus. It does not bound output indices. -/
namespace Church.Height

open T

/-- Ceiling from the residue of the raw depth. Natural subtraction clamps at zero. -/
def cap (c h d : Nat) : Nat :=
  if d < 3 then 0 else
    h - (((d-3) % (c+3) + (c-2)) / (c-1))

/-- The operand and the application share a root. Only the operator is deeper. -/
def Bounded (c h : Nat) : Nat → T → Prop
  | d, .atom j => j ≤ cap c h d
  | d, .app a b => Bounded c h (d+1) a ∧ Bounded c h d b

variable {c h n d j k : Nat} {s t : T}

/-- Copied nodes move exactly one period. The first three levels start at zero. -/
theorem period (c h d : Nat) : cap c h d ≤ cap c h (d + (c+3)) := by
  by_cases hd : d < 3
  · simp [cap, hd]
  rw [cap, ite_eq_right hd, cap, ite_eq_right (by omega : ¬d + (c+3) < 3)]
  rw [show d + (c+3) - 3 = d - 3 + (c+3) by omega, Nat.add_mod_right]
  exact Nat.le_refl _

/-- Every new link loses one label, enough for at most c−1 additional levels. -/
theorem link (hc : c = 2 ∨ c = 3) (hk : k < c)
    (hj : j+1 ≤ cap c h d) : j ≤ cap c h (d+k) := by
  unfold cap at *
  split at hj
  · omega
  rw [ite_eq_right (by omega : ¬d+k < 3)]
  rcases hc with rfl | rfl <;> omega

/-- Every full period contains a site meeting the minimum ceiling. -/
theorem periodMinimum (hc : c = 2 ∨ c = 3) (h d : Nat) (hd : 3 ≤ d) :
    ∃ r < c+3, cap c h (d+r) = h - (6-c) := by
  refine ⟨c+2 - (d-3) % (c+3), ?_, ?_⟩
  · omega
  · rw [cap, ite_eq_right (by omega)]
    rcases hc with rfl | rfl <;> omega

private theorem copied (hc : Bounded c h d t) :
    Bounded c h (d + (c+3)) t := by
  induction t generalizing d with
  | atom j => exact Nat.le_trans hc (period c h d)
  | app a b ia ib =>
    change Bounded _ _ _ a ∧ Bounded _ _ _ b at hc
    exact ⟨by rw [show d + (c+3) + 1 = d + 1 + (c+3) by omega]
              exact ia hc.1, ib hc.2⟩

private theorem ladder {q : Nat}
    (ht : Bounded c h (d+q) t)
    (hl : ∀ i < q, j ≤ cap c h (d+i)) :
    Bounded c h d (grow t j q) := by
  induction q generalizing d with
  | zero => exact ht
  | succ q ih =>
    refine ⟨ih (d := d+1) ?_ ?_, hl 0 (Nat.zero_lt_succ q)⟩
    · rwa [show d+1+q = d+(q+1) by omega]
    · intro i hi
      rw [show d+1+i = d+(i+1) by omega]
      exact hl (i+1) (by omega)

private theorem repeated (hs : Bounded c h (d+1) s)
    (ht : Bounded c h d t) : Bounded c h d (rep s k t) := by
  induction k with
  | zero => exact ht
  | succ k ih => exact ⟨hs, ih⟩

/-- The ceiling is invariant under every legal step, even inside either operand. -/
theorem move_preserves (hc : c = 2 ∨ c = 3) (m : Move n c s t)
    (hs : Bounded c h d s) : Bounded c h d t := by
  induction m generalizing d with
  | lower hl => exact Nat.le_trans hl hs
  | erase => exact hs.2
  | op _ _ ih => exact ⟨ih hs.1, hs.2⟩
  | arg _ _ ih => exact ⟨hs.1, ih hs.2⟩
  | zero => exact repeated hs.1.2 hs.2
  | pos j a b y =>
    simp only [triple, Bounded] at hs ⊢
    refine ⟨⟨⟨ladder ?_ ?_, hs.1.1.2⟩, hs.1.2⟩, hs.2⟩
    · rw [show d+1+1+1+c = d+(c+3) by omega]
      exact copied hs.2
    · exact fun _ hi => link hc hi hs.1.1.1
  | fan =>
    simp only [triple, Bounded] at hs ⊢
    exact ⟨repeated hs.1.1.2 hs.1.2, hs.2⟩

theorem steps_preserve (hc : c = 2 ∨ c = 3) (r : Steps n c s t)
    (hs : Bounded c h d s) : Bounded c h d t := by
  induction r with
  | refl => exact hs
  | single m => exact move_preserves hc m hs
  | trans _ _ i j => exact j (i hs)

/-- Universal depth bound for the full tree starting at X_h M M M. -/
theorem residue_cap (hc : c = 2 ∨ c = 3) (r : Steps n c (start h) t) :
    Bounded c h 0 t := by
  apply steps_preserve hc r
  rcases hc with rfl | rfl <;> simp [start, triple, Bounded, cap]

/-- A raw label occurring anywhere at the indicated depth from the root. -/
inductive Occurs : T → Nat → Nat → Prop where
  | leaf (j : Nat) : Occurs (atom j) 0 j
  | op {a : T} {d j : Nat} (b : T) : Occurs a d j → Occurs (app a b) (d+1) j
  | arg {b : T} {d j : Nat} (a : T) : Occurs b d j → Occurs (app a b) d j

theorem label_cap {i : Nat} (o : Occurs t i j)
    (bound : Bounded c h d t) : j ≤ cap c h (d+i) := by
  induction o generalizing d with
  | leaf => exact bound
  | op _ _ ih =>
    have hp := ih (d:=d+1) bound.1
    rwa [Nat.add_right_comm d 1, Nat.add_assoc] at hp
  | arg _ _ ih => exact ih bound.2

/-- Even selecting unrelated branches at each level cannot beat this uniform bound. -/
theorem uniform_ceiling (hc : c = 2 ∨ c = 3) (r : Steps n c (start h) t)
    (hd : 3 ≤ d) (span : ∀ i < c+3, ∃ a, Occurs t (d+i) a ∧ j ≤ a) :
    j ≤ h - (6-c) := by
  obtain ⟨i, hi, he⟩ := periodMinimum hc h d hd
  obtain ⟨a, ha, hj⟩ := span i hi
  have hh := label_cap ha (residue_cap hc r)
  rw [Nat.zero_add, he] at hh
  exact Nat.le_trans hj hh

end Church.Height
