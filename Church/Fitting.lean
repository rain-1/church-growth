import Church.Fits

/-!
Report 340. A uniform reserve assignment starts the simulation. The
root of a copy may spend its two excess balances without disturbing
any old edge. Its funded price then pays for both of the new links.
-/
namespace Church.Reserve
open T Paint
local infixl:70 " ⊙ " => T.app

variable {h i H rb ra : Nat} {w b a : F} {W Y : T}

theorem Fits.box (p : Fits h W w Y) : Box w := by
  induction p with
  | leaf _ ok _ _ => exact ok
  | app _ _ _ _ _ _ ih => exact ih

theorem Fits.fund (p : Fits h W w Y) : rate h w ≤ root Y := by
  induction p with
  | leaf _ _ _ ok => exact ok
  | app _ _ _ _ _ _ ih => exact ih

theorem Fits.le (p : Fits h W w Y) : root W ≤ h := by
  induction p with
  | leaf ok _ _ _ => exact ok
  | app _ _ _ _ _ _ ih => exact ih

theorem Fits.flatten (p : Fits h W w Y) (r : Nat) :
    Fits h W (flat w.a) (changeRoot (max r (root Y)) Y) := by
  induction p with
  | @leaf i u g hi _ base paid =>
    exact .leaf hi (by simp [Box, flat]) base (Nat.le_trans paid (Nat.le_max_right r u))
  | @app a b A B f g G op arg edge outer inh _ ih =>
    refine .app op ih ?_ outer inh
    have ok := arg.box
    simp only [Box, Edge, flat] at *
    omega

private theorem charge_le_rate (s : F) (le : i ≤ h) : charge h s i ≤ rate h s := by
  unfold charge
  split <;> omega

/-- Two links and their guards, using the original root price as the
alternative source of funds in the expensive case. -/
theorem Fits.links (p : Fits h W w Y) (L : Links h i w b a H rb ra) (hi : i ≤ h) :
    Fits h (grow W i 2) L.x
      (changeRoot (max L.j (root Y)) Y ⊙ atom (max L.j (root Y)) ⊙
        atom L.q ⊙ atom L.q ⊙ atom L.j) := by
  have q : L.q ≤ max L.j (root Y) := by
    rcases L.paid with low | high
    · exact Nat.le_trans low (Nat.le_max_left _ _)
    · have affordable : (h+1)*(w.a-3) ≤ rate h w :=
        Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      exact Nat.le_trans high (Nat.le_trans affordable
        (Nat.le_trans p.fund (Nat.le_max_right _ _)))
  refine .app (.app (p.flatten L.j) (.leaf hi L.by' L.sy L.jy) L.ew ?_ ?_)
    (.leaf hi L.bx L.sx L.jx) L.ey (Nat.le_refl _) ?_
  · exact Nat.le_of_eq (root_change _ _)
  · exact Nat.le_trans (charge_le_rate _ p.le) (Nat.le_trans L.jy q)
  · exact Nat.le_trans (charge_le_rate _ hi) (Nat.le_trans L.jx L.inner)

private def cap : T → Nat
  | atom j => j
  | app f x => max (cap f) (cap x)

private theorem flat_fit (t : T) (ok : cap t ≤ h) :
    ∃ Y, Fits h t (flat (10*h)) Y ∧ root Y = rate h (flat (10*h)) := by
  induction t with
  | atom j =>
    change j ≤ h at ok
    exact ⟨_, .leaf ok (by simp [Box,flat]) (Nat.mul_le_mul_left _ ok) (Nat.le_refl _), rfl⟩
  | app f x ih ig =>
    rw [cap, Nat.max_le] at ok
    obtain ⟨A,p,pa⟩ := ih ok.1
    obtain ⟨B,q,pb⟩ := ig ok.2
    exact ⟨_, .app p q (by simp [Edge,flat]) (Nat.le_of_eq pa) (charge_le_rate _ p.le),pb⟩

theorem initial (t : T) : ∃ h f Y, Fits h t f Y := by
  obtain ⟨Y,p,_⟩ := flat_fit t (Nat.le_refl _)
  exact ⟨_,_,Y,p⟩

end Church.Reserve
