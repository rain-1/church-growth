import Church.Code

/-! Local edits for every successor and ordinary limit, for any permitted
staircase length. Only the transition at a matching open hole is external. -/
namespace Church.Stairs
open T Buchholz Buchholz.Term
local infixl:70 " ⊙ " => T.app
local notation "S" => T.atom 1
local notation "M" => T.atom 0
variable {n c x y j i R : Nat} {xs : List Nat} {A B V Z Q : T} {a b t : Term}

def Paid (n c x : Nat) (V : T) : Prop :=
  ∀ A B, Basic n c (S ⊙ A ⊙ B ⊙ V) (rep A (x+4) B ⊙ V)

theorem budget4 (hn : 2 ≤ n) (hx : x ≤ y) (hy : n^n ≤ y) : x+4 ≤ n^y := by
  have sq : 4 ≤ n^n := Nat.le_trans (show 4 ≤ 2^2 by decide)
    (Nat.le_trans (Nat.pow_le_pow_left hn 2) (Nat.pow_le_pow_right (by omega) hn))
  have g : ∀ i, 4 ≤ i → i+4 ≤ 2^i := by
    intro i hi
    induction hi with
    | refl => decide
    | @step i _ ih => rw [Nat.pow_succ]; omega
  exact Nat.le_trans (by omega) (Nat.le_trans (g y (by omega)) (Nat.pow_le_pow_left hn y))

theorem paid_run (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (r : Run n c (observe V) y) (hx : x ≤ y) : Paid n c x V :=
  fun A B => Transport.paidFan hn hc (.refl V) r 0 A B
    (budget4 hn hx (Nat.le_trans (Nat.le_max_left _ _) (r.fan_budget hn)))

theorem paid_width (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (hx : x ≤ width V) :
    Paid n c x V :=
  fun A B => Steps.toBasic (.single (.fan 0 A B V (by omega)
    (budget4 hn (Nat.le_trans hx (Nat.le_max_right _ _)) (Nat.le_max_left _ _)))) hn hc

theorem Paid.fan (p : Paid n c x V) (A B : T) (h : y ≤ x+4) :
    Basic n c (S ⊙ A ⊙ B ⊙ V) (rep A y B ⊙ V) :=
  .trans (p A B) ((Basic.fewer _ _ h).left _)

theorem finish (p : Paid n c x V) (e : Basic n c Q S)
    (A : T) (h : y ≤ x+2) :
    Basic n c (S ⊙ Q ⊙ A ⊙ V) (S ⊙ (S ⊙ rep Q y A) ⊙ V) :=
  .trans (p.fan _ _ (show y+2 ≤ x+4 by omega)) ((e.both (e.left _)).left _)

def Edit (n c x : Nat) (Z Q : T) : Prop :=
  ∀ V, Paid n c x V → Basic n c (Z ⊙ V) (S ⊙ (S ⊙ Q) ⊙ V)

theorem Edit.up (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (e : Edit n c x Z Q) (low : Basic n c Q S) (A : T) (h : y ≤ x+2) :
    Edit n c x (S ⊙ Z ⊙ A) (rep (S ⊙ Q) y A) := by
  intro V p
  let W := rep Z (x+3) A
  have ww (k : Nat) : k ≤ width (rep Z k A) := by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih => exact Nat.succ_le_succ ih
  have pw : Paid n c x W := paid_width hn hc
    (Nat.le_trans (show x ≤ x+3 by omega) (ww _))
  have drop : Basic n c W A := Basic.fewer Z A (Nat.zero_le _)
  exact (p _ _).trans (((e _ pw).left V).trans
    (((drop.right _).left V).trans (finish p ((Basic.erase _ _).trans low) _ h)))

/-- Move through the whole prefix of a block. All intermediate returns
make a single copy. Only the outermost return needs y copies. -/
theorem Edit.lift (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3)
    (e : Edit n c x Z Q) (low : Basic n c Q S)
    (pos : ∀ k ∈ xs, 1 ≤ k) (A : T) (h : y ≤ x+2) :
    Edit n c x (wrap xs Z ⊙ A) (rep (wrap xs Q) y A) := by
  induction xs generalizing y A with
  | nil => exact e.up hn hc low A h
  | cons k ks ih =>
    have u : Edit n c x (wrap ks Z ⊙ atom k) (wrap ks Q ⊙ atom k) :=
      ih (fun i hi => pos i (by simp [hi])) _ (show 1 ≤ x+2 by omega)
    exact u.up hn hc ((Basic.erase _ _).trans (.lower (pos k (by simp)))) _ h

theorem at_unit (h : Enc R (plusOne a) A B) (n c x : Nat) :
    ∃ Q, Enc R a A Q ∧ Edit n c x B Q := by
  obtain ⟨Q,hq,e⟩ := h.split n c
  exact ⟨Q,hq,fun V p => (e.left V).trans (p.fan S Q (show 2 ≤ x+4 by omega))⟩

theorem successor (h : Enc R (plusOne a) A B) (p : Paid n c x V) :
    ∃ Q, Enc R a A Q ∧ Basic n c (S ⊙ B ⊙ V) (rep M x (S ⊙ Q) ⊙ V) := by
  obtain ⟨Q,hq,e⟩ := h.split n c
  have trim : Basic n c (rep S (x+1) Q) (rep M x (S ⊙ Q)) := by
    rw [Nat.add_comm x 1, rep_add]
    exact (Basic.lower (by decide : 0 ≤ 1)).repBoth (.refl _) _
  exact ⟨Q,hq, ((Basic.erase _ _).left V).trans ((e.left V).trans
    ((p.fan _ _ (show x+1 ≤ x+4 by omega)).trans (trim.left V)))⟩

theorem Enc.many (sh : Shape R i a xs j) (arg : Enc R a (atom j) Z) (A : T) (x : Nat) :
    Enc R (copies i a x) A (rep (wrap xs Z) x A) := by
  induction x generalizing A with
  | zero => exact .empty _
  | succ x ih =>
    rw [show x+1 = 1+x by omega, rep_add, Nat.add_comm 1 x]
    exact .cons sh arg (ih _)

/-- Exactly the missing positive-terminal operation. It is local to one
principal whose argument exposes a hole of matching or higher index. -/
def Hole (R n c : Nat) : Prop :=
  ∀ {i j u : Nat} {b : Term} {xs : List Nat} {Z : T} {C : Term → Term},
    Shape R i b xs j → Enc R b (atom j) Z → view b = .openHole u C → i ≤ u →
    ∀ A x, 2 ≤ x → ∃ Q, Enc R (collapse i u C x) A Q ∧ Edit n c x (wrap xs Z ⊙ A) Q

theorem limit (hn : 2 ≤ n) (hc : c = 2 ∨ c = 3) (holes : Hole R n c)
    (hx : 2 ≤ x) (h : Enc R a A B) {f : Nat → Term} (v : view a = .lim f) :
    ∃ Q, Enc R (f x) A Q ∧ Edit n c x B Q := by
  induction h generalizing f with
  | empty => contradiction
  | @cons i j b t xs A Z B sh arg tail ih it =>
    rw [view] at v
    cases vt : view t with
    | succ | openHole => rw [vt] at v; contradiction
    | lim g =>
      rw [vt] at v
      cases v
      obtain ⟨Q,hq,e⟩ := it vt
      exact ⟨Q,.cons sh arg hq,e⟩
    | zero =>
      have tz := view_good t
      rw [vt] at tz
      cases tz
      cases tail
      rw [vt, consView] at v
      cases vb : view b with
      | zero =>
        rw [vb] at v
        cases i <;> contradiction
      | succ s =>
        rw [vb] at v
        cases v
        have bs := view_good b
        rw [vb] at bs
        cases bs
        obtain ⟨Q,hq,e⟩ := at_unit arg n c x
        have nz : plusOne s ≠ nil := by cases s <;> intro h <;> cases h
        exact ⟨_, Enc.many (sh.replace nz s) hq _ _,
          e.lift hn hc (hq.trim.trans (.lower sh.pos.1)) sh.pos.2 _ (by omega)⟩
      | lim g =>
        rw [vb] at v
        cases v
        obtain ⟨Q,hq,e⟩ := ih vb
        have nz : b ≠ nil := by rintro rfl; contradiction
        exact ⟨_, .cons (sh.replace nz (g x)) hq (.empty _),
          e.lift hn hc (hq.trim.trans (.lower sh.pos.1)) sh.pos.2 _ (show 1 ≤ x+2 by omega)⟩
      | openHole u C =>
        rw [vb, wrapView] at v
        split at v
        · rename_i le
          cases v
          exact holes sh arg vb le _ x hx
        · contradiction

end Church.Stairs
