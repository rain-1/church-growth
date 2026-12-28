import Bridge.Cantor

/-! The Buchholz–Wainer convention for finite Cantor trees, with the
same shift extended to all the repository's countable notations. -/
namespace Bridge.Peano
open Church.Buchholz Church.Buchholz.Term

/-- An independent scan of an expanded Cantor sum. -/
inductive Case where
  | empty
  | succ (prev : Term)
  | lim (branches : Nat → Term)

/-- The last exponent decides the branch. A successor exponent produces
exactly n+1 copies and a limit exponent recurses at the same n. -/
def scan : Term → Case
  | nil => .empty
  | cons _ a t =>
    match scan t with
    | .succ p => .succ (cons 0 a p)
    | .lim f => .lim fun n => cons 0 a (f n)
    | .empty =>
      match scan a with
      | .empty => .succ nil
      | .succ b => .lim fun n => copies 0 b (n+1)
      | .lim f => .lim fun n => D 0 (f n)

def atPlus : View → Case
  | .zero => .empty
  | .succ p => .succ p
  | .lim f => .lim fun n => f (n+1)
  | .openHole .. => .empty

private theorem agrees {a : Term} (p : Plain a) :
    scan a = atPlus (view a) ∧ (∀ u C, view a ≠ .openHole u C) := by
  induction p with
  | nil => exact ⟨rfl, fun _ _ h => by cases h⟩
  | @cons a t _ _ ha ht =>
    rw [scan, view, ha.1, ht.1]
    cases ea : view a with
    | openHole u C => exact (ha.2 u C ea).elim
    | _ =>
      cases et : view t with
      | openHole u C => exact (ht.2 u C et).elim
      | _ => exact ⟨rfl,fun _ _ h => by cases h⟩

local instance : WellFoundedRelation CountableOT :=
  ⟨fun a b => a.val < b.val, countable_wf⟩

def BW (a : CountableOT) (n : Nat) : Nat :=
  if nz : a.val = nil then
    n + 1
  else if CountableOT.successor a.val then
    CountableOT.iter (BW (a.next (n+1) nz)) (n+1) n
  else
    BW (a.next (n+1) nz) n
termination_by a
decreasing_by all_goals exact a.next_lt _ nz

theorem BW_zero (n : Nat) : BW CountableOT.zero n = n+1 := by
  rw [BW]
  simp [CountableOT.zero]

theorem BW_successor (a s : CountableOT) (p : Plain a.val)
    (e : scan a.val = .succ s.val) (n : Nat) :
    BW a n = CountableOT.iter (BW s) (n+1) n := by
  rw [(agrees p).1] at e
  have v : view a.val = .succ s.val := by
    cases h : view a.val <;> rw [h] at e <;> cases e
    rfl
  have nz : a.val ≠ nil := fun z => by rw [z] at v; contradiction
  have eq : a.next (n+1) nz = s := by
    apply Subtype.ext
    change step a.val (n+1) = _
    rw [step, v]
  have yes : CountableOT.successor a.val = true := by simp [CountableOT.successor,v]
  rw [BW, dite_eq_right nz, ite_eq_left yes, eq]

theorem BW_limit (a : CountableOT) (p : Plain a.val) {f : Nat → Term}
    (e : scan a.val = .lim f) (n : Nat) :
    ∃ b : CountableOT, b.val = f n ∧ Plain b.val ∧ BW a n = BW b n := by
  rw [(agrees p).1] at e
  have nz : a.val ≠ nil := fun z => by rw [z] at e; contradiction
  let b := a.next (n+1) nz
  have bp := (plain_iff _).mpr ((concrete.value_lt b.property.1 a.property.1
    (a.next_lt _ nz)).trans ((plain_iff _).mp p))
  refine ⟨b,?_,bp,?_⟩
  · change step a.val (n+1) = _
    cases h : view a.val <;> rw [h] at e <;> cases e
    rw [step,h]
  · have no : ¬ CountableOT.successor a.val = true := by
      cases h : view a.val <;> rw [h] at e <;> cases e
      simp [CountableOT.successor,h]
    rw [BW, dite_eq_right nz, ite_eq_right no]

theorem iter_shift {f g : Nat → Nat} (h : ∀ x, f x + 1 = g (x+1)) (k x : Nat) :
    CountableOT.iter f k x + 1 = CountableOT.iter g k (x+1) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [CountableOT.iter,CountableOT.iter,h,ih]

theorem shift (a : CountableOT) (n : Nat) : BW a n + 1 = a.F (n+1) := by
  induction a using countable_wf.induction generalizing n with
  | h a ih =>
    rw [BW, CountableOT.F]
    by_cases nz : a.val = nil
    · rw [dite_eq_left nz, dite_eq_left nz]
    rw [dite_eq_right nz,dite_eq_right nz]
    have h := ih _ (a.next_lt (n+1) nz)
    split
    · exact iter_shift h _ _
    · exact h n

end Bridge.Peano
