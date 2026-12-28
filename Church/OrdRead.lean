import Church.Readout
import Church.Launch
import Church.WellFounded

/-!
Report 353–354. Instantiate the readout induction with the actual term order,
branch selection and terminating hierarchy from Church.Buchholz. This isolates
the remaining edits on application trees. There is no assumed lower bound or
well-foundedness premise in LocalEdits.
-/
namespace Church.Readout

open T Buchholz
open Buchholz.Term

/-- A representation may have several staircase widths. An edit need only
produce one valid representation of the selected term. -/
structure LocalEdits (n c : Nat) (ν : T → Nat)
    (code : CountableOT → T → Prop) : Prop where
  succ : ∀ (a s : CountableOT), a.val = plusOne s.val →
    ∀ P, code a P → ∀ V x, 2 ≤ x → x ≤ ν V →
      ∃ Q, code s Q ∧ Basic n c (app P V) (app (rep M x Q) V)
  limit : ∀ (a : CountableOT) (nz : a.val ≠ nil), (∀ s, a.val ≠ plusOne s) →
    ∀ P, code a P → ∀ V x, 2 ≤ x → x ≤ ν V →
      ∃ Q, code (a.next x nz) Q ∧ Basic n c (app P V) (app Q V)

variable {n c : Nat} {ν score : T → Nat} {code : CountableOT → T → Prop}
    {a : CountableOT} {P : T}

theorem iter_same (f : Nat → Nat) (k x : Nat) : CountableOT.iter f k x = iter f k x := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg f ih

theorem row_doubles (nz : a.val ≠ nil) : Doubles a.F := by
  intro x hx
  rw [Nat.two_mul]
  exact (a.F_bounds x hx).2 nz

theorem next_nonzero (nz : a.val ≠ nil) (lim : ∀ s, a.val ≠ plusOne s)
    (x : Nat) (hx : 2 ≤ x) : (a.next x nz).val ≠ nil := by
  have branch := step_limit a.property.1 a.property.2 nz lim
  change step a.val x ≠ nil
  cases x with
  | zero => omega
  | succ k =>
    intro h
    have lt := branch.strict k
    rw [h] at lt
    exact contra lt (min_le _)

theorem LocalEdits.branch (ed : LocalEdits n c ν code) (a : CountableOT) :
    Readout.Branch n c ν (fun s t : CountableOT => s.val < t.val) CountableOT.F
      code (fun s => s.val ≠ nil) a := by
  by_cases nz : a.val = nil
  · have eq : a = CountableOT.zero := Subtype.ext nz
    exact .zero (fun x _ => eq.symm ▸ CountableOT.F_zero x) (fun h => h nz)
  by_cases lim : ∀ s, a.val ≠ plusOne s
  · exact .limit (fun x => a.next x nz)
      (fun x _ => a.next_lt x nz) (next_nonzero nz lim)
      (fun x _ => a.F_limit nz lim x) (ed.limit a nz lim)
  · obtain ⟨s, eq⟩ := Classical.not_forall.mp lim
    have h : a.val = plusOne s := Classical.byContradiction eq
    have lt : s < a.val := h.symm ▸ plusOne_lt s
    let pred : CountableOT :=
      ⟨s, plusOne_ot (h ▸ a.property.1), trans lt a.property.2⟩
    exact .succ pred lt
      (fun x _ => (a.F_successor pred h x).trans (iter_same _ _ _)) (ed.succ a pred h)

theorem realizes_ordinal (hn : 2 ≤ n) (laws : LocalLaws n c ν)
    (ed : LocalEdits n c ν code) (hp : code a P) : Realizes ν P a.F :=
  (branches hn laws countable_wf ed.branch a).realizes P hp

/-- For i ≥ 1 this is B_i of report 352. -/
def tower (i : Nat) : CountableOT :=
  ⟨diagonal (i-1), diagonal_ot _, Less.index (Nat.zero_lt_succ 0)⟩

theorem tower_doubles (i : Nat) : Doubles (tower i).F :=
  row_doubles (by intro h; cases h)


/-- Nothing about the growth of a code is a premise. It follows by ordinal
induction. The concrete hypotheses are the edit and semantic obligations. -/
theorem ordinal_launch {h i : Nat} (hn : 2 ≤ n) (hi : 2 ≤ i) (pay : i ≤ n^n)
    (s : Semantics n c ν score) (laws : LocalLaws n c ν) (ed : LocalEdits n c ν code)
    (hp : code (tower i) (Church.row i))
    (launch : Steps n c (start h) (observed n i)) :
    CountableOT.endpoint i < score (atom h) :=
  beats_row (t := atom h) (F := (tower i).F) hn s launch (realizes_ordinal hn laws ed hp)
    (tower_doubles i).advances hi pay

theorem ordinal_closed87 (s : Semantics 2 2 ν score) (laws : LocalLaws 2 2 ν)
    (ed : LocalEdits 2 2 ν code) (hp : code (tower 11) (Church.row 11)) :
    5 * 2 ^ iter (tower 11).F 4 4 + 6 ≤ bits (score (atom 16)) ∧
    CountableOT.endpoint 11 < score (atom 16) :=
  closed87 (P := Church.row 11) s launch87 (realizes_ordinal (by decide) laws ed hp)
    (tower_doubles 11)

theorem ordinal_closed94 (s : Semantics 2 3 ν score) (laws : LocalLaws 2 3 ν)
    (ed : LocalEdits 2 3 ν code) (hp : code (tower 12) (Church.row 12)) :
    5 * 2 ^ iter (tower 12).F 4 4 + 6 ≤ bits (score (atom 16)) ∧
    CountableOT.endpoint 12 < score (atom 16) :=
  closed94 (P := Church.row 12) s launch94 (realizes_ordinal (by decide) laws ed hp)
    (tower_doubles 12)

private theorem enough_seed (hn : 2 ≤ n) : n ≤ n^n :=
  Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hn n)

theorem ordinal61 (hn : 7 ≤ n) (s : Semantics n 2 ν score) (laws : LocalLaws n 2 ν)
    (ed : LocalEdits n 2 ν code) (hp : code (tower (n-5)) (Church.row (n-5))) :
    CountableOT.endpoint (n-5) < score (atom n) :=
  ordinal_launch (by omega) (by omega) (Nat.le_trans (Nat.sub_le _ _) (enough_seed (by omega)))
    s laws ed hp (launch61 hn)

theorem ordinal68 (hn : 6 ≤ n) (s : Semantics n 3 ν score) (laws : LocalLaws n 3 ν)
    (ed : LocalEdits n 3 ν code) (hp : code (tower (n-4)) (Church.row (n-4))) :
    CountableOT.endpoint (n-4) < score (atom n) :=
  ordinal_launch (by omega) (by omega) (Nat.le_trans (Nat.sub_le _ _) (enough_seed (by omega)))
    s laws ed hp (launch68 hn)

theorem ordinal69 (hn : 3 ≤ n) (s : Semantics n 2 ν score) (laws : LocalLaws n 2 ν)
    (ed : LocalEdits n 2 ν code) (hp : code (tower n) (Church.row n)) :
    CountableOT.endpoint n < score (atom (n*n)) :=
  ordinal_launch (by omega) (by omega) (enough_seed (by omega)) s laws ed hp (launch69 hn)

end Church.Readout
