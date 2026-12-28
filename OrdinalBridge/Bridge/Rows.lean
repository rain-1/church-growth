import Bridge.Exact
import Bridge.Benchmarks

/-! Transport the actual numerical hierarchy along the proved isomorphism.
At every limit the witness sequence is the one computed by Church.Buchholz.step. -/
noncomputable section
namespace Bridge
open Church Church.Buchholz Ordinal Order

def topCollapse : O := ψ (some 0) (base none)
abbrev Index := Set.Iio topCollapse

def row (x : Index) : ℕ → ℕ := (notationIso.symm x).F

theorem row_eval (a : CountableOT) : row (notationIso a) = a.F := by
  unfold row
  rw [RelIso.symm_apply_apply]

theorem plus_value (t : Term) :
    concrete.value (plusOne t) = concrete.value t + 1 := by
  induction t with
  | nil =>
    rw [plusOne, Church.Buchholz.one, System.value_D, System.value_nil, zero_add]
    exact ψ_zero (some 0)
  | cons i b t _ ih => rw [plusOne, System.value, System.value, ih, add_assoc]

def LimitRule (x : Index) : Prop :=
  ∃ f : ℕ → Index, StrictMono f ∧ (∀ n, (f n).val < x.val) ∧
    (⨆ n, (f n).val) = x.val ∧ ∀ n, row x n = row (f n) n

theorem steps (a : CountableOT) (nz : a.val ≠ .nil) (lim : ∀ s, a.val ≠ plusOne s) :
    LimitRule (notationIso a) := by
  let f := fun n => notationIso (a.next n nz)
  have br := step_limit a.property.1 a.property.2 nz lim
  have sm (n : ℕ) : (f n).val < (notationIso a).val :=
    concrete.value_lt (a.next n nz).property.1 a.property.1 (a.next_lt n nz)
  refine ⟨f, strictMono_nat_of_lt_succ (fun n =>
    concrete.value_lt (a.next n nz).property.1 (a.next (n+1) nz).property.1 (br.strict n)),sm,?_,?_⟩
  · apply le_antisymm (Ordinal.iSup_le (fun n => (sm n).le))
    apply le_of_forall_lt
    intro x h
    let d := notationIso.symm ⟨x, h.trans (notationIso a).property⟩
    have e : concrete.value d.val = x := congrArg Subtype.val (notationIso.apply_symm_apply _)
    have l := (concrete.value_lt_iff d.property.1 a.property.1).mp (e.trans_lt h)
    obtain ⟨n,_,hn⟩ := br.cofinal _ d.property.1 l 0
    exact Ordinal.lt_iSup_iff.mpr ⟨n,e.symm.trans_lt
      (concrete.value_lt d.property.1 (a.next n nz).property.1 hn)⟩
  · intro n
    unfold f
    rw [row_eval, row_eval, a.F_limit nz lim]

theorem row_cases (x : Index) :
    (x.val = 0 ∧ ∀ n, row x n = n+1) ∨
    (∃ y : Index, x.val = y.val + 1 ∧ ∀ n, row x n = CountableOT.iter (row y) n n) ∨
    LimitRule x := by
  obtain ⟨a,rfl⟩ := notationIso.surjective x
  by_cases z : a.val = .nil
  · have eq : a = CountableOT.zero := Subtype.ext z
    subst a
    exact .inl ⟨rfl,by rw [row_eval]; exact CountableOT.F_zero⟩
  right
  by_cases h : ∃ t, a.val = plusOne t
  · obtain ⟨t,eq⟩ := h
    have lt : t < a.val := eq.symm ▸ plusOne_lt t
    let b : CountableOT := ⟨t,plusOne_ot (eq ▸ a.property.1),Church.Buchholz.trans lt a.property.2⟩
    refine .inl ⟨notationIso b,?_,?_⟩
    · rw [notationIso_value,eq,plus_value]
      rfl
    · rw [row_eval, row_eval]
      exact a.F_successor b eq
  · exact .inr (steps a z (not_exists.mp h))

theorem row_limit (x : Index) (h : IsSuccLimit x.val) : LimitRule x := by
  rcases row_cases x with ⟨z,_⟩|⟨y,e,_⟩|l
  · exact (h.bot_lt.ne' z).elim
  · have lt := h.add_one_lt ((lt_add_one _).trans_eq e.symm)
    exact (lt.ne e.symm).elim
  · exact l

theorem row_successor (x y : Index) (h : y.val = x.val + 1) (n : ℕ) :
    row y n = CountableOT.iter (row x) n n := by
  rcases row_cases y with ⟨z,_⟩|⟨b,e,g⟩|⟨f,_,lt,sup,_⟩
  · exact ((lt_add_one x.val).not_ge (h.symm.trans_le (z.trans_le zero_le))).elim
  · have eq : b = x := Subtype.ext (Order.succ_injective (by simpa using e.symm.trans h))
    exact eq ▸ g n
  · have le : y.val ≤ x.val := sup.symm.trans_le
      (Ordinal.iSup_le (fun i => lt_add_one_iff.mp ((lt i).trans_eq h)))
    exact (le.not_gt ((lt_add_one _).trans_eq h.symm)).elim

theorem row_zero (x : Index) (h : x.val = 0) (n : ℕ) : row x n = n + 1 := by
  have eq : x = notationIso CountableOT.zero := Subtype.ext h
  rw [eq, row_eval, CountableOT.F_zero]

end Bridge
