import Bridge.Base
import Church.Buchholz

/-! Interpretation of the finite-index notation in the ordinal operations of
a Buchholz system. The order proof descends on the left syntax alone.
The hypotheses on a system only concern ordinals and hulls. -/
namespace Bridge.System

open Church.Buchholz Church.Buchholz.Term

variable (S : System) {a b d t e : Term} {i j : Nat}

noncomputable def value : Term → O
  | nil => 0
  | cons i b t => S.ψ i (value b) + value t

@[simp] theorem value_nil : S.value nil = 0 := rfl

@[simp] theorem value_D (i : Nat) (a : Term) :
    S.value (D i a) = S.ψ i (S.value a) := by
  rw [D, value, value_nil, add_zero]

theorem value_diagonal (n : Nat) :
    S.value (diagonal n) = S.ψ 0 (S.ψ (n+1) 0) := by
  rw [diagonal, cap, value_D, value_D, value_nil]

theorem seen_OT (oa : OT a) (h : Seen i a e) : OT e := by
  induction h with
  | top => cases oa with | cons p => exact p
  | body _ _ ih => cases oa with | cons p => exact ih p
  | tail _ ih => cases oa with | cons _ _ p => exact ih p

theorem separate (h : i < j) (x : O) : S.ψ i x < Ω j :=
  (S.hi i x).trans_le (Ω_mono.monotone h)

/-- Every ordinal expression built from exposed arguments below the
cutoff belongs to the hull. A hidden principal is already a seed. -/
theorem generated {z : O} (h : ∀ e, Seen i a e → S.value e < z) :
    S.C i z (S.value a) := by
  induction a with
  | nil => exact S.seed (Ω_pos i)
  | cons k b t ih it =>
    rw [value]
    refine S.add ?_ (it (fun e he => h e (.tail he)))
    rcases Nat.lt_or_ge k i with lt | le
    · exact S.seed (S.separate lt _)
    · exact S.close (h b (.top le)) (ih (fun e he => h e (.body le he)))

theorem pos (i : Nat) (x : O) : 0 < S.ψ i x := (Ω_pos i).trans_le (S.lo i x)

/-- A sorted tail cannot reach a larger principal. -/
theorem tail_lt (order : front i a t) (h : D i a < D j b) : t < D j b := by
  cases t with
  | nil => exact Less.nil
  | cons k d t =>
    have p : D k d < D j b := Church.Buchholz.le_lt order h
    cases p with
    | index hi => exact Less.index hi
    | arg ha => exact Less.arg ha
    | rest ht => cases ht

theorem value_lt (oa : OT a) (ob : OT b) (h : a < b) : S.value a < S.value b := by
  generalize he : sizeOf a = m
  induction m using Nat.strongRecOn generalizing a b with
  | ind m strong =>
    have ih : ∀ t, sizeOf t < sizeOf a → ∀ {u}, OT t → OT u → t < u → S.value t < S.value u :=
      fun t ht _ ot ou tl => strong _ (he ▸ ht) ot ou tl rfl
    cases h with
    | @nil j b t =>
      rw [value_nil, value]
      exact (S.pos _ _).trans_le le_self_add
    | @rest i a t u ht =>
      cases oa with
      | cons _ _ ot =>
        cases ob with
        | cons _ _ ou =>
          rw [value, value, add_lt_add_iff_left]
          exact ih t (by simp only [Term.cons.sizeOf_spec]; omega) ot ou ht
    | @index i j a b t u hi =>
      cases oa with
      | cons _ _ ot order =>
        cases ob with
        | cons pb ok =>
          have tl := ih t (by simp only [Term.cons.sizeOf_spec]; omega)
            ot (.single pb ok) (tail_lt order (.index hi))
          rw [value_D] at tl
          rw [value, value]
          exact (S.principal j _ ((S.separate hi _).trans_le (S.lo _ _)) tl).trans_le le_self_add
    | @arg i a b t u hab =>
      cases oa with
      | cons pa ok ot order =>
        cases ob with
        | cons pb vb =>
          have tl := ih t (by simp only [Term.cons.sizeOf_spec]; omega)
            ot (.single pb vb) (tail_lt order (.arg hab))
          rw [value_D] at tl
          have ha := ih a (by simp only [Term.cons.sizeOf_spec]; omega) pa pb hab
          have gen : S.C i (S.value b) (S.value a) := by
            refine S.generated ?_
            intro e he
            have := he.smaller
            exact ih e (by simp only [Term.cons.sizeOf_spec]; omega)
              (seen_OT pa he) pb (Church.Buchholz.trans (ok e he) hab)
          rw [value, value]
          exact (S.principal i _ (S.strict ha gen) tl).trans_le le_self_add

theorem value_lt_iff (oa : OT a) (ob : OT b) : S.value a < S.value b ↔ a < b := by
  refine ⟨?_, S.value_lt oa ob⟩
  intro lt
  by_contra neg
  rcases Church.Buchholz.flip neg with h | rfl
  · exact lt.asymm (S.value_lt ob oa h)
  · exact lt.false

theorem value_injective (oa : OT a) (ob : OT b) (h : S.value a = S.value b) : a = b := by
  rcases Church.Buchholz.flip (mt (S.value_lt oa ob) (fun lt => lt.ne h)) with l | e
  · exact absurd h (S.value_lt ob oa l).ne'
  · exact e.symm

/-- Concatenation after discarding all final summands absorbed by the new
leading principal. Exposed arguments can only come from the inputs. -/
theorem value_add_support (oa : OT a) (ob : OT b) :
    ∃ t, OT t ∧ S.value t = S.value a + S.value b ∧
      (∀ i c, front i c a → front i c b → front i c t) ∧
      (∀ i e, Seen i t e → Seen i a e ∨ Seen i b e) := by
  induction oa with
  | nil => exact ⟨b, ob, by rw [value_nil, zero_add], fun _ _ _ p => p, fun _ _ p => .inr p⟩
  | @cons i a t p ok ot order _ ih =>
    by_cases keep : front i a b
    · obtain ⟨s,os,eq,fr,supp⟩ := ih
      refine ⟨_, .cons p ok os (fr _ _ order keep), ?_, fun _ _ h _ => h, ?_⟩
      · rw [value, value, eq, add_assoc]
      · intro r e h
        cases h with
        | top le => exact .inl (.top le)
        | body le h => exact .inl (.body le h)
        | tail h =>
          rcases supp _ _ h with hs|hs
          · exact .inl (.tail hs)
          · exact .inr hs
    · refine ⟨b, ob, ?_, fun _ _ _ p => p, fun _ _ p => .inr p⟩
      cases b with
      | nil => exact False.elim (keep trivial)
      | cons j d u =>
        cases ob with
        | cons pd vd ou f =>
          have lt : D i a < D j d := by
            by_contra neg
            exact keep (Church.Buchholz.flip neg)
          have head : cons i a t < D j d := by
            cases lt with
            | index h => exact Less.index h
            | arg h => exact Less.arg h
            | rest h => cases h
          have low := S.value_lt (.cons p ok ot order) (.single pd vd) head
          rw [value_D] at low
          rw [value, ← add_assoc, (S.principal j _).add_eq_right low]

theorem value_add (oa : OT a) (ob : OT b) :
    ∃ t, OT t ∧ S.value t = S.value a + S.value b := by
  obtain ⟨t,ot,h,_⟩ := S.value_add_support oa ob
  exact ⟨t,ot,h⟩

end Bridge.System
