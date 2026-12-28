import Church.GameWF
import Church.PaintSpine
import Church.Positive
import Church.Bounds

/-! No run or totality assumptions for the three-copy programs. -/
namespace Church.Three
open T Paint Buchholz

variable {n : Nat}

theorem trans_wf : WellFounded (Relation.TransGen Ordinary) := by
  apply WellFounded.intro
  intro t
  induction t using ordinary_wf.induction with
  | h t ih =>
    apply Acc.intro
    intro v hv
    cases hv with
    | single e => exact ih _ e
    | tail path e => exact (ih _ e).inv path

theorem total (hn : 0 < n) {t : T} (h : Sat 0 t) : ∃ k, Run n 3 t k :=
  run_of_simulation trans_wf paint (fun sat step => simulate hn simulate_pos sat step) h

theorem observed (hn : 0 < n) (t : T) : ∃ k, Run n 3 (observe t) k :=
  total hn (sat_observe t)

theorem bound94 : ∃ p, Results.ClosedBound (Beta.candidate 3) 94 p 12 := by
  obtain ⟨_,r⟩ := observed (n:=2) (by decide) (atom 16)
  exact ⟨_,Finite.bound94 r⟩

theorem bound68 (hn : 6 ≤ n) : ∃ p, Results.FunctionBound (Beta.linear 3) 68 n p (n-4) := by
  obtain ⟨_,r⟩ := observed (n:=n) (by omega) (atom n)
  exact ⟨_,Finite.bound68 hn r⟩

theorem linear (hn : 0 < n) :
    ∃ p, 0 < p ∧ Beta.HasAnswer (Beta.T.app (Beta.linear 3) (Beta.C n)) p := by
  obtain ⟨_,r⟩ := observed hn (atom n)
  exact ⟨_,Nat.pow_pos hn,r.linear_answer hn⟩

theorem direct (a : CountableOT) :
    Beta.Closed (emit 3 (Stairs.program a)) ∧ ∀ n, ∃ p,
      Beta.HasAnswer (Beta.T.app (emit 3 (Stairs.program a)) (Beta.C n)) p ∧ (n+2) ^ a.F (n+2) ≤ p :=
  Stairs.direct (.inr rfl) (fun _ => observed (by omega)) a

end Church.Three
