import Bridge.Logical
import Bridge.Spacer
import Bridge.Keeps
import Bridge.Legal
import Bridge.Descent
import Bridge.Review

/-!
Reports 373 and 374. Extract one controlled rank decrease per raw move, including
the saved outer applications. Apply the result to Patcail's height-four
three-copy program to bound its actual normal form.
-/

namespace Bridge.TreeRank
-- These instances carry parameters fixed throughout each simulation.
-- Both appear in rank_general. There are no global defaults.
set_option linter.concreteInstances false
variable [seed : Seed] [cut : Ceiling]
open Church Church.Paint Church.Buchholz Church.Buchholz.Term

private noncomputable def rooted (p : T) (s : Safe p) (z : root p = 0) : CountableOT :=
  ⟨V p, legal s, by rw [V, z]; exact Less.index (by decide)⟩

/-- Strengthen induction to every representation of the current logical
state. The physical spacers left by a step belong to the next state. -/
private def Ranked (t : T) (m : Nat) : Prop :=
  ∀ p, Rep t p → ∀ (s : Safe p) (z : root p = 0),
    ∃ k, Control.Chain (seed.pred+1) (rooted p s z) (mass p) k ∧ m ≤ k

private theorem terminal : Ranked (T.atom 0) 0 := by
  intro p _ s z
  exact ⟨0, .stop (rank_bounds s z).1 (cost_ok s), Nat.le_refl _⟩

private theorem backwards {u v : T} {i j : Nat}
    (l : Logical u v) (ij : i ≤ j + 1) (g : Ranked v j) : Ranked u i := by
  intro p r s z
  obtain ⟨q,rq,path,budget⟩ := simulate_scaled r l z
  obtain ⟨sq,zq⟩ := keeps path s z
  obtain ⟨k,tail,jk⟩ := g q rq sq zq
  have grow : mass q ≤ max (2*(seed.pred+1)) 21 * mass p :=
    Nat.le_trans budget (Nat.mul_le_mul_right _ (by unfold Spacer.factor; omega))
  exact ⟨k+1, .more (rank_bounds s z).1 (cost_ok s) (descent path) grow tail,
    Nat.le_trans ij (Nat.succ_le_succ jk)⟩

/-- Uniform in the initial tree. The rank starts below the row just above the ceiling, and the number
of links dominates the number of saved applications. -/
theorem rank_general {t : T} {m : Nat} (sat : Sat 0 t) (s : Safe (paint t))
    (run : Run (seed.pred+1) 3 t m) :
    ∃ (a : CountableOT) (k : Nat), Control.Chain (seed.pred+1) a (mass (paint t)) k ∧
      a.val < (Readout.tower (cut.offset+3)).val ∧ m ≤ k := by
  have z : root (paint t) = 0 := (root_paint _).trans (win_sat sat)
  have inductionResult : Ranked (paint t) m :=
    of_run (P:=Ranked) terminal backwards sat run
  obtain ⟨k,chain,mk⟩ := inductionResult _ (Rep.same _) s z
  exact ⟨rooted _ s z,k,chain,(rank_bounds s z).2,mk⟩

omit seed cut in
/-- The original comparison at base two and paint ceiling ten. -/
theorem rank_run {t : T} {m : Nat} (sat : Sat 0 t) (s : @Safe ⟨8⟩ (paint t))
    (run : Run 2 3 t m) :
    ∃ (a : CountableOT) (k : Nat), Control.Chain 2 a (mass (paint t)) k ∧
      a.val < (Readout.tower 11).val ∧ m ≤ k :=
  @rank_general ⟨1⟩ ⟨8⟩ _ _ sat s run

end Bridge.TreeRank

namespace Bridge.Review
local instance legacyPaint : TreeRank.Ceiling := ⟨8⟩
open Church Church.Beta

theorem rank90 : Rank90 := by
  intro m run
  have sat : Sat 0 (start 4) := sat_observe (Church.T.atom 4)
  have safe : TreeRank.Safe (Paint.paint (start 4)) := by
    simp [start, triple, Paint.paint, Paint.changeRoot, Paint.window, TreeRank.Safe]
    decide
  exact TreeRank.rank_run sat safe run

/-- The actual closed 87-bit term beats the actual closed 90-bit term. -/
theorem beats90 :
    ∃ p q, HasAnswer (candidate 2) p ∧ HasAnswer pat90 q ∧ bits (C q) < bits (C p) :=
  compare90 rank90

/-- This comparison holds for every choice of complete β-reductions. -/
theorem all_answers90 {u v : Beta.T} (r : Red (candidate 2) u) (s : Red pat90 v)
    (hu : Normal u) (hv : Normal v) : bits v < bits u := by
  obtain ⟨p,q,hp,hq,lt⟩ := beats90
  rwa [r.normal_unique hp.1 hu hp.2.2.1, s.normal_unique hq.1 hv hq.2.2.1]

/-- End-to-end statement for independent review. Both literals, both
budgets and both normal forms occur in the same proposition. -/
theorem review87vs90 :
    encode (candidate 2) =
      ("010001010101010101101010000000000101010101101111011110111011010101010100000011100111010".toList.map
        (fun ch => ch == '1')) ∧
    encode pat90 =
      ("010001010101010110100000000001010101010110111101111011110111011010101010100000011100111010".toList.map
        (fun ch => ch == '1')) ∧
    Closed (candidate 2) ∧ bits (candidate 2) = 87 ∧ Closed pat90 ∧ bits pat90 = 90 ∧
      ∃ p q, HasAnswer (candidate 2) p ∧ HasAnswer pat90 q ∧ bits (C q) < bits (C p) :=
  ⟨Records.review87.1, literal90, Records.review87.2.1, Records.review87.2.2.1,
    source90.1, source90.2, beats90⟩

end Bridge.Review
