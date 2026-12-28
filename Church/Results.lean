import Church.OrdRead
import Church.Transport

/-!
Report 354. Conditional statements directly about the encoded λ-terms.

The hypotheses are finite runs of observed raw trees at the specified base,
one-step compiler edits, and membership of the chosen row in the code relation.
No readout inequality, soundness theorem, ordinal induction principle or
bound on the number of β contractions is assumed.
-/
namespace Church.Results

open T Buchholz
open Readout (LocalEdits tower realizes_ordinal)
open Transport (score semantics localLaws)

variable {ν : T → Nat} {n c : Nat} {code : CountableOT → T → Prop}

/-- The size is measured before applying the function to its argument.
The comparison is on the index of the resulting numeral. -/
structure FunctionBound (f : Beta.T) (size n p i : Nat) : Prop where
  closed : Beta.Closed f
  length : Beta.bits f = size
  answer : Beta.HasAnswer (Beta.T.app f (Beta.C n)) p
  beats : CountableOT.endpoint i < p

/-- At a closed candidate we certify both a bit-length lower bound on
the actual reduct and a separate comparison on its index. -/
structure ClosedBound (f : Beta.T) (size p i : Nat) : Prop where
  closed : Beta.Closed f
  length : Beta.bits f = size
  answer : Beta.HasAnswer f p
  beats : CountableOT.endpoint i < p
  lower : 5 * 2 ^ Readout.iter (tower i).F 4 4 + 6 ≤ Beta.bits (Beta.C p)

private theorem power (hn : 2 ≤ n) (p : Nat) : p < n^p :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hn p)

theorem bound61 (hn : 7 ≤ n) (runs : ∀ a, Run n 2 (observe a) (ν a))
    (ed : LocalEdits n 2 ν code) (hp : code (tower (n-5)) (row (n-5))) :
    FunctionBound (Beta.linear 2) 61 n (score n ν (atom n)) (n-5) :=
  ⟨Beta.linear_closed _, Beta.source_sizes.1,
    (runs (atom n)).linear_answer (by omega),
    Readout.ordinal61 hn (semantics (by omega) (.inl rfl) runs)
      (localLaws (by omega) runs) ed hp⟩

theorem bound65 (hn : 7 ≤ n) (runs : ∀ a, Run n 2 (observe a) (ν a))
    (ed : LocalEdits n 2 ν code) (hp : code (tower (n-5)) (row (n-5))) :
    FunctionBound (Beta.extra (Beta.linear 2)) 65 n (n ^ score n ν (atom n)) (n-5) :=
  ⟨Beta.extra_linear_closed _, Beta.source_sizes.2.1,
    (runs (atom n)).extra_answer (by omega),
    Nat.lt_trans (bound61 hn runs ed hp).beats (power (by omega) _)⟩

theorem bound68 (hn : 6 ≤ n) (runs : ∀ a, Run n 3 (observe a) (ν a))
    (ed : LocalEdits n 3 ν code) (hp : code (tower (n-4)) (row (n-4))) :
    FunctionBound (Beta.linear 3) 68 n (score n ν (atom n)) (n-4) :=
  ⟨Beta.linear_closed _, Beta.source_sizes.2.2.1,
    (runs (atom n)).linear_answer (by omega),
    Readout.ordinal68 hn (semantics (by omega) (.inr rfl) runs)
      (localLaws (by omega) runs) ed hp⟩

theorem bound69 (hn : 3 ≤ n) (runs : ∀ a, Run n 2 (observe a) (ν a))
    (ed : LocalEdits n 2 ν code) (hp : code (tower n) (row n)) :
    FunctionBound (Beta.square 2) 69 n (n ^ score n ν (atom (n*n))) n := by
  have sq := (runs (atom (n^2))).square_answer (by omega)
  rw [Nat.pow_two] at sq
  exact ⟨Beta.square_closed _, Beta.source_sizes.2.2.2.1, sq,
    Nat.lt_trans (Readout.ordinal69 hn (semantics (by omega) (.inl rfl) runs)
      (localLaws (by omega) runs) ed hp) (power (by omega) _)⟩

theorem bound87 (runs : ∀ a, Run 2 2 (observe a) (ν a))
    (ed : LocalEdits 2 2 ν code) (hp : code (tower 11) (row 11)) :
    ClosedBound (Beta.candidate 2) 87 (score 2 ν (atom 16)) 11 := by
  have h := Readout.ordinal_closed87 (semantics (by decide) (.inl rfl) runs)
    (localLaws (by decide) runs) ed hp
  refine ⟨Beta.candidate_closed _, Beta.source_sizes.2.2.2.2.1,
    (runs (atom 16)).candidate_answer, h.2, ?_⟩
  rw [Beta.numeral_bits]
  exact h.1

theorem bound94 (runs : ∀ a, Run 2 3 (observe a) (ν a))
    (ed : LocalEdits 2 3 ν code) (hp : code (tower 12) (row 12)) :
    ClosedBound (Beta.candidate 3) 94 (score 2 ν (atom 16)) 12 := by
  have h := Readout.ordinal_closed94 (semantics (by decide) (.inr rfl) runs)
    (localLaws (by decide) runs) ed hp
  refine ⟨Beta.candidate_closed _, Beta.source_sizes.2.2.2.2.2,
    (runs (atom 16)).candidate_answer, h.2, ?_⟩
  rw [Beta.numeral_bits]
  exact h.1

/-- Direct compilation does not need the path launch, a bound on the height
of a staircase, or even a restriction to two or three links. The edited
tree is assumed to represent the requested ordinal. -/
theorem emitter {a : CountableOT} {P : T}
    (runs : ∀ t, Run (n+2) c (observe t) (ν t))
    (ed : LocalEdits (n+2) c ν code) (hp : code a P) :
    Beta.Closed (emit c P) ∧
    Beta.HasAnswer (Beta.T.app (emit c P) (Beta.C n)) (score (n+2) ν P) ∧
    (n+2) ^ a.F (n+2) ≤ score (n+2) ν P := by
  have hn : 2 ≤ n+2 := by omega
  have seed : ν (atom 0) = (n+2)^(n+2) := (runs _).unique (observe_seed _ _)
  have pay : n+2 ≤ ν (atom 0) := by
    rw [seed]
    exact Nat.le_of_lt (power hn _)
  have h := realizes_ordinal hn (localLaws hn runs) ed hp _ _ hn pay
  have eq := (runs _).unique (observe_append (runs P))
  rw [eq] at h
  exact ⟨emit_closed _ _, (runs P).emit_answer, Nat.pow_le_pow_right (by omega) h⟩

/-- Any upper bound for normal-form sizes of all closed sources of at most
`size` bits must meet this bound. This formulation does not require the
existence of a maximum or a claim that the candidate is optimal. -/
theorem ClosedBound.lower_of_upper {f : Beta.T} {size p i U : Nat}
    (b : ClosedBound f size p i)
    (upper : ∀ t u, Beta.Closed t → Beta.bits t ≤ size →
      Beta.Red t u → Beta.Normal u → Beta.bits u ≤ U) :
    5 * 2 ^ Readout.iter (tower i).F 4 4 + 6 ≤ U :=
  Nat.le_trans b.lower (upper f (Beta.C p) b.closed (Nat.le_of_eq b.length)
    b.answer.1 b.answer.2.2.1)

/-- The direct compiler is strictly numerical even at zero. -/
theorem emit_all {a : CountableOT} {P : T}
    (runsAndEdits : ∀ n, ∃ ν : T → Nat, (∀ t, Run (n+2) c (observe t) (ν t)) ∧
      LocalEdits (n+2) c ν code)
    (hp : code a P) :
    Beta.Closed (emit c P) ∧ ∀ n, ∃ p,
      Beta.HasAnswer (Beta.T.app (emit c P) (Beta.C n)) p ∧ (n+2) ^ a.F (n+2) ≤ p := by
  refine ⟨emit_closed _ _, ?_⟩
  intro n
  obtain ⟨ν,runs,ed⟩ := runsAndEdits n
  exact ⟨_, (emitter runs ed hp).2⟩

/-- At every positive input finite runs suffice for strict numericality.
The ordinal simulation is required only in the tail where it is used. -/
theorem strict69
    (runsAndEdits : ∀ n, 0 < n → ∃ ν : T → Nat, (∀ t, Run n 2 (observe t) (ν t)) ∧
      (3 ≤ n → LocalEdits n 2 ν code ∧ code (tower n) (row n))) :
    ∀ n, ∃ p, Beta.HasAnswer (Beta.T.app (Beta.square 2) (Beta.C n)) p ∧
      (3 ≤ n → CountableOT.endpoint n < p) := by
  intro n
  cases n with
  | zero => exact ⟨0, Beta.readout (Beta.square_zero _), by omega⟩
  | succ k =>
    obtain ⟨ν,runs,ed⟩ := runsAndEdits (k+1) (by omega)
    have ans := (runs (atom ((k+1)^2))).square_answer (by omega)
    rw [Nat.pow_two] at ans
    refine ⟨_, ans, fun hn => ?_⟩
    exact (bound69 hn runs (ed hn).1 (ed hn).2).beats

theorem strict65
    (runsAndEdits : ∀ n, 0 < n → ∃ ν : T → Nat, (∀ t, Run n 2 (observe t) (ν t)) ∧
      (7 ≤ n → LocalEdits n 2 ν code ∧ code (tower (n-5)) (row (n-5)))) :
    ∀ n, ∃ p, Beta.HasAnswer (Beta.T.app (Beta.extra (Beta.linear 2)) (Beta.C n)) p ∧
      (7 ≤ n → CountableOT.endpoint (n-5) < p) := by
  intro n
  cases n with
  | zero => exact ⟨0, Beta.readout (Beta.extra_linear_zero _), by omega⟩
  | succ k =>
    obtain ⟨ν,runs,ed⟩ := runsAndEdits (k+1) (by omega)
    refine ⟨_, (runs (atom (k+1))).extra_answer (by omega), fun hn => ?_⟩
    exact (bound65 hn runs (ed hn).1 (ed hn).2).beats

/-- The selected tower and the numeric request can vary independently.
In particular, for any fixed i and all n ≥ max 7 (i+5), one may request
x = n^n on the 61-bit program. -/
theorem fixed61 {i x : Nat} (hn : 7 ≤ n) (hi : i+5 ≤ n) (hx : 2 ≤ x) (pay : x ≤ n^n)
    (runs : ∀ a, Run n 2 (observe a) (ν a))
    (ed : LocalEdits n 2 ν code) (hp : code (tower i) (row i)) :
    Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) (score n ν (atom n)) ∧
    n ^ Readout.iter (tower i).F (n^n) x ≤ score n ν (atom n) ∧
    (tower i).F x < score n ν (atom n) := by
  have hn' : 2 ≤ n := by omega
  have st : Steps n 2 (start n) (observed n i) := by
    have h := launch_two (l:=n-4) (i:=i) (k:=n) (n:=n) hn'
      (by omega) (by have := nPlus hn'; omega) (by omega)
    rwa [show n-4+4 = n by omega] at h
  have s := semantics hn' (.inl rfl) runs
  have p := realizes_ordinal hn' (localLaws hn' runs) ed hp
  have f := (Readout.tower_doubles i).advances
  exact ⟨(runs (atom n)).linear_answer (by omega),
    Readout.readout (t := atom n) hn' s st p f hx pay,
    Readout.beats_row (t := atom n) hn' s st p f hx pay⟩

end Church.Results
