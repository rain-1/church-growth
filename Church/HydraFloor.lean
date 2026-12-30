import Church.Two

/-!
A numerical interpretation of the raw machine retaining every label.
Unlike the label-blind estimate in Church.Weight, it assigns an atom
the least value of its expansion over all possible third operands.
The estimate applies to a completed run with *any* number of copies.
Termination for the 61-bit use below comes from Church.Two.
-/
namespace Church.HydraFloor
open T

/-- Value of y applied to c operands of value r. -/
def tower (r y : Nat) : Nat → Nat
  | 0 => y
  | c+1 => r ^ tower r y c

/-- At c = 2, the successor is r^(r^n). -/
def level (n c : Nat) : Nat → Nat
  | 0 => n
  | j+1 => tower (level n c j) n c

def value (n c : Nat) : T → Nat
  | atom j => level n c j
  | app a b => value n c b ^ value n c a

variable {n c j k x y r : Nat} {s t : T}

private theorem lower_pow (hn : 2 ≤ n) (hr : n ≤ r) (hx : n ≤ x) : n ≤ r^x := by
  calc
    n ≤ r := hr
    _ = r^1 := (Nat.pow_one r).symm
    _ ≤ r^x := Nat.pow_le_pow_right (by omega) (by omega)

theorem tower_ge (hn : 2 ≤ n) (hr : n ≤ r) (c : Nat) : n ≤ tower r n c := by
  induction c with
  | zero => exact Nat.le_refl _
  | succ c ih => exact lower_pow hn hr ih

theorem level_ge (hn : 2 ≤ n) (c j : Nat) : n ≤ level n c j := by
  induction j with
  | zero => exact Nat.le_refl _
  | succ j ih => exact tower_ge hn ih c

theorem value_ge (hn : 2 ≤ n) (c : Nat) (a : T) : n ≤ value n c a := by
  induction a with
  | atom j => exact level_ge hn c j
  | app a b ha hb => exact lower_pow hn hb ha

theorem tower_lt (hr : 2 ≤ r) (h : x < y) (c : Nat) : tower r x c < tower r y c := by
  induction c with
  | zero => exact h
  | succ c ih => exact Nat.pow_lt_pow_right hr ih

theorem plug_lt (hn : 2 ≤ n) (h : value n c s < value n c t) (xs : List T) :
    value n c (plug s xs) < value n c (plug t xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons a xs ih =>
    exact ih (s := app s a) (t := app t a)
      (Nat.pow_lt_pow_right (Nat.le_trans hn (value_ge hn c a)) h)

theorem plug_eq (h : value n c s = value n c t) (xs : List T) :
    value n c (plug s xs) = value n c (plug t xs) := by
  induction xs generalizing s t with
  | nil => exact h
  | cons a xs ih =>
    exact ih (s := app s a) (t := app t a) (by rw [value, value, h])

theorem rep_value (n c : Nat) (a b : T) (m : Nat) :
    value n c (rep a m b) = value n c b ^ (value n c a ^ m) := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep, value, ih, Nat.pow_succ (value n c a), Nat.pow_mul]

theorem grow_value (n c j d : Nat) (a : T) :
    value n c (grow a j d) = tower (level n c j) (value n c a) d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [grow, value, value, ih, tower]

/-- Every waiting operand preserves a strict gain at a positive head. -/
theorem strict_step (hn : 2 ≤ n) {w : T} (hw : n < value n c w)
    (j : Nat) (a b : T) (xs : List T) :
    value n c (plug (triple (atom (j+1)) a b w) xs) <
      value n c (plug (triple (grow w j c) a b w) xs) := by
  change value n c (plug (atom (j+1)) (a :: b :: w :: xs)) <
    value n c (plug (grow w j c) (a :: b :: w :: xs))
  apply plug_lt hn
  rw [value, level, grow_value]
  exact tower_lt (Nat.le_trans hn (level_ge hn c j)) hw c

/-- Lower bound using the actual save count. No saturation or termination
hypothesis beyond the supplied run is needed. -/
theorem run_bound (hn : 2 ≤ n) (run : Run n c t k) : value n c t ≤ n^(n^k) := by
  induction run with
  | done => exact Nat.le_of_eq (by simp [value, level])
  | save r ih =>
    rw [value, value, level, Nat.pow_succ n, Nat.pow_mul]
    exact Nat.pow_le_pow_left ih n
  | zero a b xs r ih =>
    have eq : value n c (app (app (atom 0) a) b) = value n c (rep a n b) := by
      rw [value, value, value, level, rep_value]
    exact Nat.le_trans (Nat.le_of_eq (plug_eq eq xs)) ih
  | pos j a b w xs r ih =>
    rcases Nat.eq_or_lt_of_le (value_ge hn c w) with eq | lt
    · have eq' : value n c (atom (j+1)) = value n c (grow w j c) := by
        rw [value, level, grow_value, ← eq]
      exact Nat.le_trans (Nat.le_of_eq (plug_eq eq' (a :: b :: w :: xs))) ih
    · exact Nat.le_trans (Nat.le_of_lt (strict_step hn lt j a b xs)) ih

/-- For an observed tree the lower bound already appears in the count. -/
theorem count_bound (hn : 2 ≤ n) (run : Run n c (observe t) k) : n^(value n c t) ≤ k := by
  have b := run_bound hn run
  exact Nat.le_of_not_lt fun h =>
    Nat.not_lt_of_ge b (Nat.pow_lt_pow_right hn (Nat.pow_lt_pow_right hn h))

/-- The arithmetic floor on the positive Church inputs n ≥ 2. -/
theorem hydra61 (hn : 2 ≤ n) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
      n^(n^(n^(level n 2 n))) ≤ p := by
  obtain ⟨k,run⟩ := Two.observed n (atom n)
  exact ⟨_,run.linear_answer (by omega),run_bound hn run⟩

set_option exponentiation.threshold 1024 in
theorem level_two : level 2 2 2 = 2^1024 := by
  calc
    level 2 2 2 = 16^256 := by
      have e : level 2 2 1 = 16 := by decide
      rw [level, tower, tower, tower, e, show 16^2 = (256 : Nat) by decide]
    _ = ((2:Nat)^4)^256 := congrArg (fun z : Nat => z^256) (show 16 = (2:Nat)^4 by decide)
    _ = 2^(4*256) := (Nat.pow_mul (2:Nat) 4 256).symm
    _ = 2^1024 := congrArg (fun z : Nat => 2^z) (show (4:Nat)*256 = 1024 by decide)

theorem input_two :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C 2)) p ∧
      2^(2^(2^(2^1024))) ≤ p := by
  obtain ⟨p,h,b⟩ := hydra61 (n:=2) (by decide)
  rw [level_two] at b
  exact ⟨p,h,b⟩

/-- A bounded certificate for strict increase. Stop the first time a positive
head receives a compound third operand. Before that, take actual raw moves.
Failure of this test carries no information. -/
def gain (n c : Nat) : Nat → T → Bool
  | 0, _ => false
  | fuel+1, a =>
    match Game.spine a [] with
    | (0, [x]) => gain n c fuel x
    | (0, x :: z :: xs) => gain n c fuel (plug (rep x n z) xs)
    | (j+1, x :: z :: w :: xs) =>
      match w with
      | app _ _ => true
      | atom _ => gain n c fuel (plug (triple (grow w j c) x z w) xs)
    | _ => false

private theorem app_gt (hn : 2 ≤ n) (c : Nat) (a b : T) : n < value n c (app a b) := by
  have ha := value_ge hn c a
  have hb := value_ge hn c b
  rw [value]
  calc
    n = n^1 := (Nat.pow_one n).symm
    _ < n^(value n c a) := Nat.pow_lt_pow_right hn (Nat.lt_of_lt_of_le hn ha)
    _ ≤ _ := Nat.pow_le_pow_left hb _

theorem gain_sound (hn : 2 ≤ n) (run : Run n c t k) {fuel : Nat} (hit : gain n c fuel t = true) :
    value n c t < n^(n^k) := by
  induction run generalizing fuel with
  | done =>
    cases fuel <;> contradiction
  | save r ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [value, value, level, Nat.pow_succ n, Nat.pow_mul]
      exact Nat.pow_lt_pow_left (ih (fuel:=fuel) hit) (by omega)
  | zero a b xs r ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [gain, Game.spine_plug, List.append_nil] at hit
      have eq : value n c (app (app (atom 0) a) b) = value n c (rep a n b) := by
        rw [value, value, value, level, rep_value]
      rw [plug_eq eq xs]
      exact ih (fuel:=fuel) hit
  | pos j a b w xs r ih =>
    cases fuel with
    | zero => contradiction
    | succ fuel =>
      rw [gain, Game.spine_plug, List.append_nil] at hit
      rcases Nat.eq_or_lt_of_le (value_ge hn c w) with eq | lt
      · have eq' : value n c (atom (j+1)) = value n c (grow w j c) := by
          rw [value, level, grow_value, ← eq]
        refine Nat.lt_of_le_of_lt (Nat.le_of_eq (plug_eq eq' (a :: b :: w :: xs))) ?_
        cases w with
        | atom => exact ih (fuel:=fuel) hit
        | app u v => exact False.elim (Nat.ne_of_lt (app_gt hn c u v) eq)
      · exact Nat.lt_of_lt_of_le (strict_step hn lt j a b xs) (run_bound hn r)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem gain_two : gain 2 2 179 (start 2) = true := by decide +kernel

theorem gain_four (n : Nat) : gain (n+4) 2 7 (start (n+4)) = true := by rfl

theorem strict_hydra61 (hn : 2 ≤ n) {fuel : Nat} (hit : gain n 2 fuel (start n) = true) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
      n^(n^(n^(level n 2 n))) < p := by
  obtain ⟨k,run⟩ := Two.observed n (atom n)
  exact ⟨_,run.linear_answer (by omega),gain_sound hn run hit⟩

theorem strict_two :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C 2)) p ∧
      2^(2^(2^(2^1024))) < p := by
  obtain ⟨p,h,b⟩ := strict_hydra61 (n:=2) (by decide) gain_two
  rw [level_two] at b
  exact ⟨p,h,b⟩

theorem strict_large (hn : 4 ≤ n) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
      n^(n^(n^(level n 2 n))) < p := by
  apply strict_hydra61 (by omega) (fuel := 7)
  have h := gain_four (n-4)
  rwa [Nat.sub_add_cancel hn] at h


/-! The missing input three has a very long segment without a certified gain.
Use the fan lemma at third operand M to skip such segments. A comparison
to a smaller run suffices, provided the numerical estimate stays the same. -/
private def Rich (n : Nat) (t : T) : Prop :=
  ∀ ⦃k⦄, Run n 2 t k → value n 2 t < n^(n^k)

private theorem inherit_rich {u : T} (hn : 2 ≤ n) (step : Basic n 2 t u)
    (le : value n 2 t ≤ value n 2 u) (yes : Rich n u) : Rich n t := by
  intro k run
  obtain ⟨l,lk,rl⟩ := run.basicProjection (by omega) step
  exact Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le (yes rl)
    (Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) lk)))

local infixl:70 " ⊙ " => T.app
local notation "M" => T.atom 0
local notation "J" => T.atom 1

/-- Two moves at minimum price. -/
private theorem descend (hn : 2 ≤ n) (j : Nat) (a b : T) (xs : List T)
    (h : Rich n (plug (rep (atom j) n (atom j) ⊙ a ⊙ b ⊙ M) xs)) :
    Rich n (plug (atom (j+1) ⊙ a ⊙ b ⊙ M) xs) := by
  let w := atom j
  have p := ((Basic.pos (n:=n) (c:=2) j a b M).trans
    ((((Basic.zero w w).left a).left b).left M)).plugged xs
  apply inherit_rich hn p _ h
  apply Nat.le_of_eq
  apply plug_eq (xs:=a::b::M::xs) (s:=atom (j+1)) (t:=rep w n w)
  rw [value, level, tower, tower, tower, rep_value]
  rfl

/-- Only J at third operand M has the exact valuation used here. -/
private theorem fan (hn : 2 ≤ n) {q : Nat} (hq : n^(n^n) = q) (a b : T) (xs : List T)
    (h : Rich n (plug (rep a q b ⊙ M) xs)) :
    Rich n (plug (J ⊙ a ⊙ b ⊙ M) xs) := by
  apply inherit_rich hn ((fan_two (observe_seed n 2) 0 a b
    (Nat.le_of_eq hq.symm)).plugged xs) _ h
  apply Nat.le_of_eq
  apply plug_eq (xs:=M::xs) (s:=J ⊙ a ⊙ b) (t:=rep a q b)
  rw [value, value, value, level, tower, tower, tower, level, rep_value, hq]

private theorem compound (hn : 2 ≤ n) (i : Nat) (a b u v : T) (xs : List T) :
    Rich n (plug (atom (i+1) ⊙ a ⊙ b ⊙ (u ⊙ v)) xs) := by
  intro k run
  exact gain_sound hn run (fuel:=1) (by rw [gain,Game.spine_plug,List.append_nil]; rfl)

/-- Once a pending operand is compound, peeling any number of J's
preserves that fact until the J J b head can see it. -/
private theorem peel (hn : 2 ≤ n) {d : Nat} (hq : n^(n^n) = d+2)
    (b u v : T) (i : Nat) :
    Rich n (rep J i (J ⊙ J ⊙ b) ⊙ (u ⊙ v) ⊙ M ⊙ M) := by
  induction i generalizing u v with
  | zero => exact compound hn 0 J b u v [M,M]
  | succ i ih =>
    let F := rep J i (J ⊙ J ⊙ b)
    exact fan hn hq F (u ⊙ v) [M]
      (ih F (rep F d (u ⊙ v)))

/-- Spend two fans. Each leaves a copy of the preceding pair J J waiting,
so that peeling the remaining q−1 J's will suffice. -/
private theorem many_pairs (hn : 2 ≤ n) {d : Nat} (hq : n^(n^n) = d+2) (t : T) :
    Rich n (rep (J ⊙ J) (d+2) t ⊙ M ⊙ M ⊙ M) := by
  let b := rep (J ⊙ J) d t
  let F := rep J (d+1) (J ⊙ J ⊙ b)
  exact fan hn hq J (J ⊙ J ⊙ b) [M,M]
    (fan hn hq F M [M] (peel hn hq b F (rep F d M) (d+1)))

/-- At input three the first two descents reach J (J (J J)) b M M M.
Two fans put q copies of J J in a row. Never expand the number q. -/
private theorem case_three {d : Nat} (hq : 3^(3^3) = d+2) : Rich 3 (start 3) := by
  have hn : 2 ≤ 3 := by decide
  let b := rep (atom 2) 2 (atom 2)
  let a := J ⊙ (J ⊙ J)
  exact descend hn 2 M M []
    (descend hn 1 b M [M]
      (fan hn hq a b [M,M]
        (fan hn hq (J ⊙ J) (rep a (d+1) b) [M,M]
          (many_pairs hn hq (rep a (d+1) b)))))

private theorem rich_answer (hn : 2 ≤ n) (r : Rich n (start n)) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
      n^(n^(n^(level n 2 n))) < p := by
  obtain ⟨k,run⟩ := Two.observed n (atom n)
  exact ⟨_,run.linear_answer (by omega),r run⟩

theorem strict_three :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C 3)) p ∧
      3^(3^(3^(level 3 2 3))) < p := by
  exact rich_answer (n:=3) (by decide) (case_three (d:=3^(3^3)-2) (by decide))

/-- The arithmetic floor is strict at every input at least two. -/
theorem strict_all (hn : 2 ≤ n) :
    ∃ p, Beta.HasAnswer (Beta.T.app (Beta.linear 2) (Beta.C n)) p ∧
      n^(n^(n^(level n 2 n))) < p := by
  rcases Nat.eq_or_lt_of_le hn with h | h
  · subst n
    exact strict_hydra61 (n:=2) (by decide) gain_two
  rcases Nat.eq_or_lt_of_le (show 3 ≤ n from h) with e | e
  · subst n
    exact strict_three
  · exact strict_large e

end Church.HydraFloor
