import Church.Raw
import Church.Beta

/-!
Physical semantics for finite hydra runs. The count k records the pending
applications of the seed numeral, not the number of β contractions.
-/
namespace Church
open T

def plug (a : T) : List T → T
  | [] => a
  | b :: bs => plug (app a b) bs

/-- Big-step semantics for the raw game, following the active (operator) path.
No pruning, label change or derived fan is admitted here. -/
inductive Run (n c : Nat) : T → Nat → Prop where
  | done : Run n c (atom 0) 0
  | save {a k} : Run n c a k → Run n c (app (atom 0) a) (k+1)
  | zero (a b : T) (xs : List T) {k} :
      Run n c (plug (rep a n b) xs) k →
      Run n c (plug (app (app (atom 0) a) b) xs) k
  | pos (j : Nat) (a b y : T) (xs : List T) {k} :
      Run n c (plug (triple (grow y j c) a b y) xs) k →
      Run n c (plug (triple (atom (j+1)) a b y) xs) k

/-- Replace a raw label j by H_c iterated j times around C_n. -/
def den (n c : Nat) : T → Beta.T
  | atom j => Beta.X c j n
  | app a b => Beta.T.app (den n c a) (den n c b)

@[simp] theorem den_zero (n c : Nat) : den n c (atom 0) = Beta.C n := rfl

theorem den_rep (n c : Nat) (a : T) (k : Nat) (b : T) :
    den n c (rep a k b) = Beta.iter (den n c a) k (den n c b) := by
  induction k <;> simp_all [den, rep, Beta.iter]

theorem den_grow (n c : Nat) (y : T) (j r : Nat) :
    den n c (grow y j r) = Beta.copies (den n c y) r (Beta.X c j n) := by
  induction r <;> simp_all [den, grow, Beta.copies]

theorem den_start (n c t : Nat) :
    den n c (start t) = Beta.launch c t n := rfl

variable {n c k : Nat} {a b : T}

theorem den_plug (h : Beta.Red (den n c a) (den n c b)) (xs : List T) :
    Beta.Red (den n c (plug a xs)) (den n c (plug b xs)) := by
  induction xs generalizing a b with
  | nil => exact h
  | cons x xs ih => exact ih (a := app a x) (b := app b x) (h.left _)

/-- The zero rule is a Church iteration, including under further applications. -/
theorem den_step_zero (n c : Nat) (a b : T) (xs : List T) :
    Beta.Red (den n c (plug (app (app (atom 0) a) b) xs))
      (den n c (plug (rep a n b) xs)) := by
  apply den_plug
  rw [den_rep]
  exact Beta.C_iter _ _ _

/-- At a positive index the raw insertion is exactly an H expansion. -/
theorem den_step_pos (n c j : Nat) (a b y : T) (xs : List T) :
    Beta.Red (den n c (plug (triple (atom (j+1)) a b y) xs))
      (den n c (plug (triple (grow y j c) a b y) xs)) := by
  apply den_plug
  simp only [triple, den, den_grow]
  exact Beta.X_step _ _ _ _ _ _

/-- Every finite run gives a directed full β reduction to k saved applications. -/
theorem Run.reduces (r : Run n c a k) :
    Beta.Red (den n c a) (Beta.iter (Beta.C n) k (Beta.C n)) := by
  induction r with
  | done => exact Beta.Red.refl _
  | save r ih => exact Beta.Red.right _ ih
  | zero a b xs r ih => exact (den_step_zero _ _ a b xs).trans ih
  | pos j a b y xs r ih => exact (den_step_pos _ _ j a b y xs).trans ih

/-- Exact normal form index n^(n^k) and its unshared bit length. -/
theorem Run.answer (r : Run n c a k) (hn : 0 < n) :
    Beta.HasAnswer (den n c a) (n^(n^k)) := by
  cases n with
  | zero => contradiction
  | succ n => exact Beta.game_readout r.reduces

theorem Run.candidate_answer (r : Run 2 c (start 16) k) :
    Beta.HasAnswer (Beta.candidate c) (2^(2^k)) :=
  Beta.candidate_readout ((r.answer (by decide)).1)

theorem Run.linear_answer (r : Run n c (start n) k) (hn : 0 < n) :
    Beta.HasAnswer (Beta.T.app (Beta.linear c) (Beta.C n)) (n^(n^k)) :=
  Beta.readout ((Beta.linear_launch _ _).trans (r.answer hn).1)

private theorem last_readout {t : Beta.T} {p : Nat} (hp : 0 < p)
    (r : Beta.Red t (Beta.C p)) (n : Nat) :
    Beta.Red (Beta.T.app t (Beta.C n)) (Beta.C (n^p)) := by
  cases p with
  | zero => contradiction
  | succ p => exact Beta.final_arg r

theorem Run.extra_answer (r : Run n c (start n) k) (hn : 0 < n) :
    Beta.HasAnswer (Beta.T.app (Beta.extra (Beta.linear c)) (Beta.C n)) (n^(n^(n^k))) :=
  Beta.readout ((Beta.extra_linear_launch _ _).trans
    (last_readout (Nat.pow_pos hn) (r.answer hn).1 n))

theorem Run.square_answer (r : Run n c (start (n^2)) k) (hn : 0 < n) :
    Beta.HasAnswer (Beta.T.app (Beta.square c) (Beta.C n)) (n^(n^(n^k))) :=
  Beta.readout ((Beta.square_launch _ _).trans
    (last_readout (Nat.pow_pos hn) (r.answer hn).1 n))

/-- The compiler uses a single binder for H and one for the seed. -/
def body : T → Beta.T
  | atom j => Beta.iter (Beta.T.var 0) j (Beta.T.var 1)
  | app f x => Beta.T.app (body f) (body x)

theorem body_scoped (a : T) : Beta.Scoped 2 (body a) := by
  induction a with
  | atom j =>
    induction j <;> simp_all [body, Beta.iter, Beta.Scoped]
  | app f x ihf ihx => exact And.intro ihf ihx

theorem body_den (n c : Nat) (a : T) :
    Beta.sub (Beta.H c) 0 (Beta.sub (Beta.C n) 1 (body a)) = den n c a := by
  induction a with
  | atom j => simp [body, Beta.sub, den, Beta.X]
  | app f x ihf ihx => simp only [body, Beta.sub, den, ihf, ihx]

def observe (a : T) := triple a (atom 0) (atom 0) (atom 0)

def emit (c : Nat) (a : T) := Beta.emitted c (body a)

theorem emit_closed (c : Nat) (a : T) : Beta.Closed (emit c a) :=
  Beta.emitted_closed _ (body_scoped _)

theorem emit_den (n c : Nat) (a : T) :
    Beta.Red (Beta.T.app (emit c a) (Beta.C n)) (den (n+2) c (observe a)) := by
  have r := Beta.emitted_launch c n (body_scoped a)
  rw [body_den] at r
  exact r

theorem Run.emit_answer (r : Run (n+2) c (observe a) k) :
    Beta.HasAnswer (Beta.T.app (emit c a) (Beta.C n)) ((n+2)^((n+2)^k)) :=
  Beta.readout ((emit_den _ _ _).trans (r.answer (by omega)).1)

/-- Appending an argument after a raw action leaves its head action unchanged. -/
theorem plug_end (t : T) (xs : List T) (u : T) :
    plug t (xs ++ [u]) = app (plug t xs) u := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => exact ih _

/-- Composition of two terminating machines takes l + n^k saved applications.
This is a statement about runs, independent of confluence for λ terms. -/
theorem Run.composite (r : Run n c a k) {l : Nat} (s : Run n c b l) :
    Run n c (app a b) (l + n^k) := by
  induction r generalizing b l with
  | done =>
    rw [Nat.pow_zero]
    exact .save s
  | @save a k r ih =>
    have pow (m : Nat) : Run n c (rep a m b) (l + n^k*m) := by
      induction m with
      | zero => simpa [rep] using s
      | succ m im =>
        rw [rep, Nat.mul_succ, ← Nat.add_assoc]
        exact ih im
    rw [Nat.pow_succ]
    exact .zero _ _ [] (pow n)
  | zero a x xs r ih =>
    have u := ih s
    rw [← plug_end] at u ⊢
    exact .zero _ _ _ u
  | pos j a x y xs r ih =>
    have u := ih s
    rw [← plug_end] at u ⊢
    exact .pos _ _ _ _ _ u

theorem Run.append_seed (r : Run n c a k) : Run n c (app a (atom 0)) (n^k) := by
  simpa using r.composite (.done)

theorem Run.observe_count (r : Run n c a k) :
    Run n c (observe a) (n^(n^(n^k))) :=
  r.append_seed.append_seed.append_seed

theorem observe_seed (n c : Nat) : Run n c (observe (atom 0)) (n^n) := by
  simpa using (Run.done (n := n) (c := c)).observe_count

theorem observe_append (r : Run n c (observe a) k) :
    Run n c (observe (app a (atom 0))) (n^k) :=
  r.append_seed

private def focus : T → List T → Nat × List T
  | atom j, xs => (j, xs)
  | app f x, xs => focus f (x :: xs)

private theorem focus_plug (a : T) (xs ys : List T) :
    focus (plug a xs) ys = focus a (xs ++ ys) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => exact ih _

private inductive View (n c : Nat) : Nat × List T → Nat → Prop where
  | done : View n c (0, []) 0
  | save {a : T} {k : Nat} : Run n c a k → View n c (0, [a]) (k+1)
  | zero (a b : T) (xs : List T) {k : Nat} :
      Run n c (plug (rep a n b) xs) k → View n c (0, a :: b :: xs) k
  | pos (j : Nat) (a b y : T) (xs : List T) {k : Nat} :
      Run n c (plug (triple (grow y j c) a b y) xs) k →
      View n c (j+1, a :: b :: y :: xs) k

private theorem view (r : Run n c a k) : View n c (focus a []) k := by
  cases r with
  | done => exact .done
  | save p => exact .save p
  | zero a b xs p =>
    rw [focus_plug, List.append_nil]
    exact .zero a b xs p
  | pos j a b y xs p =>
    rw [focus_plug, List.append_nil]
    exact .pos j a b y xs p

/-- Termination determines a unique count, even for n = 0 or n = 1. -/
theorem Run.unique (r : Run n c a k) {l : Nat} (s : Run n c a l) : k = l := by
  have v := view s
  clear s
  induction r generalizing l with
  | done => cases v; rfl
  | save r ih =>
    cases v with
    | save z => exact congrArg Nat.succ (ih (view z))
  | zero a b xs r ih =>
    rw [focus_plug, List.append_nil] at v
    cases v with
    | zero _ _ _ z => exact ih (view z)
  | pos j a b y xs r ih =>
    rw [focus_plug, List.append_nil] at v
    cases v
    apply ih
    apply view
    assumption

end Church
