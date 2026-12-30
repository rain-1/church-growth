# 509. A counter that changes the grammar

[The solver](../residue509.py) discovered **two different grammar proofs for the same program**. Neither of the two suffices on its own. The program is 38-bit rank 32113963.

~~~text
00010110000110000001010110110111101010
λm.m (λa.a (λb c.c b m c)) m
~~~

Supply the closed program with the free input $M=C_n=\lambda f x.f^{[n]}x$, using square brackets for iteration. Use full normal-order β reduction without η. Only a literal $C_k$ scores k. The running maximum starts at $-1$ and ignores other outcomes.

Write $B=\lambda b c.c\,b\,M\,c$. The program supplies **n successive arguments B** to M. The grammar keeps track of one bit of this counter. The claim proved for every program accepted by the solver is that **no positive score can occur on any input $n\ge6$**. In particular its running maximum is bounded by a constant determined by the five inputs after zero, the input zero, and the possible score zero. This leaves termination open.

## Why parity makes the difference

A grade is a syntactic judgment assigned to a term. The row of an operator gives the grade of its result for each possible operand grade. Write N for numerical, G for guarded against positive numeral output, and A for an auxiliary grade. An auxiliary grade need not imply anything about the final output.

| Operator | Even table on N, G, A | Odd table on N, G, A |
|---|---|---|
| N | N G A | N G A |
| G | N G A | A A A |
| A | G G G | N G A |

In both tables there are two identity rows and one constant row. The constant row returns the grade of the other identity row besides N. These rows are unchanged by every positive power. This permits $N\,i:i$ in both tables.

Fix any grade for b and give c any of the three grades. Then $c\,b\,M\,c$ has the grade of c. Indeed, the first two applications give either N or the other identity grade. Both act as the identity on the final argument. The abstraction over c is guarded when necessary because its body has head c. Thus $B\,b$ can be assigned G in the even table and A in the odd table. In both assignments we use the identity row. We can now assign B the grade **A on the even branch and G on the odd branch**, using the constant row. For the latter judgment, B on a fresh variable yields an abstraction with its own bound variable at the head. That is a valid obstruction.

Starting from M of grade N, each step $a\mapsto a B$ therefore follows one of the two paths

$$
\begin{array}{ll}
\text{even table}&N\to A\to G\to A\to G\to\cdots,\\
\text{odd table}&N\to G\to A\to G\to A\to\cdots.
\end{array}
$$

The target grade G occurs at exactly the desired steps. The solver discovers both tables without assigning any grade to the step as a whole. It checks paths for the body with its argument set to the current grade. The proof uses a two-state cycle even though the individual rows for B are idempotent. Applying B and **appending** B are different operations.

## A second discovery from leaving one cell undefined

One four-grade table handles **18** of the [517 remaining 38-bit candidates](../results/round501/open38.csv) in this experiment. Here is rank 34779204 and a family it belongs to.

~~~text
01000110100000011001011001100111010110
(λm.m m) (λm a.a (a (a (m a)) m))
~~~

Let $T_k m a=a((a^{[k]}(m a))m)$ for $k\ge1$. The displayed term is the square of $T_2$. With auxiliary grades A and H the table is

| Operator | N | G | A | H |
|---|---|---|---|---|
| N | N | G | A | H |
| G | G | G | G | G |
| A | H | G | G | H |
| H | — | G | G | G |

Each defined row entry is unchanged by any further application of the same row. The missing cell removes an obligation that would otherwise restrict how we can introduce H.

For $a$ of grade G, A or H, the grade of $a(m a)$ is always G. In fact $m\,a$ is G except when $m=N$, giving the grade of a, or $(m,a)=(A,H)$, giving H. Each of these cases maps to G under the next a. Further calls fix G. Applying this result to m and then applying a gives G again.

For $a=N$ its action is the identity. If $m=G$ we get G and if $m=A$ we get $H\,A=G$. For $m=N$ the answer is N, and for $m=H$ the expression $m\,a$ has no grade. We can now give the abstraction over a the following grades as m varies.

| m | N | G | A | H |
|---|---|---|---|---|
| $T_k m$ | H | G | G | H |

H requires no result on an N argument, exactly what was needed for the two outside columns. The guard for the central columns holds since the body has head a. The displayed row is the row of A. Hence $T_k:A$ and $T_k T_k:G$. Because these terms ignore the Church input at the source level, one more application to M is required. The cell $G\,N=G$ supplies that last step. This argument works for every positive k.

## How to synthesize and check these proofs

The [earlier grammar](503-guarded-tables.md) supplies the basic introduction, application, root contraction and variable protection rules. We change the grading of a numeral power and the literal-step shortcut. Fix parity p of the supplied n. A table is partial, with grade 0 for N and 1 for G. Undefined entries are encoded by the number of grades. A three-grade table can be embedded in four by giving every entry involving the unused grade no value.

1. Require $R_N(N)=N$. A defined $R_N(i)=h$ for $i\ne N$ must have $h\ne N$. For each defined $R_h(j)=v$ check $R_i^{[6+p]}(j)=v$ and $R_i^{[2]}(v)=v$. Each intermediate cell used by these equalities must be defined. This proves agreement for every possible exponent at least six of parity p.
2. Start the guarded set at G and close it under predecessors of the N row. To assign a lambda a grade i other than N, check the body for every defined cell of row i, taking its input as the bound variable's grade. A guarded grade additionally requires one of the obstructions in [503](503-guarded-tables.md). The optional stronger occurrence test still requires a completely nonerasing source.
3. For $E\,(\lambda a.U)\,Y$ with $E:N$, make an edge $i\to j$ if $U:j$ assuming $a:i$. Form the set of possible initial grades of Y. Advance this set one edge at a time. At each position, mark a path if it has visited a vertex on a closed walk of length two, including a self-loop traversed twice. Propagate marks along with the reachable grades. After $6+p$ steps, permit any marked destination. The marked walk can be inserted as often as needed at the visited vertex. Its location **need not be the destination**.
4. Require a G judgment for the whole application of the source to M on each parity. Different tables, paths and intermediate judgments are allowed. The implementation uses one bit per table per parity, two levels of shortcuts, and a size cutoff on explicit β contractions.

The proof of [503](503-guarded-tables.md) goes through with the following strengthening. If a closed term D has grade N and $D\,P\,Q$ reaches weak head normal form, then D reduces to $C_s$ with **$s\ge6$ and $s\equiv p\bmod2$**. The other assertion remains that a guarded term on a fresh variable has an obstructed reduct whenever the head calculation succeeds.

Use the same simultaneous induction on weak-head cost, then derivation size. The literal input gives the new condition. The numerical cell $N\,N:N$ combines exponents by $u,v\mapsto v^u$, which preserves the lower bound and parity. With an operand waiting, expanding a numerical operator at a table cell now uses the checked row powers of step 1. The literal-step shortcut expands to a path of exactly s typed calls by step 3. Each expansion includes a head contraction, so the rebuilt derivation invokes the induction at lower cost. With no operand waiting on a power of guarded grade, predecessor closure and the power lemma of 503 give the obstruction. The remaining cases are substitution at a lambda and root contraction, both unchanged. This proof allows divergent terms of grade N. It requires the exponent only when the observation forces the two arguments.

## Discovery and replay

The unrestricted three-grade search tries $3^2 4^6=36,864$ candidate tables before parity validation. The four-grade search with identity N row allows a partial idempotent on each other row. Each row has 104 choices by choosing the fixed points and mapping the other entries either to an existing fixed point or to undefined. Dropping total tables already covered in 503 and identifying swaps of the two auxiliary grades gives **528,764** new candidates. Further discovery tries two sparse row templates, allowing a nonidempotent last row. This larger search is incomplete.

For deployment we kept a small bank of 21 table parameters from these searches and exploratory sparse-row trials. Each table is revalidated for each parity. No program rank is used by the prover. Its 31 successes on the 517 programs are standalone results, with possible overlaps with other methods. Only one of the 31, rank 32113963, needs different tables for the two parities in this bank. The partial four-grade rows account for most of the additional coverage.

~~~sh
python3 residue509.py --synthesize 32113963
python3 residue509.py --synthesize 34779204
python3 residue509.py
python3 -m unittest test_residue509
~~~

Both synthesis commands recover the tables above without consulting the bank. The first gives `phase-012012111-012222012`, the second `phase-0123111131134111-0123111131134111`. The ordinary replay rechecks each returned pair alone, including validity of its numerical rows. [The tests](../test_residue509.py) include the infinite family's first six instances, wrong-parity controls, and bounded evaluations at six and seven for accepted programs through 20 bits. Timeouts contribute nothing to the proof. These are exploratory proofs with executable checks.
