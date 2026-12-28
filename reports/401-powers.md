# 401. Proving every positive power fails on every other power

**Result.** [The automatic prover](../power49.py) proves weak-head divergence for representatives 78, 80, 96, 101 and 102 of [396](396-residual.md). These terms never expose a first lambda. It also works on the inner demand of row 82. The argument applies to infinitely many exponents and permits them to change at every step.

Weak head means left-spine β-reduction, stopping at an exposed lambda or variable head. Consequently these closed sources have no full β-normal form. Write $M=C_2$, $\Delta x=x x$, $I x=x$, $Z a b=b$, $K a b=a$, $B=K M$, $E=K B$. A power $X^k$ for $k\ge1$ is $\lambda z.X^{[k]}z$, with $X^1=X$ when X is a lambda. Iteration is composition, distinct from a left-associated spine.

## The descent

Take a closed $X=\lambda x.x\,u_1\ldots u_m$ with $m\ge0$. Every positive power forces its input to weak head whenever the application reaches weak head. Call any such power P. Suppose for every $p=X^k$ the **body** of $X p$ reduces to an application of two positive powers with any suffix of arguments. Then no $X p$ reaches weak head.

Indeed, choose a successful $X p$ of least head length. Its forced contraction spends one step. Subsequent internal reductions cannot increase the remaining head length by [115](115-spine.md). Removing a suffix cannot increase it either. The first power applied to the second demands an X applied to that second power, contradicting minimality. The suffix may be empty. Neither exponent needs to recur.

## Finding a finite proof

The search first exposes a self-application by up to nine head steps. It can contract a leading $\Delta$ in the generator's body, and accepts a right copy $\lambda y.X y$ when X is a closed lambda. The latter reduces to X by β under the binder. There is no η rule.

1. Evaluate the body of X symbolically on six inputs $I,Z,M,N,B,E$, where N stands for any $C_i$, $i\ge2$. Each successful output describes every member of its input class. For example $C_i C_j=C_{j^i}$, and positive iteration of a constant function gives that same constant function.
2. Delete columns whose image is unknown or outside the surviving columns, to a fixed point. Iterate the resulting finite vector of images starting at exponent one. Stop when the **joint** vector repeats. Each vector describes the same exponent in all columns.
3. For each vector let p denote that power. If the evaluator derives $X(K p)\to^*K p$ using this vector, add $p(K p)\to^*K p$ by induction on the number of copies of X, keeping p fixed as the payload.
4. Evaluate the body on p. A numeral of index at least two acting on a power gives a power, potentially of a different exponent. Only the original p has the tested vector. Applying any two powers gives a witness to the descent. Such a witness can pass through further arguments on its right. It cannot simply be extracted from an arbitrary operand.

The evaluator also contracts $\Delta u$ to $u u$, handles constant functions, and simplifies $\lambda y.p y$ for known lambdas by β. Each finite rule follows by substitution or positive iteration. A missing transition or a budget cutoff yields no proof. In particular, if the live table is empty, the body must succeed without those facts. The circular step in the theorem is paid for by a forced contraction, never by assuming a result for an untested application.

## The five witnesses

The row numbers are one-based in [the source ledger](../results/literal49.tsv). The last three start at $\Delta X$.

| Row | Source or generator | Key fact |
|---:|---|---|
| 78 | $(\lambda v.v(\lambda x.v(x B x)))\Delta$ | $X x=(x B x)(x B x)$ |
| 80 | $(\lambda v.v(\lambda y.v y))X$, $X x=x(x B x)$ | $p B$ is numerical |
| 96 | $X x=x(K x)I(M x)$ | $p(K p)=K p$ |
| 101 | $X x=x(x B(\lambda y.x y))$ | $p B$ is numerical |
| 102 | $X x=x(x(K(x B))x)$ | Two alternating columns |

In 78, 80 and 101, X sends B to a numeral and numerals of index at least two to numerals in that class. Indeed $C_i B$ reduces to B, and $B C_i=M$. On B itself, $B B B$ gives $M B=B$ in the inner expression, so the complete result is $B B=M$ in all three cases. Thus $(p B)p$ is a power. Row 78 applies this power to itself. The other two apply p to that power.

For 96, $X I=I$, so $p I=I$. We have

$$
 X(K p)\to^*p I(M(K p))\to^*K p .
$$

Hence $p(K p)=K p$ and $X p\to^*p(M p)$.

Row 102 illustrates why the vector must retain correlations. Direct substitution gives $X B=M$, $X M=B$ and $X E=B$. For example, $M B=B$, $M(K B)=E$, $E M=B$, so $X M=M B=B$. The vectors are

| Exponent | $p B$ | $p E$ | $p(K(p B))$ |
|---|---|---|---|
| Odd | M | B | M |
| Even | B | M | M |

Thus $X p\to^*p(M p)$ again. Forgetting the correlation would allow a spurious B in the last column. This proof determines the effect of an unbounded exponent using a single bit.

## Replay

Run `python3 -BO power49.py` to search the 58 representatives, print the vectors and cycle starts, and run negative controls. The argument for the algorithm is handwritten. The probe vocabulary and syntactic recognizers limit coverage. [402](402-parents.md) gives examples where an additional index is useful.
