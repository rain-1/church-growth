# 503. A grammar that learns which arguments require protection

[Solver](../guard503.py) · [Checks](../test_guard503.py) · [Earlier grammar](485b-grammars.md)

Write $C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Score a closed program $P$ at input $n$ only when $P\,C_n$ normalizes by full normal-order β reduction to a literal $C_k$. There is no η rule.

**Theorem.** A successful call to `prove(P)` excludes every positive score at every $n\ge3$. Consequently the running record is bounded by a constant depending on the three exceptional inputs. The certificate does not evaluate that constant, classify divergence or exclude numerical zero.

## Three steps to safety

Consider 38-bit rank 22510842, `00011001010110000001011100110101101010`.

$$
P = \lambda m.m\,(m\,F\,m\,m),\qquad F=\lambda a b.a\,(b\,b)\,a .
$$

Write $M=C_n$. The proof synthesizes the following application table. The first grade $N$ represents a numerical computation, $G$ is guarded and $A,B$ are auxiliary grades.

| operator / operand | N | G | A | B |
|---|---|---|---|---|
| N | N | G | A | B |
| G | G | G | G | G |
| A | N | G | N | G |
| B | A | G | A | G |

If $a$ has grade $N$, evaluating the body $a\,(b\,b)\,a$ for $b$ ranging over the four columns gives $N,G,N,G$. Thus the abstraction over $b$ has grade $A$. Doing this for every grade of $a$ yields

$$
N \ \xrightarrow{F}\ A\ \xrightarrow{F}\ B\ \xrightarrow{F}\ G\ \xrightarrow{F}\ G .
$$

The guard obligation for the last two arrows holds because every $b$ occurs inside $b\,b$. Exposing the abstraction to a fresh $z$ puts every $z$ inside $z\,z$. Such a pair can never occur in $\lambda y.z^{[k]}y$ for $k>0$.

Thus $M\,F\,M:G$ once $n\ge3$. The cells $G\,N:G$ and $N\,G:G$ finish the proof. Notice that **no row implements the transition map of $F$**. Typing a literal step only along its orbit lets us prove a statement the table alone cannot express.

## The rules synthesized by the solver

Use grades $0,\ldots,d-1$, with $N=0$ and $G=1$. Fix a partial application table $R$, writing $R_i(j)$ for the grade of $i$ applied to $j$.

* Require $R_N(N)=N$. A defined $R_N(i)$ for $i\ne N$ must be nonnumerical. For such an $i$, if $R_N(i)=h$, every defined cell $R_h(j)=v$ must agree with $R_i^{[q]}(j)$ for all $q\ge3$. It suffices to check $R_i^{[3]}(j)=v$ and $R_i(v)=v$. Intermediate cells must exist.
* Guard grade $G$ and close the guarded set backwards under $R_N$. That is, if $R_N(i)$ is guarded then $i$ must be guarded too. Other auxiliary grades need no obstruction.
* Give the distinguished input $m$ grade $N$. After fixing an input it stands for the actual literal $C_n$. Variables in a context have their assigned grades. Application uses the table. A root redex may inherit a grade from its contractum.
* Introduce $\lambda x.U:i$ only for $i\ne N$. For each defined $R_i(j)=v$ require $U:v$ assuming $x:j$. If $i$ is guarded, also require the obstruction test below.
* For $E\,(\lambda x.U)\,V$, suppose $E:N$ and $V$ has grade $j_0$. An edge $j\to k$ means that $U:k$ under $x:j$. A path of length one to three from $j_0$ to a grade with a self-loop gives the whole expression that grade. This rule allows a result of any grade.

All judgments have finite derivations. In particular, even a cyclic table gives no cyclic axiom for a particular term. The solver tries all 8,362 admissible three-grade tables and then 34,604 four-grade tables with identity numerical row and total idempotent rows, up to exchange of the two auxiliary grades. A bitset stores which tables realize each judgment. The certificate records the table in row order, using digit $d$ for undefined. The example gives `guard0123111101012121`. The search limits nested shortcuts to two levels by default.

## Two ways of protecting a variable

A guarded abstraction applied to a fresh $z$ must exhibit one of the following obstructions in a reduct. Here all ordinary free variables have already been replaced by closed terms.

1. Every $z$ lies inside a forbidden pattern. Use $z$ with at least two operands, $z$ applied to a lambda or to itself, or a chain of unary $z$ applications ending in one of these. Also allow a subterm $z\,U$ with $\mathrm{FV}(U)\subseteq\{z\}$. This last **scope test** accepts $z$ applied to an older variable, which by now has a closed value. It rejects $z\,y$ when $y$ is a younger binder. In a positive numeral exposed to $z$, every unary $z$ argument contains the younger $y$. No reduction can add $y$ to a sealed argument.
2. The head is $z$ at any arity.
3. There are two leading lambdas, or one leading $\lambda y$ whose body has head $y$ or has all $y$ occurrences inside applications headed by $y$.

The distinguished input in a pattern counts as an actual lambda. Two extra syntactic tests from [485b](485b-grammars.md) expose these same obstructions. For $m\,(z\,U_1\ldots U_r)$ with $r\ge1$, expansion yields a body headed by $z$ with at least two operands. For $m\,(\lambda y.y\,U_1\ldots U_r)$ the power forwards its fresh argument to the head.

If **every binder of the original program uses its argument**, enable two stronger tests. In cases 1 and 3 one protected occurrence suffices. Also a $\lambda y$ whose body contains at least two free $y$ occurrences is obstructed. Indeed the supplied $C_n$ uses both binders, and the nonerasing fragment is closed under β reduction and substitution from itself. The number of free occurrences cannot decrease. All arguments in actual typed substitutions below are closed members of that fragment when this option is enabled. The requirement concerns the entire program. For instance $\lambda z.(\lambda w y.z\,y)(z\,z)$ contains a protected occurrence yet returns one because it erases the pair.

These conditions persist under β reduction, since a rigid variable head cannot contract and surrounding redexes can only relocate, duplicate or erase a whole protected pattern. In the nonerasing fragment the last possibility is absent. None of the obstructions reduces to $\lambda y.z^{[k]}y$ for $k>0$.

**Power lemma.** For closed $T$, an obstruction in a reduct of $Tz$ also occurs in a reduct of $T^{[q]}z$ for every $q\ge1$. For case 1 reduce the innermost copy. For case 2 repeat the calculation through successive copies until the head is $z$. For case 3 reduce the outermost copy, substituting the preceding iterate for $z$. The fresh $y$ is absent from that iterate. The nonerasing variant uses only nonerasing copies.


## Soundness with partial numerical computations

The subtle point is that $D:N$ **does not imply termination**. For example, leave every cell undefined except $N\,N:N$ and $G\,G:N$. Then $\lambda x.x\,x:G$ and its divergent self-application has grade $N$. What matters is whether a context succeeds in forcing two arguments.

Fix the input $m=C_n$ with $n\ge3$. Ordinary bound variables may be replaced by closed derivations of their assigned grades, restricted throughout to nonerasing terms if the strengthened tests were enabled. Substitution preserves a derivation by induction. A younger binder stays younger, closed older arguments cannot introduce a younger variable, and a required literal $m$ remains the actual numerical input. The root redex rule uses commutation of capture-avoiding substitution with contraction.

Let $h$ count deterministic weak-head contractions. We use the [head-step lemma](115-spine.md). If $h$ is finite, contracting anywhere cannot increase it, and a head contraction decreases it strictly. In particular, if a closed prefix $E$ reduces to a literal $C_q$, replacing $E\,U\,V$ by $U^{[q]}V$ in head position gives a strict decrease whenever the original head count is finite. To see the strictness, first expose the leading lambda of $E$ if necessary, use confluence to normalize that prefix, and then contract the two leading redexes.

We prove the following two implications simultaneously for a closed derivation of $D$.

* If $D:N$ and $D\,P\,Q$ reaches weak head normal form for any given two arguments, $D$ reduces to some $C_q$ with $q\ge3$.
* If $D$ has a guarded grade and $D\,z$ reaches weak head normal form for fresh $z$, then $D\,z$ has an obstructed reduct.

Induct lexicographically on the head count of the displayed observation and the size of the derivation of $D$. A shorter head prefix has head count at most that of the whole observation. Thus a subderivation used at equal cost is legitimate. Keep the final observation arguments separate from any typed operands.

The case $D=E\,U$ from the cell $N\,N:N$ deserves separate treatment. Apply the first assertion to $E\,U\,P$ to obtain $E\to^* C_q$. Then $U^{[q]}P\,Q$ has strictly lower cost. Apply the first assertion again to its head $U$ with arguments $U^{[q-1]}P,Q$. Thus $U\to^* C_s$, so $E\,U\to^* C_{s^q}$.

In general peel off ordinary table applications whose operator has grade other than $N$, retaining the typed operands in order. Examine the head derivation that remains.

* A root redex contracts, lowering the cost. Rebuild the remaining typed applications and use induction.
* A literal numerical axiom has no peeled operands and proves the first assertion directly.
* An abstraction with a typed operand contracts at the head. Its row and substitution give a derivation with the remaining operands. The cost fell. With no typed operand its grade must be guarded, so the syntactic obstruction applies.
* For the literal-step shortcut $E\,(\lambda x.U)\,V$, the first assertion on this prefix gives $E\to^*C_q$. Expansion decreases the cost. The path and its self-loop give a derivation of the $q$-fold iterate using substitution and the root redex rule. Reattach any remaining typed operands and use induction.
* Finally the head derivation can be $E\,T:h$ with $E:N$ and $T:i\ne N$. With a typed operand $X:j$, apply the first assertion to $E\,T\,X$. Expansion gives $T^{[q]}X$ of grade $R_h(j)$ by the table condition, at strictly lower cost. With no typed operand $h$ is guarded and so is $i$. Apply the first assertion to $E\,T\,z$ and expand to $T^{[q]}z$. The cost of $Tz$ is at most that of this iterate, since substitution of the preceding iterate for the fresh variable preserves every head step up to a lambda or variable head. The second assertion now applies to $Tz$ at lower cost. Use the power lemma.

The numerical application case treated separately cannot have peeled operands because peeling stops at a numerical operator. This exhausts the head derivations. If the returned grade $G$ normalized to a positive numeral, its observation on $z$ would have a finite weak head calculation. By confluence the resulting obstruction would have to reduce to the exposed positive numeral, a contradiction.

## Experiment

On the 955 programs in [the 38-bit residual list](../results/unrouted/remaining38.csv), three grades accept **198** and four grades add **26**, for **224** standalone exclusions. Other methods may overlap. The four-grade step is deliberately incomplete, and exhaustion of either search says nothing about universality.

```sh
python3 -m unittest test_guard503
python3 test_guard503.py
python3 - <<'PY'
import blc, csv, guard503
from collections import Counter
with open('results/unrouted/remaining38.csv') as src:
    labels = [guard503.prove(blc.parse(row['program'])) for row in csv.DictReader(src)]
print(Counter(len(x) if x else 0 for x in labels))  # 14:198, 21:26, 0:731
PY
```

For every closed program through 20 bits, the finite check also tries inputs 3 and 4 by full normal-order reduction with limits of 96 steps and 384 nodes. Of 3,626 completed checks, 514 gave positive numerals, all outside the accepted set. Another 318 checks hit limits. These are implementation checks separate from the proof.
