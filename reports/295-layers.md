# 295. How many arguments does it take to force a larger square?

The [34-bit screen](../results/partial34/screen.csv) contains many programs for which we already know an input that diverges. A different question remains. Can one of these programs keep setting records on a thin subsequence of successful inputs?

Use full β-normalization without η. Write $M=C_n=\lambda f x.f^{[n]}x$, with brackets denoting iteration. Application associates to the left. A successful numerical answer from a closed P means that $P M$ reduces to a literal $C_k$ up to renaming. [The record](275-partial.md) is the largest such k on any input up to the cutoff, initially $-1$.

**Theorem.** For any program accepted by [reject34.py](../reject34.py), at every $n\ge4$ a numerical answer implies $k=0$. Thus the record is constant from cutoff four onward, or from the first later successful zero if no answer had been seen. Every such program eventually loses to the [reset](278-reset.md).

The procedure recognized 201 of the 13,101 second-stage programs. This includes all 40 remaining 34-bit sources beginning `00` with a divergence witness but no comparison after the [33-bit methods](292-rivals.md). The proofs use syntax and arbitrary symbolic clocks. They do not compare BLC identifiers.

## Paying for unused binders

Let $K^d y$ denote d unused binders around y. Consider the infinite family

$$
S x=x^{[e]}\big(K^d(x^{[j]})\big)\ R_1(x)\cdots R_b(x),
\qquad P_r=S^{[r]} .
$$

Here e,j,d are positive, b is nonnegative, and the trailing terms are arbitrary. A one-fold power in the syntax may be the expression itself. In computations on known abstractions a fresh unary expansion reduces back to the same abstraction by β alone.

Notice the asymmetry. On any argument S forces its first copy of x to expose a lambda. On an argument $K^l V$ with $l\ge b+1$ it can eat an entire group of unused binders without evaluating **any** of its trailing terms. Indeed the outermost copy consumes the first binder to give $K^{l-1}V$ and then each trailing argument removes one more. Thus

$$S(K^l V)=K^{l-b-1}V.$$

Suppose $d=(b+1)t$ for some positive t. If $er>t$, then $S P_r$ has no weak head normal form. To see the arithmetic behind this test, reduce

$$
S P_r
= S^{[er]}(K^d P_{jr})\ R_1(P_r)\cdots R_b(P_r)
= S^{[er-t]}P_{jr}\ R_1(P_r)\cdots R_b(P_r).
$$

The innermost t calls stripped the wrappers. At least one S survives. Every surrounding S forces its operand, so the new compulsory subcall is $S P_{jr}$. The new exponent satisfies $ejr>t$ again. An infinite chain follows. This works even for $j>1$, when the original term need never repeat. It also works for $P_q P_r$ with any $q\ge1$ because all q copies force their operand. This extends [the increasing powers of note 292](292-rivals.md) to independently chosen amounts of padding and arbitrary suffixes.

As in [note 250](250-escape.md), we can measure these compulsory calls by the remaining length of a hypothetical terminating call-by-name weak head reduction. A forward β contraction anywhere cannot increase that length. Each step in the chain uses an actual head contraction of S before simplifying subterms, and dropping demanded contexts cannot increase the length. Thus the lengths would decrease strictly. This justification also applies to the demand arguments below.

A small off-stride example motivates tracking the suffix. For $S x=x(K x)(K x)$,

$$
S(K V)=V(K^2 V),\qquad S(K^2 V)=V .
$$

Thus for $r\ge2$,

$$
S P_r=S^{[r-1]}(P_r(K^2 P_r))(K P_r)
      =S^{[2r-2]}P_r(K P_r),
$$

which demands the same call. The checker uses cost one for this special body.

### Reading the test from syntax

The checker can see $x^{[e]}$ as a chain of positive powers whose exponents add. It reads a single power from x or by supplying it to one or more application trees of M. Every such tree is a numeral of index at least four, since $C_u C_v=C_{v^u}$ at positive indices. This composition multiplies exponents. The check keeps only the lower bounds one and four within each power, then adds lower bounds along the chain. For j it only needs positivity. While matching a body the search peels trailing operands one at a time, trying each suffix length, and may first take one forward β pass. No evaluation of the operands is required. The two sides of the comparison must use identical operators.

For example `0001000110100001011101000000011110` takes the square of $S x=M x(K^3 x)$. The multiplicity e is n, the layer cost is three, and $r=1$. Exactly four iterations already suffice for the proof to work. A deeper wrapper could delay this proof further. A failed inequality has no converse.

## Squares made solely from one letter

Start at an arbitrary numeral $N=C_s$, $s\ge4$. For each of the following recurrences take at least four updates and return the resulting state. The seed and iteration count may be different application trees of the input. The first automatic family has

$$X' y=X X\,E_1(y)\cdots E_l(y),$$

where each E is a nonempty binary application tree of y. Put $p=s^s$ and write $A$ for the first state.

* If $l\ge2$, then $A y=E_1(y)^{[p]}E_2(y)\cdots E_l(y)$ is a pure application tree of y with at least two leaves. Start at $A A$. At the head of any pure tree of A with at least two leaves, replace the redex $A B$ by that tree of copies of B. The remaining arguments are also pure trees of A. There are still at least two leaves. Hence the head reduction continues forever.
* If $l=1$ and $E_1$ has at least two leaves, then $A y z=E_1(y)^{[p]}z$. Maintain a pure tree of A with at least two leaves, followed by one extra operand z. If the tree has a second internal operand for the head A, the rewrite stays inside it. Otherwise the tree is $A B$, and the result $E_1(B)^{[p]}z$ restores the invariant. This proves divergence of $A A$ **on every operand**.

In both arguments one can first reduce the known numeral and the body of A, then follow the indicated head contractions. The second state on y supplies at least one operand to $A A$ and fails at weak head. This property persists because the next state must apply its predecessor to itself.

There is also a version that passes the dangerous function into the old state. Write $A_X y=X X(y y)$ and iterate $X'=X A_X$ from N. Put $A=A_N$, $Y=N A=A^{[s]}$. To evaluate $A u$ on an operand forces $u u$ on an operand, hence u on an operand. Thus $Y Y$ on an operand forces $A Y$ on an operand, which forces $Y Y$ on an operand again. Now $A_Y$ fails on every operand. So does $Y A_Y=A^{[s]} A_Y$, and subsequent updates inherit the failure.

## When the square hides behind a variable head

Take $X_0=N$ again. There are two updates

$$
X' y=y(X X y),\qquad X' y=y(X y)X .
$$

Every positive state sends any rigid-headed argument to a rigid head and is strict on its operand. Thus the state itself, or any positive composition power of it, cannot be a numeral. On a fresh f its head is f, whereas each $C_k f$ exposes a lambda. But in several programs a **numeral is supplied to the state**. Here are the demand arguments that cover those too. Use $Z=C_z$ with $z\ge4$.

**First update.** Let $A=X_1$, $P=N N=C_p$ and $U_r=A^{[r]}$. Since $A y=y(P y)$, every $A U_r=U_r U_{pr}$ demands $A U_{pr}$ for $r\ge1$. Consequently $A A$ has no weak head normal form. Furthermore $X_i X_i = X_i(X_{i-1} X_{i-1} X_i)$ demands the preceding square. Thus for $i\ge2$,

$$X_i Z= Z(X_{i-1} X_{i-1} Z)$$

fails on any further operand.

**Second update.** Put $A=X_1$, $B=X_2$ and $U_r=B^{[r]}$. Then

$$
A U_r=U_r U_{sr} N,\qquad
B U_r=U_r(A U_r) A .
$$

The first demands $B U_{sr}$ and the second demands $A U_r$. Therefore every $A U_r$ diverges at weak head. In particular $A B=B(N B)N$ demands $A U_s$ by expanding $B U_s$.

Now use $X_{i+1} Z=(X_i Z)^{[z]} X_i$. The first two values $X_0 Z$ and $X_1 Z$ are positive numerals. Thus $X_2 Z$ is a positive composition power of A. Consequently $X_3 Z$ demands $A B$. All subsequent values demand their predecessor on Z.

## Constant functions that hide a duplicator

Write $D_r x=x\,x\cdots x$ with r copies associated to the left, $r\ge2$, and $U=K D_r$. A positive numeral fixes U. We have $U U=D_r$. When $r=2$, $D_r U=D_r$ and $D_r D_r$ loops. When $r\ge3$, $D_r U$ reduces to itself with $r-3$ more operands. These identities cover three infinite families.

* $X'=X X U$ from N first gives U and then $D_r U$. Thus the third state at latest diverges at weak head, and the next state demands its predecessor.
* $X'=X U X$ from N first gives $D_r$ and then $D_r U D_r$, diverging at weak head.
* $X'=C_q(X U)$ from $K N$ for any $q\ge4$ first gives a numeral, then U, then $C_q D_r$. The fourth state is $C_q(D_r^{[q]}U)$. The inner power diverges by the preceding calculation and strictness of $D_r$. Thus the fourth state fails on every operand, which is enough for the property to persist.

Three related rules use short direct computations.

1. With $V a b=a a$, iterate $X'=X X V$ from identity I. The first state is V. Next $V V V=V V$ and $V V=K(V V)$. Every later state still reduces to $V V$, so its unused binder rules out a positive numeral.
2. With X initially N, use $X'=X X S$ for an operator S passing the layer test above. The first state is $P_p$ and the second is $P_p P_p S$. The checker requires the sufficient inequality $4e>t$ using the lower bound for e. The layer calculation proves weak-head divergence at the second step, and every next step demands that result.
3. An update that exposes an unused first binder cannot return a positive numeral. In particular the constant update $\lambda a b c.c$ always returns zero from the first step, even starting at a divergent seed.

## Composition of proof rules

The recursion in [reject34.py](../reject34.py) operates on a body with the input variable free. It may take forward β steps or use the following tags. Confluence allows reasoning from a forward reduct when showing absence of positive numeral answers.

* **Head** means failure at weak head. **Delay** means failure at weak head after any single operand. Either on an operand gives Head. A positive numeral acting on either yields Delay. Every layer operator and every positive power of it sends Head to Head.
* **Rigid** means one of the two states with a variable head above. A positive numeral on such a state yields a rigid-preserving power, which can be repeated again. Only the original state may use the stronger conclusion about supplying Z. **Padded** means an exposed unused first binder.
* A literal numeral tree on the left of an application to an update can give a counted loop. Nested positive powers multiply the iteration count. The checker uses only that this count is at least four. When the update is $x\mapsto x x$, if its first square has Head or Delay, its second square has Head, as do all later ones.
* The remaining intermediate values are numeral trees and layer operators or their powers. They never suffice on their own to return a verdict. Exhausting the recursion or search budget with no proof also gives no verdict.

Head and Delay exclude all numerical answers. The rigid tags exclude them by the fresh variable test. Padded excludes positive answers. The returned string identifies the successful proof rule, with no claim that all uses of that rule establish divergence.

## Replay

From the repository root run `python3 screen34.py` first if regenerating the input. The following is a finite cross-check, separate from the inductions.

```python
from collections import Counter
import csv
from blc import parse
from negative42 import observe
from reject34 import reject34

rules, checks = Counter(), Counter()
with open('results/partial34/screen.csv') as rows:
    for row in csv.DictReader(rows):
        f = parse(row['program'])
        if rule := reject34(f):
            rules[rule] += 1
            for n in range(4,8):
                out = observe(f, n, 2048)
                checks[out] += 1
                assert not (type(out) == int and out > 0)

print(sum(rules.values()), checks)
```

There were 201 proofs. In the 804 observations the independent reader returned 166 head loops, 157 wrong shapes, four literal zeros and 477 budget stops. These stops have no evidential weight. In the group of 40 from the introduction the layer descent rule covers 16 programs, the two pure tree tests cover 11, and the two hidden squares behind a variable head cover four. The remaining nine use the other rules above. This is coverage in a fixed search order, without any minimality claim.
