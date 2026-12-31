# 632. Swapping the two arguments of Cascade

~~~text
37.17237989  0001011000011000000101100110111011010
             λm.m (λx.x (λb c.c (c x) b)) m
~~~

Supply $M=C_n=\lambda f u.f^{[n]}u$ at no cost. Brackets mean iteration and $[f]_r=\lambda u.f^{[r]}u$. Use full normal-order β reduction including under binders without η, scoring only a literal numeral up to renaming. Take the largest index earned so far, starting at $-1$.

**Result.** In the third update the program exposes a nested sequence of calculations $W_j^{[2]}M$ with $j$ as large as $2n^{n^2}-2$. We prove that **every finite iteration of $W_2$** on M normalizes, for every $n\ge2$. The proof gives an application algorithm for three infinite families of arguments, with unbounded waiting powers of the input parity. The [automatic part](../mixed632.py) finds and checks 463 set inclusions.

This is a theorem about an internal calculation. [The next proof](632b-even.md) reaches $W_4$ on even inputs. Whether this program beats [Cascade](628b-depth.md) is open. In particular there is no verified three-update numerical return. A preliminary simulation suggested one, but it gave a constructor the behavior of that constructor with one argument already supplied. It also replaced large heights by representatives without a proof that the countdown had finished. Neither shortcut is used here.

## What moved?

Write $D_x b c=c(c x)b$. The update takes x to $x D_x$. The change from Cascade is visible already on an arbitrary incoming numeral.

| | Inner body | Result on $c=C_t$ |
|---|---|---|
| Cascade | $c(c b)x$ | $b^{[t^2]}x$ |
| 17237989 | $c(c x)b$ | $x^{[t^2]}b$ |

In the new program the captured **state** is repeated. Write

$$ A=D_M,\quad U=[A]_n,\quad B=D_U,\quad E_i=A^{[i]}B,\quad W_j=B^{[j]}M,\quad Q(y)=y(y M). $$

The first two updates give U and $E=E_n$. The expressions $B$ and $W_1=B M$ have different arities. In particular $B y$ builds a new abstraction and $W_1 y=y(y U)M$ evaluates a product.

### Descent from the actual source

Let $r=n^{n^2}$. Direct β reduction gives

$$
(A a)M=[a]_r,\qquad
Q(A a)=(a^{[2r]}M)a,\qquad
(B a)M=A^{[n^3]}a .
$$

Write $s\leadsto t$ when a forward reduct of s contains t. For $n\ge3$ we have

$$
E D_E=E_{n-1}(E_{n-1} E)(D_E M)
\leadsto Q(E)
\leadsto Q(E_1)=W_{2r} B .
$$

Indeed $E_{n-1} E=Q(E) E_{n-2}$ and two of the innermost copies in $Q(A a)$ already expose $Q(a)$. Now

$$ W_{2r} B=W_{2r-1}(W_{2r-1} U)(B U). $$

For $j\ge1$ the term $W_{j+1} U=U(U U)W_j$ exposes $Q(W_j)$ because $U(U U)=A^{[2n]}U$. To descend one more level put $T=A^{[n^3]}W_{j-1}$. Then

$$ Q(W_j)=W_j T=T(T U)W_{j-1} . $$

Here $T U=(A^{[2n]}M)(A^{[n^3-1]}W_{j-1})$. This exposes $Q(A^{[n^3-1]}W_{j-1})$ and hence $Q(W_{j-1})$. This proves the claimed chain. Every subsequent update retains its predecessor. These are occurrences in reducts, without a claim about the order in which a particular evaluator visits them.

## The application language

Keep n fixed. Use N for numerals of index at least two with the parity of n, and P for $[A]_q$ with $q\ge2$ of that parity. Also use

$$ Y_i=A^{[i]}M,\qquad V_i=A^{[i]}U,\qquad W=W_1,\qquad L_i=A^{[i]}W\qquad (i>0). $$

Allow W and these three families bare or raised to a composition count at least two of the same parity as n. Write $X^+$ for a power of X with such a count. All counts generated below have the required parity and size by multiplication and exponentiation. The bottom of V is **the fixed U**. A P produced during evaluation may have a different count.

All these data have normal forms. For example $A a$ on a variable z gives the neutral term $z(z M)a$. Applying the next copy preserves the variable head and normalizing children. The same argument applies to W with U in place of M. For P, the body after the first binder is a positive A tower on a variable, which also normalizes.

**Product theorem.** Any datum other than P can act on any datum with a result in the language. We additionally allow P to act on the literal M and on W. The operator P on arbitrary powered data is deliberately excluded. It would build an A tower on a new kind of base.

## The pair lemma that makes the search work

Every positive A level obeys

$$ (A a)y=Q(y)a,\qquad (A a)C_t=[a]_{n^{t^2}},\qquad (A a)[A]_q=Y_{2q}a . $$

For a bare or powered argument, the first formula only needs the outcome after an **even** number of copies on M, because $Q([y]_p)=y^{[2p]}M$. Here are the pair laws for all $d\ge1$.

| y | $y^{[2d]} M$ |
|---|---|
| $Y_i$ with odd i | N |
| $Y_i$ with even i | $Y_{i-1}^+$ |
| $V_1$ | $Y_{2n-1}^+$ |
| $V_i$ with even i | N |
| $V_i$ with odd $i\ge3$ | $V_{i-1}^+$ |

**Propagation by two levels.** Suppose $R=A a$ sends a and every $a^+$ to N. On N it returns $a^+$, so it alternates on these two classes. Let $S=A R$. On N it returns $R^+$. Acting again on $R^+$ it uses $Q(R^+)=N$ and gives $R^+$ again. Thus for s equal to S or any $S^+$ we have $Q(s)=[R]_p$ with p of the given parity. Also $R S=Q(S)a=R^{[q]}a$ with q of the same parity. Therefore

$$ (A S)s=[R]_p S=R^{[p-1+q]}a\in N . $$

The exponent is odd. This is the original hypothesis two levels higher. The Y induction begins with $Y_1$, which preserves N. Here a is M and a waiting power of M is a numeral.

For V, the first level takes N to P. On a P it gives $Y_{2q}U=Y_{2n}Y_{2q-1}$, a power of $Y_{2n-1}$ by the Y law. On that power it returns to P since $Q(Y_{2n-1}^+)$ is numerical. Thus $Q(V_1)$ and $Q(V_1^+)$ are both powers of $R=Y_{2n-1}$. Now $R V_1=Q(V_1)Y_{2n-2}$. The same odd exponent $p-1+q$ as above shows that $V_2$ sends both $V_1$ and $V_1^+$ to N. This starts the two-level propagation. No finite cap on a power count was used.

## Discover a table by allowing more than one answer

A still simpler attempt keeps sets of possible results but treats the two applications in $Q(y)$ independently. It allows P as an outcome for a power of $V_1$, losing the information that the effective count is even. The pair lemma excludes that answer. The [test](../test_mixed632.py) reproduces the failure with the lemma disabled.

Use tags 0, 4 and 8 for N, P and W. In each tower keep height one, positive even height and odd height at least three, with offsets 1, 2 and 3 from its base tag. For instance the possible parents at positive even height have offsets one and three. Negative tags mean powers. There are 22 data tags, of which 21 have complete rows. Add a single entry for P acting on the fixed M.

Start every cell empty. Each rule adds all the indicated answers, taking unions over possible arguments. Repeat until there is no change.

1. Numeral on numeral gives a numeral. Numeral on another datum makes a power, flattening existing powers. The one special P entry produces $Y_q$.
2. On N and P use the A formulas above and the rules $W C_t=Y_{nt^2}$ and $W[A]_q=V_{2q}M=V_{2q-1}^+$. These follow from $W y=y(y U)M$.
3. For any remaining argument y, an A row with parent a uses $Q(y)a$. Take the pair lemma when available. Otherwise compute the set for $y(y M)$ using the current table. Reject if this set contains P. The W row uses $y(y U)M$, which can safely finish with the special P entry.
4. The row for a power must contain the single-step answers and be closed under one more step of the bare operator. This even allows extra counts in the estimate. Every actual intermediate count class is handled by the single-step rules, and only the permitted final counts can be used as powers in the pair lemma.

The resulting table contains 2,278 memberships across 463 cells. A separate pass checks that every cell is nonempty, every output is in the alphabet, and every rule maps into its proposed cell. It also checks the absence of P from each required pair. The table therefore applies to representatives with independent hidden counts and heights.

## Why a closed table suffices for termination

A set of possible answers alone would also be consistent with a computation that never returns. Order the **concrete** heights by

$$ N < Y_1 < Y_2 < \cdots < P < V_1 < V_2 < \cdots < W < L_1 < L_2 < \cdots . $$

Powers keep their base heights. This order is well founded. Prove the 463 table entries by induction on the highest height d present. At each stage require that every operator other than N and P gives an answer strictly below d. Also require membership in the checked output set.

* N acts by arithmetic. P on M gives a Y, below P. At a positive A level or W, first compute the action of the new highest operator on all lower arguments. The N and P columns either give lower data directly or call lower rows on lower data. For any other lower y the products for $Q(y)a$ or $y(y U)M$ are all lower. In the W row, U has height P below W. The pair test rules out an unlicensed P operator. In the W row a final P would be applied precisely to M. Subsequent copies of a power have lower arguments again.
* Now consider an argument y of the new top height. At height P only Y operators need checking besides N, and $Y_{2q}a$ uses only Y and numerical data. At other heights $Q(y)$ is available from the preceding step, since it is repeated top action from M. The pair lemma or the table gives its class. When the left operator is an A level, its parent is lower, so the final product is already known. When it is W, the top is at least W. Thus U is lower, and both top calls in $y(y U)$ are again on lower data. The final M is lower too. Remaining copies act on lower arguments as before.

This proves termination and the table bounds together. The separate product $P W=L_q$ follows directly. It can increase height and was excluded from the induction. In particular no circular assumption that an arbitrary application terminates was needed.

Finally $W_2 y=y(y U)W$. On N this gives $L_{nt^2}$. On P it gives $V_{2q}W$. For every other input both calls of y are in the table. If the last operator is P, its operand is precisely W, giving $L_q$. Otherwise the full product theorem applies. This proves closure under $W_2$, hence all its finite iterates on M.

### The next obstruction

[Follow-up for even inputs](632b-even.md) uses a smaller closed alphabet to get past this obstruction.

To extend the same proof to $A W_2$ we would need to control $W_2^{[2p]}M$. The result so far puts it inside the language. It does not exclude P. That exceptional answer could construct $A^{[q]} W_2$ instead of giving a lower datum. Determining the correlated even iterates of this new operator is a sharper question than trying to expand the entire third update.

~~~sh
python3 -B mixed632.py
python3 -B -m unittest test_mixed632
~~~

The tests check the argument swap and open β identities, failure without the pair law, and rejection of altered tables. The induction, connection to the source and interpretation of the table are handwritten. This certificate alone makes no change to the championship queue.
