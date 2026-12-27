# 286. Three unused binders and two infinite demand cycles

With the running maximum over successful answers, a program can win even if it diverges infinitely often. Two different negative theorems are useful. [`reject33.py`](../reject33.py) searches for both. Write $M=C_n=\lambda f x.f^{[n]}x$, $Kz=\lambda u.z$ with fresh $u$, and $L^{[r]}$ for composition. Application associates to the left. A success is a full β-normal form literally equal to a Church numeral up to renaming, with no η rule.

* `reject33` proves no successes from input eight onwards. The running maximum is bounded, irrespective of how many earlier successes there are.
* `witness33` proves failure of full normalization at one concrete input. This excludes the program as a **total** competitor. It says nothing about the size of its successful answers. The witness need not be the first failure.

These are mathematical arguments supported by executable searches. Exhaustion of any search limit means unknown.

## Three 33-bit programs

Each is $(\lambda u.u\,u)\,T$. The unused binder in each $K$ matters.

| BLC | $T\,t\,a$ | Conclusion for $T\,T\,M$ |
|---|---|---|
| `010001101000000101110011010001110` | $t(a\,a)(K t)$ | No numerical answer at any $n\ge1$ |
| `010001101000000101110011011000110` | $t(a\,t)(K a)$ | No weak head normal form at $n=6,9,12,\ldots$ |
| `010001101000000101011101011000110` | $t\,a\,t(K a)$ | No weak head normal form at $n=7,13,19,\ldots$ |

For the first program let $P=M\,M=C_{n^n}$ with $n\ge1$. Positive numerals preserve constants, since $C_r(K z)$ reduces to $K z$ for $r>0$. We get

$$T\,T\,M=T\,P(K T)=P\,T(K P).$$

Starting at $K P$, the action of $T$ cycles through $K^3P,K^2P,K P$. Indeed $T(K P)z=P(K^2P)=K^2P$ for fresh $z$, while $T(K^j P)z=K^{j-2}P$ for $j\ge2$. Here $K^j$ adds $j$ constant wrappers. Each of the three results has at least three leading lambdas, so none is a literal numeral.

## A demanded calculation

In either remaining row put $X_0=M$, $X_{i+1}=T X_i$ and abbreviate $A,B,C,D$ for $X_1,\ldots,X_4$. Direct reduction gives respectively

$$X_n(K^2 M),\qquad X_n(K T)(K M).$$

For example in the second row $T\,T\,M=T(M T)(K M)=(M T)M(K^2M)$. In the third $T\,T\,M=T\,M\,T(K M)=(M T)M(K T)(K M)$.

Write $u\succ v$ when convergence of $u$ to weak head normal form forces convergence of $v$ with **strictly fewer** weak head contractions. Operator positions are demanded. Every $X_i$ with $i>0$ demands its operand. At level one this follows from

$$
A z=(z M)^{[n]}(K z) \quad\text{or}\quad A z=z^{[n]}M(K z)
$$

for positive $n$. At the next level we have $X_i(z X_i)(K z)$ or $X_i z X_i(K z)$. The induction hypothesis forces $z$ in each case.

We may perform finite forward β reductions in any subterm before dropping outer demanded operations. They cannot increase remaining weak head length by the [residual argument](250-escape.md). Every strict arrow below spends at least one mandatory head contraction. A return to the same demanded expression is therefore impossible in a terminating calculation.

### The second row at multiples of three

$A$ sends $M\mapsto K M\mapsto K^2M\mapsto M$. This follows immediately by substituting the three arguments into $(z M)^{[n]}(K z)$. Also $A A=M$, hence $B A=A(A A)(K A)=M$ and $B B=A(B A)(K B)=M$. Since $A^{[n]}M=M$, we have $A(M A)=K(M A)$ and $B M=A^{[n]}$. Thus

$$
C B=B(B B)(K B)=A^{[n]}(K B)\succ A(K B)
\succ B^{[n]}(K^2 B)\succ B(K^2 B)\succ A(K B).
$$

For the return, $B(K^2B)=A(K B)(K^3B)$. Every outer copy of $A$ or $B$ demands its input.

Why does every larger height reach this loop? The first two levels of $X_n(K^2 M)$ demand $X_{n-2}M$. For $i=n-2\ge4$,

$$
X_i M\succ X_{i-1}(X_{i-1}^{[n]})\succ X_{i-1}^{[n]} X_{i-2}\succ X_{i-1} X_{i-2}.
$$

Now $X_j X_{j-1}$ demands $X_{j-1} X_{j-1}$, which demands $X_{j-1}X_{j-2}$ when $j>3$. Each pair of demands decreases the level until $C B$.

### The third row at one modulo six

Let $n\ge7$ be one modulo six. This time $X_{i+1} z=X_i z X_i(K z)$. The same three-cycle on $M,K M,K^2M$ holds for $A$. More generally

$$
A(K z)=z(K^2 z),\qquad A(K^j z)=K^{j-2}z\quad(j\ge2).
$$

The cycle we want is short.

$$
A(K D)\succ D(K^2 D)\succ C(K^2 D)
\succ B^{[n]}(K^3 D)\succ B(K D)\succ A(K D).
$$

The middle two arrows use $B(K^2D)=M$ and $B(K^3 D)=K D$. To reach the cycle, $X_n(K T)$ demands $X_5(K T)$, which by $D(K T)=C$ demands $C D$, then $B D$. As $A D=M$, we have $B D=A^{[n]}(K D)$, forcing $A(K D)$.

Here are the finite reductions behind those four facts. All powers below are iterated applications. The two periods that enter the calculation are three and two.

1. The first three rows below are computed from the preceding column. $B(K^2 M)=A^{[n]}(K^3 M)=K M$ by the three-cycle. Then $C(K M)=B^{[n]}(K^2 M)=K M$ by alternation. In particular $D^{[n]}M=K M$ and $A D=M$.

   | Argument | $A$ | $B$ | $C$ | $D$ |
   |---|---|---|---|---|
   | $M$ | $K M$ | $K M$ | $K M$ | $K M$ |
   | $K M$ | $K^2 M$ | $M$ | $K M$ | $K^2 M$ |
   | $K^2 M$ | $M$ | $K M$ | $K^3 M$ | $K M$ |

2. $A(K A)=A$, $A A=M$, so $B A=A^{[n]}(K A)=K^2 M$ and $C A=M$. Also $B(K A)=K^2 A$, $C(K A)=A$. Now $D A=C^{[n]}(K A)=K M$, giving $B(K^2 D)=D A(K^3 D)=M$.

3. $B(K^2 C)=C A(K^3 C)=K^3 C$, whence $C(K^2 C)=K C$. Consequently $A,B,C$ each fix $K C$. For fresh $z$ we have $T(K^2 T)z(K^2 T)=z(K z)(K^3 T)$. Starting with $A(K T)=T(K^2 T)$ gives $B(K T)=K T$, $C(K T)=T(K^2 T)$ and $D(K T)=C$.

4. $A B=B^{[n]}M(K B)=M$. Also $A(K B)=B(K^2 B)=B A(K^3 B)=K M$. Thus $B(K B)=K^2 B$ and $B B=A^{[n]}(K B)=K M$. Then $C B=K B$, $D B=K^2 B$. Finally $B(K^4 D)=D$, so $C(K^4 D)=D B(K^5 D)=K B$. Hence $B(K^3 D)=D(K^4 D)=B(K^5 D)=K D$.

## How the automatic search found the two cycles

`Powers` recognizes the two source templates and tries concrete $n=2,\ldots,9$. The infinite progressions above are additional handwritten results. A table key is a pair of finite expressions. The expressions are $M,T,K z,T z$ and a positive composition power $\lambda u.z^{[p]}u$. Treat $K z$ as an explicit constant abstraction and $T z$ as an unapplied level. A completed entry reduces its application to another expression. Positive powers of a constant fix that constant as a function. Applying $M$ to a composition power multiplies the count by $n$. These rules are forward β reductions, including under lambdas.

Depth-first search memoizes only completed entries. Revisiting a pending entry proposes a loop. The unwinding pass must justify every demand back to the root, using [the safeguards of note 270](270-power-demand.md). In a counted power a pending inner call is compulsory only when no outer copies remain or the base is a positive level $X_i$. In the second row $z\,t$ in $t(z\,t)(K z)$ is compulsory when $t=X_i$ with $i>0$, or when $t=M$ because the iterator has its seed and $n>0$. Other pending arguments abort the attempt. The third row needs only operator demands. Thus an eager auxiliary computation can never certify a loop merely by wandering into a discarded operand.

At six and seven respectively the search completed 28 and 155 table entries before finding a cycle with three and five edges. These are counts for this search order, with no claim of minimality.

## Regular input flow over an entire tail

The other tests apply to arbitrary closed programs $F$. For a lower bound $m$, `flow` compiles $F\,M\,f\,x$ with fresh rigid letters $f,x$ and uses a grammar in place of the input.

$$
M=\lambda g z.g^{[m]}G,\qquad G\to z\mid g\,G.
$$

This finite graph generates all $C_n$ for $n\ge m$. The analysis can choose different expansions of $G$ at different uses. Overestimating what could succeed is safe when proving absence.

Each expression site has a syntax node, an environment of addresses, and a call history truncated to $k$ entries. Each possible lambda value contains its node and captured environment. Two rigid values record bare $f$ and a complete word $f^{[r]}x$. Start by demanding the root and close these local rules.

* A lambda returns its closure. The letters return their indicated values. A grammar choice includes both alternatives.
* Demand the operator of an application. For every possible lambda, demand its body with the argument address prepended to the captured environment. Include all body results. The new history prepends this call site. A variable operand forwards its address. Otherwise use the receiving lambda and the new history, optionally inserting the leading history element of each captured and caller address after the call site before truncation.
* Store the operand as a delayed computation at this address. A variable requests its address and includes its results. For every requested address activate every associated operand, past and future, and include its results at the address.
* Bare $f$ as operator demands its argument and returns a word if that argument can return a word. A word as operator cannot give a word. Malformed neutral terms need no value because no later application can turn them into a lambda, bare $f$, or a word.

For fixed $k$ there are only finitely many addresses and lexical depths. The checker verifies all local inclusions after saturation. To see sufficiency, map each actual argument thunk to the address chosen at its call. Induct on a finite successful return derivation for a lambda, bare $f$, or a complete word. A demanded variable includes its operand derivation by the request rule. A β step has the needed closure by induction on its operator and then includes the body's derivation. A neutral word has either zero letters or a shorter word as operand. Unused thunks need no return derivation. This proves inclusion of every successful result of the specified forms.

If $F M$ normalizes to a Church numeral, $F M f x$ must produce a word. The converse fails without η, so only absence is used. Even better, the closed prefix $F M$ is demanded as an operator. If it has no possible lambda it cannot reach weak head normal form. The schedule tries several $m\le4$ and $k\le3$, then tests [recursive argument demands](100-demands.md) with `dag38` mode 8 at caps four and eight. Both parity classes at the same cap must certify divergence.

## Failure on just one input

After the two template searches, `witness33` tests inputs zero through six. The [interned graph](224-relay.md) records a loop when weak head evaluation revisits a pending call. Full readback opens a leading lambda on an inert variable and recursively reads every operand of a neutral spine. All already opened rigid names can share one inert value. They are never substituted and no evaluation rule tests equality of names. The quotient preserves the existence of a finite readback, though it loses the actual normal form. A repeated pending readback would require a strictly smaller derivation of itself.

For unresolved inputs the search tries [head flow](154-origin.md) on the application and its forward simplification, then [stack pumping](50-stack.md), then `no_normal`, adapted from [Lambweh's full normalization analysis](https://github.com/rain-1/lambweh/blob/master/nf_flow.py). This last flow uses lambda closures and one abstract **normalizable neutral** value. A neutral application returns the neutral value only after its operand can normalize. A lambda application transfers the operand's possible results to its address and includes body results. A separate readback request marks a neutral result as normalizable, or requests the body of a lambda on a fresh inert address and waits for that body's normalization. No readback of a discarded operand is required.

The checker verifies every local closure condition, starting with a readback request at the root. Induct jointly on finite returns of closures, normalized neutral spines, and full readbacks. In the neutral application case each operand must normalize because the rigid head can never erase it. In the lambda case readback under a fresh binder exactly supplies the required premise. Thus a normal form forces a mark at the root. Its absence is a proof of failure even when a first lambda is easy to expose.

## Reproduction

Run from the repository root. The last six programs needed full readback flow in this schedule.

```sh
python3 - <<'PY'
from blc import parse
from reject33 import THREAD, DOUBLE, reject33, tower_cycle, witness33
assert reject33(parse('010001101000000101110011010001110')) == 'binder-cycle'
for source, expected in [(THREAD, (6, 28, 3)), (DOUBLE, (7, 155, 5))]:
    n, cells, loop = tower_cycle(parse(source))
    assert (n, cells, len(loop) - 1) == expected
    assert witness33(parse(source)) == (n, 'power-cycle')
for source, n in [
    ('000110010001101000011001011011010', 1),
    ('000100011010000111001011101000110', 2),
    ('000100011001110100001110011000110', 2),
    ('000100011100110100001011101000110', 2),
    ('000100010111010100001110011000110', 2),
    ('000100011100110011101000011000110', 2),
]:
    k, rule = witness33(parse(source))
    assert k == n and rule.startswith('nf-flow-')
PY
```
