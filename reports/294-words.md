# 294. A wrapper can be free in one dimension

The [earlier application algebras](285-word-budget.md) handled unused binders and sequences of arguments separately. At 34 bits we often need both within a single iteration. How expensive is the operation of putting an unused binder around an arbitrary function?

For the induction measuring **height**, the answer is zero. For the induction measuring **size**, the answer is one extra node. Keeping both measurements lets us prove an ordinal upper bound on an entire class of programs. There is also a triangular cancellation when an iterator applies itself to a modified copy of itself.

Use $M=C_n=\lambda f x.f^{[n]}x$, $I x=x$, $K u v=u$, $D x=x x$. The score through N is the largest index of a literal Church numeral returned by full β-normalization without η on inputs from zero through N, initially $-1$. [ceiling34.py](../ceiling34.py) proves the following conditional bound for a closed program P. For some fixed positive integer c depending on the proof, eventually

$$
P M\ \longrightarrow_\beta^*\ C_k\quad\Longrightarrow\quad k<F_{\omega+c}(n).
$$

It follows that the running score is eventually below the same increasing row, hence below $F_{\omega\cdot2}$ since $F_{\omega\cdot2}(n)=F_{\omega+n}(n)$. This uses [our hierarchy convention](167-landmarks.md). It gives no general assertion that P is total.

## Words that can forget their argument

Two examples among the new 34-bit programs are

```text
0001011000011000011001110000011010    λm.m (λa.a (λb.b (a K))) m
0001011000010110000001110001101010    λm.m (λa.a (λb c.b (K c)) a) m
```

In the first line the step builds an appender from the state and a constant-function constructor. In the second line an operator precomposes its argument with K.

A word value is $K^{[a]}w$ with $a\ge0$ and w a nonempty composition of letters. Call the value proper if $a=0$. Read a composition by executing the innermost letter first. The letters are

* $I$, any $C_p$ with $p\ge2$, and K, at height zero,
* $R_v x=x\,v$ and $B_v x=x\circ v$, at height $1+h(v)$, with v a previously built word value.

The height h is the maximum of the letter heights. The outer wrappers do not affect it. K as a letter and a wrapper applied to a particular value have different actions. We may use βη equivalence inside this representation, as explained in the readout below.

**Application lemma.** Let the operator have height i and its operand height j. The result has height at most $\max(i,j)$. For a proper operator the sharper bound is $\max(i-1,j)$.

Induct on the sorted pair of heights, largest entry first. A wrapped operator discards one wrapper, which proves the first assertion immediately. For a proper operator scan its letters, maintaining the sharper bound on the current value x.

1. I changes nothing. K produces a wrapped value of the same height as x. $C_p$ repeats a proper word p times by concatenation and fixes a wrapped value, since that value is a constant function.
2. $R_v$ invokes ordinary application of x to v. The height of v is less than i.
3. $B_v$ concatenates v followed by x when both are proper. A wrapped x ignores v and returns the same constant function. With proper x and $v=K u$, the composition is $K(x u)$, one application and a wrapper, again with $h(u)<i$.

Every recursive call in the scan therefore has one height strictly below i and the other at most $\max(i-1,j)$. If $i>j$, the new maximum is smaller than i. Otherwise the maximum either drops or stays at j with the second entry strictly below i. Thus the sorted pair decreases and the sharper bound is maintained. For $i=0$ no recursive call is needed.

This also gives ordinary composition of arbitrary values, with at most one application in the constant case. Giving each wrapper positive height would spoil the proof. A K early in the scan could raise the current maximum before a later $R_v$ consumes it.

## Recognizing functions and reading numbers

The path test recognizes $\lambda b.E$ by finding one occurrence of b. Along the path outwards it permits

* an application with a static word on the left,
* an application with a static word v on the right, equivalent to applying $R_v$,
* an unused binder, equivalent to applying K.

Each static expression must be independent of b, and is itself checked as a word. Together the instructions describe a composition. A body with no occurrence of b represents a wrapped value if its payload is a word. The additional form $\lambda b c.b(E(c))$ with no b in E and the same path test for c gives $B_{\lambda c.E(c)}$.

Run the closed syntax on a generic literal numeral N of index at least two. The other abstract values are W for word data, ordinary closures, counted repetitions and unknown. Two literal numerals exponentiate and two known word values use the application lemma. A literal numeral on a function can store a pending positive repetition of at least two copies. Such a repetition of a word is also a word by composition. Otherwise on a supplied operand try zero, one or two steps, then certify entry into W and preservation of W by a generic step. Any omitted count is implemented by a loop on **data**, using a fixed step. Unknown carries no certificate and may only help when ignored. The engine reuses completed judgments. Budget or recursion exhaustion yields no result.

To read a word that might represent a numerical answer, stop at a wrapped value or at height zero. Otherwise supply M. The height drops by the application lemma. At height zero an unwrapped word reduces up to βη to

$$\lambda b.K^{[a]}(A b)$$

where A is I or a numeral and $a\ge0$. This follows by scanning the letters. Before the first K, numeral composition multiplies indices. After the first K, numerals fix the current constant function and a K adds one more wrapper. A positive a leaves the second binder unused. A wrapped value ignores its first argument.

These unused arguments preclude βη equivalence to any $C_k$ with $k\ge2$. Such numerals are already βη normal. If the original β answer were $C_k$ with $k\ge2$, confluence and $C_k M=C_{n^k}$ would force a numerical readout at least k. The syntax engine may also supply up to three preliminary copies of M to reach W, by the same reasoning. Zero and one need only a constant upper bound. This proves conditional correctness without relaxing the scoring convention.

## Paying for the operations

Use expanded trees, unary integers and a running bound on size. At a fixed maximum height d, there are at most $(d+1)^2$ sorted pairs. For each pair, the scan executes at most one recursive application per original letter, plus elementary operations such as copying and concatenating a stored word a stored number of times. The wrapper count contributes to size, so a packed wrapper count never gives an uncharged iteration.

As in [note 285](285-word-budget.md), start above $F_5$ and charge a fixed number of successor steps per pair. Indeed, given a common increasing size bound p, one successor $x\mapsto p^{[x]}(x)$ pays for x calls. Two successors pay for any fixed multiple of x calls on a sufficiently late tail. This estimate is uniform over all pairs. The scan code, including copying and concatenation, is the same at each pair. Thus $F_{a(d+2)^2}$ suffices for application at maximum height d with a fixed constant a. Since $d\le x$ for input size x, $z=F_\omega(x)>a(x+2)^2$ eventually and $F_z(z)$ dominates that bound. Application therefore fits under $F_{\omega+1}$. Ordinary composition uses at most one such application.

Readout starts with a bound x on both word size and n. Use the same literal M of height zero each time. At each probe the current proper word loses at least one unit of height or we stop. A wrapper stops the test immediately, even if its payload has large height. No more than x probes are required. The height-zero scan pays for multiplying unary indices and recording the number of K letters by a bounded scan of the current representation. Thus a fixed number of additional successor steps covers the entire readout.

For completeness, consider each completed judgment of the syntax checker in order of completion. Restore the integer counts in numeral and repetition tags. A closure carries its fixed body and its actual captured entries. An unknown stands for an arbitrary term and requires no computation of its contents. A successful word conversion constructs the word by following the checked path and using earlier conversions for each static operand. A repetition of a word is either repetition by concatenation or a fixed constant, so its conversion is also bounded. Constructing closures or applying one to an argument uses a fixed expression in the earlier judgments. Memoization need not preserve concrete values, only the previously obtained recipes.

The only unbounded repetition in these syntax judgments is a counted loop on W. The symbolic step has already been checked on arbitrary W, including conversion of its result back into word data. It therefore uses a single earlier bound on every lap. The captures of the step do not change between laps. Let $p=F_{\omega+j}$ bound all earlier recipes, increasing j by a fixed amount if necessary to account for the finite preliminary computations. At input size x take the initial data, captures and count bounded by $p(x)$. One call of $F_{\omega+j+1}$ at $p(x)$ pays for at least $p(x)$ laps starting at that size. The entire cost in size thus fits below $F_{\omega+j+2}(x)$ eventually. In particular no new index j is chosen in response to a computed loop count. There are finitely many completed judgments, followed by the readout above. A final fixed increase absorbs the encoding of the initial program and the input in unary, giving the asserted $F_{\omega+c}$ bound.

## A triangular cancellation on powers of a function

Write $P_j b=K^{[j]} b$, so $P_0=I$ and $P_1=K$. Define

$$S x=x(x\circ K),\qquad S(K u)=u.$$

This step is the core of `0001000110100110000110000111000110`, which asks for $D(M S)$. A word invariant for the result of S on word inputs does not by itself control a power of S applied to another such power.

Fix $r\ge1$ and put $Y_j=S^{[r]}\circ P_j$. For an integer d let $E(d,j)$ mean $S^{[d]}Y_j$ if d is nonnegative, or $K^{[-d]}Y_j$ otherwise. We have, for $d>0$,

$$
E(d,j)=E(d+r-j-1,j+1).
$$

Indeed $S Y_j=Y_j Y_{j+1}=S^{[r]}(K^{[j]}Y_{j+1})$. Cancel pairs of S and K and include the remaining $d-1$ outer copies of S. Consequently starting at $(s,0)$ the signed count after j updates is

$$d_j=s+j(r-1)-j(j-1)/2.$$

For $s>0$ this first becomes nonpositive at some $j>r$. There $Y_j=P_{j-r}$ by cancellation, leaving only $K^{[-d_j]}P_{j-r}$. This proves termination for every positive pair of powers. In particular for $s=r$ the polynomial factors as $(j+1)(2r-j)/2$, so

$$D(S^{[r]})=P_r.$$

The exponential-looking self-application produces just r ignored arguments. The proof uses forward β steps under fresh binders, identifying $\lambda b.S b$ with the abstraction S by reducing its body.

Two more families use the same alphabet.

* Iterate $X\mapsto X S$ from a positive numeral $C_s$. The first two states are $S^{[s]}$ and $S^{[s]} S$. Use the calculation above with inner $r=1$. From then on the states are wrappers around projections or S. A wrapper disappears, $P_j S=K^{[j]}S$, and $S S=K$.
* Iterate S from D. The first state is I, since $S D=D(D\circ K)$ and $D\circ K=I$. Then $S P_j=K^{[j]}P_{j+1}$, and S removes wrappers.

No state after entry into the wrapper families can give a numeral of index at least two. Projections have unused arguments or are identity, and S has one binder followed by a variable head.

## The stack that absorbs all its own arguments

For `0001011000011000010111010001100010`, start at I and update $X'=X(\lambda b.X b(K b))$. Write $u[v]_j$ for j successive arguments v and $T_j b=b[K b]_j$. Then $X_j=T_j$ for every j.

In fact for $1\le i\le s$,

$$T_s(K^{[i]}T_s)=T_s[K^{[i+1]}T_s]_{s-i}=T_s.$$

The second equality follows by descending induction on i, starting with the empty stack. All $s-i$ arguments have the next, already settled depth. Thus $T_j T_{j+1}=T_{j+1}$, exactly the required update. Positive levels have only one leading binder.

## A final constant argument

For three rules let the starting value be I or a positive numeral, and the final argument $b=K C_z$ for $z\ge2$. The updates give

* $X' b=b(X b)$ returns $C_z$ after any positive number of updates.
* $X' b=X(b b)$ after t steps gives $X_0(D^{[t]} b)$. The first square is $C_z$ and every later square exponentiates a numeral.
* $X' b=X b b$ supplies t more copies of b after $X_0 b=b$. This alternates b and $C_z$.

The recognizer allows each iteration clock, numerical seed and z independently to be an application tree of M. This gives fixed arithmetic expressions and primitive recursive counts in all three rules.

## Reversals that stop at height one

Write $R x y=y x$, $Z_j=R^{[j]}R$. Then $Z_j R=Z_j$ for $j\ge1$. By direct cancellation $Z_j Z_j=Z_{j-1}Z_{j-1}=R R$.

For `0001011000011001100000011011000110` we iterate $X\mapsto X(X R)$ from $K C_s$. The first three states are $C_s$, $R^{[s^2]}$ and $Z_{2s^2}$. The fourth is $R R$ by the two identities above, and all later states are the same. The single leading binder before a variable head rules out a numeral.

For `0001010110000110000001101101000110` we iterate $X\mapsto X R$ from $C_s$. The first state is $R^{[s]}$, the second is $Z_s$ and this already stays fixed. Supplying the final $K C_z$ gives $C_z$. Here again the clocks can be independent numeral trees.

## Replay

Among the 38 open rows after the 33-bit methods ran at length 34, this procedure recognizes 13 by wrapped words and nine by the other rules, all on the original source. Its counts can overlap those of other procedures.

Run the following from the repository root. The unbounded inductions are mathematical. The check verifies the syntax and the proof labels, including refusals.

```python
from blc import parse
from ceiling34 import prove, words

for bits, label in [
    ('0001000110100110000110000111000110', 'triangular-square'),
    ('0001011000011001100000011011000110', 'reversal-feed'),
    ('0001011000011000010111010001100010', 'stack'),
    ('0001011000011000011001110000011010', 'wrapped-words'),
    ('0001011000010110000001110001101010', 'wrapped-words'),
    ('000101100001100000010110110111010', None),
]:
    assert prove(parse(bits)) == label
    assert not words(parse(bits), fuel=0)
```
