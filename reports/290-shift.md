# 290. Three ways to move a captured argument

For full β-normalization without η, take a Church input $M=C_n=\lambda f x.f^{[n]}x$. A numerical success must give a literal $C_k$. Only the program length is charged. The score is the largest successful k so far, starting at $-1$.

Three 33-bit programs differ only in the new closure. In each row start at $X_0=M$, take $X_{i+1}=X_i T_{X_i}$ and return $X_n$.

| Case | BLC | $T_A b c$ | Conclusion |
|---|---|---|---|
| 130 | 000101100001100000011100110111010 | $b(c A)$ | Every numerical answer on a tail is below $F_{\omega\cdot r}(n)$ for some fixed finite r |
| 133 | 000101100001100000011110011011010 | $A(c b)$ | No numerical answer at any positive input |
| 137 | 000101100001100000010111101011010 | $A\,c\,b$ | No numerical answer at any input from two |

Consequently all three records lose eventually to the [33-bit reset](278-reset.md), which exceeds $F_{\omega^2+\omega}$ even across the gaps. A finite prefix contributes just one constant. These are conditional bounds. They need no claim about full normalization on unsuccessful inputs.

## 130. Name the little function hiding in the operand

Use the marked words and composition letters of [note 285](285-word-budget.md) for $n\ge2$. Given the current word A of height d, first make the appender $P_A=\lambda y.y A$. It has height at most $d+1$ since the static right operand has lower height. Now write
$$
T_A=\lambda b c.b(P_A c).
$$
This is a single composition letter at height at most $d+2$. Its action on b concatenates the appender and b in execution order. The equation uses one β contraction. The static word was originally hidden in the operand $c A$.

The seed M is a word at height zero. The step constructs the two letters and applies the old word to the new composition letter. By the application lemma, the new state is a word of height at most $d+2$. All state passed between iterations is data, independent of how large the words become. One counted loop of length n therefore suffices, followed by the word readout. By note 285 this yields the claimed bound. In particular no assumption that A itself is numerical was needed. The same proof allows any lower static word in the appender, and any fixed sequence of copies of b and such appenders inside the composition letter.

## 133. An obstruction stable under arbitrary extra operands

Work at any $n\ge1$. Treat M and each $T_A$ as atomic combinators with the following two-argument rules, where A is one of the closed states already constructed.
$$
M\,u\,v\longrightarrow u^{[n]}v,\qquad
T_A\,u\,v\longrightarrow A(v u).
$$
At the head of an application these are pairs of ordinary head β contractions. With just one supplied operand an atom exposes a lambda. No reduction under the lambda is needed.

Take fresh f and x. Generate the following syntax, with application binary and M on its own **excluded**.
$$
L ::= f\mid T_A\mid M\,L\mid L\,L .
$$
Here $A=M$ or A is a closed member of L. Thus $X_1=M T_M$ and every later $X_i$ is a closed member. Delete the pure chains $M^{[j]}f$ for every $j\ge0$ to obtain a subclass I. Every term of the form $L\,L$ belongs to I because its left child cannot be bare M.

**Invariant.** A term in I applied to any y cannot reach the bare head x or the head f with exactly one operand. There is no restriction on y, not even termination.

First consider a head contraction internal to the I part. In either two-argument rule the operands u and v belong to L. The first result has the form $L\,L$ because $n\ge1$. In the second, $v u$ belongs to I so $A(v u)$ belongs to I too, even when $A=M$. Further operands internal to the original I part preserve membership.

When the next head step would use y, the possibilities are exhausted as follows.

* If the I part is $M u$, then $u\in I$ by deletion of the pure chains. The new whole term is $u(u^{[n-1]}y)$, again an I term applied to an arbitrary operand.
* For $T_A u$ the result is $A(y u)$. When $A=M$ it exposes a lambda. Otherwise A is a closed member of I and the invariant repeats.
* A bare $T_A$ with y exposes a lambda. A head f in the I part already has at least one operand, so y brings the total to at least two. No x can head the I part.

Thus finite head evaluation cannot give either required head. If it runs forever, there is no normal form. Yet a numeral on f and x would give either x or $f(f^{[k-1]}x)$ for positive k, with exactly those head shapes. Since $X_n f$ belongs to I, use $y=x$ to finish. The argument works with any positive iteration count from M, independently of n.

## 137. A necessary condition for a word to survive a swap

The new rule is $T_A\,u\,v\longrightarrow A\,v\,u$. A is exactly M or some $X_i$ at $i\ge1$. In particular A is **never** a bare swap atom. At zero steps the seed is M, and every positive state is syntactically an application.

Assume $n\ge2$ and include the second fresh name x in the grammar.
$$L ::= f\mid x\mid T_A\mid M\,L\mid L\,L,\qquad P ::= f\mid M\,P.$$
As before, M alone is excluded from L. Write W for terms reducing to $f^{[k]}x$ for some $k\ge0$. Every binder in our combinators is used, even inside their captured states. A β step therefore cannot erase any free occurrence of x. A term in W has exactly one x, since reductions cannot create a fresh free variable either.

**Split lemma.** If $u,v\in L$ and $u\,v\in W$, exactly one of the following necessary alternatives holds.

1. The x is in v and $u\in P$.
2. The x is in u and $u=T_M z$ syntactically, with $z\in W$ and $v\in P$.

Induct on the number of head contractions to reach a variable head, grouping the two contractions of a fully supplied atom. A partial application of an atom cannot reach such a head. If u is f we are in the first case. A bare x in operator position cannot work.

Suppose first that a contraction is internal to u. Apply the lemma to the reduced pair. An internal head contraction cannot produce a member of P. Indeed $M\,a\,b$ produces $a^{[n]}b$, a product of two L terms. The swap gives $(A\,b)\,a$, also a product of two L terms. Further operands internal to u preserve this product form. Nor can that result be $T_M z$ with $z\in W$. The only way to expose that bare left child is $M\,T_M\,b$, with no further operands. Then $z=T_M^{[n-1]}b$ exposes a lambda because $n-1$ is positive. Thus neither alternative after the step could have arisen.

There remain two ways to consume v.

* With $u=M a$, the x cannot be in a, since the next step would duplicate it. Now $a\,(a^{[n-1]}v)$ succeeds. Its x is on the right, so $a\in P$ by induction. Hence $u\in P$.
* With $u=T_A a$, the new pair is $(A\,v)\,a$. If x were in v, induction would force $A\,v=T_M z$, impossible since A is never a bare swap. Thus x is in a and $A\,v\in P$. This forces $A=M$ and $v=M^{[j]} f$ for some j. The term $M\,v\,a$ reduces to $f^{[n^{j+1}]}a$, so a itself must reduce to a word. We have the second alternative.

Apply the lemma to $(X_n f)\,x$. The x is on the right, but $X_n f$ is a product of two L terms and cannot be in P. This excludes every numeral at once. A [separate divergence argument](291-swap.md) proves failure of full normalization at every input from four. The split lemma does not need that argument.

## Changing the two clocks independently

Allow the program $\lambda m.R\,S\,Q$, with $S\,A=A\,T_A$ and R,Q arbitrary application trees whose leaves are m. For inputs at least two both trees give positive numerals of index at least two by exponentiation. The state starts at the numeral Q and the iteration count comes from R. For 133 and 137 take M in the grammar to be the **seed** numeral, independent of how many iterations are requested. For 130 build both indices by a fixed arithmetic circuit before the counted loop. All three conclusions on the tail survive. The following recognizer checks the syntax. The growth estimate and the grammar inductions are hand proofs.

~~~python
from blc import parse
from blocks_bound import named
from symbolic import app, lam

def shift(program):
    def clock(t):
        return t == 0 or app(t) and clock(t[0]) and clock(t[1])

    if not (lam(program) and app(program[0]) and app(program[0][0])):
        return
    (count, step), seed = program[0]
    if clock(seed) and clock(count):
        return {
            named(r"\a.a (\b\c.b (c a))"): 130,
            named(r"\a.a (\b\c.a (c b))"): 133,
            named(r"\a.a (\b\c.a c b)"): 137,
        }.get(step)

for case, (bits, term) in zip((130, 133, 137), [
    ("000101100001100000011100110111010", r"\m.m (\a.a (\b\c.b (c a))) m"),
    ("000101100001100000011110011011010", r"\m.m (\a.a (\b\c.a (c b))) m"),
    ("000101100001100000010111101011010", r"\m.m (\a.a (\b\c.a c b)) m"),
]):
    assert len(bits) == 33 and parse(bits) == named(term)
    assert shift(parse(bits)) == case
assert shift(named(r"\m.(m m) (\a.a (\b\c.a c b)) (m (m m))")) == 137
assert shift(named(r"\m.m (\a.a (\b\c.c b a)) m")) is None
~~~
