# A counter inside the application stack

[Row 122](../results/42/frontier.csv), rank 384513541, is `000101100001010111000011010000011100011010`. It returns the input unchanged. The proof uses a clock running **up** a stack of unused binders. Row 136, `000101100110000101011100000011110110101010`, runs **down** the same stack. At the end of each cycle it has taken another self-power. Counting wrapper depth and counting iterations turn out to be the same calculation in opposite directions.

We apply the closed program to $M=C_n=\lambda f z.f^{[n]}z$ for every natural n, starting at zero. Use full β-normalization up to α-renaming, without η. Write $K a b=a$, $I a=a$, $D a=a a$, $R a b=b a$. Brackets denote composition powers. In the following tail arguments $n\ge2$ and X denotes a literal numeral of index at least n. All displayed equalities are β-equivalences. Reaching a numeral up to such equality proves existence of its normal form by confluence. The [prover](../flow42.py) requires separate direct checks for 0 and 1 before accepting a universal result.

## Counters going opposite ways

For $m\ge2$, consider
$$
U(a)=D^{[m]}(K(K a))(K a).
$$
Start at X. If $a=K^{[j]}X$ and $0\le j\le m-2$, the m applications of D remove the first $j+2$ wrappers and take self-powers on the remaining numeral. That numeral preserves the constant $K a$ by positive repetition, so $U(a)=K a$. At $j=m-1$ a single wrapper remains after the m steps. Applying it to $K a$ returns X. The **entire cycle of m steps** therefore returns X exactly. Row 122 uses $m=n$ and n steps. At 0 and 1 direct reduction gives the input too.

For the other direction take
$$
H_a b c=a b,\qquad V(a)=H_a^{[m]}(w(a))\,v(a).
$$
Require $w(X)$ to be a numeral of index at least n whenever X is. On input X the first application gives $K(X\,w(X))$. Every subsequent application adds one K since X preserves a constant, **including all its existing wrappers**. The final operand removes one K. Thus $V(X)=K^{[m-1]}(X\,w(X))$. Conversely, at $a=K Y$ the first application already gives $K Y$ regardless of $w(a)$, and each further application does the same. The final operand removes one wrapper. Neither $w(K Y)$ nor $v(a)$ needs any termination assumption here. After m steps we have gone from X to $X\,w(X)$.

In both directions a multiple of m steps finishes at a numeral. The checker verifies a repeated clock is independent of the current state and divides the outer count. In row 136, $m=n$, $w(a)=v(a)=a$ and the outer count is $n^2$. The answer has index $F^{[n]}(n)$ for $F(x)=x^x$. Direct reduction handles the two small inputs.

## Why waiting for the argument helps

Suppose
$$
H a b=a(g b)\,W(b)
$$
where W is a list of separate arguments, all independent of a. A power of H applied to A is stored with its code, count k and seed A. Only upon seeing the operand b does the machine unwind it to
$$
A(g^{[k]}b)\, W(g^{[k-1]}b)\,\cdots\, W(b).
$$
Induction on k proves the expansion. If g is identity, all the suffix words agree. If g is K, the prover may also use that shortcut when W is independent of b, or a stack argument below when W varies. This is the `transport` tag. A separate `hide` tag recognizes $H a b c=a b\,u(b,c)$ when a is absent from u. If $A b=K z$, then $H A b=K z$ too. By induction no amount of such wrapping changes the constant at this b.

For example, row 101 takes $g=K$, empty W, $A=D^{[n]}$ and $b=C_0$. Each D removes one of the n wrappers. In row 102 take $g=I$, $W(b)=[b]$, $A=K^{[n]}$. The n copies instead consume all n wrappers at the end. Both return $C_0$.

### A bound for the whole staircase

Choose one bottom class, either all literal numerals of index at least n or the singleton I. A stack is a bottom under j copies of K. Application on stacks has depth
$$
i\star j=\begin{cases}i-1&i>0,\\j&i=0.\end{cases}
$$
In the second line the bottom on the left preserves a constant or acts on another bottom. Consequently application trees over stacks of depth at most j stay in that interval.

Take $g=K$ and a **nonempty** W whose operands are application trees over b and fixed bottoms of this same class. At input depth j the initial argument has depth $j+k$ and each successive group is bounded by $j+k-1,\ldots,j$. If the seed sends every stack to one of at most the same depth, the entire transformation inherits this property. Indeed an incoming depth at most $s+1$ followed by a group bounded by s finishes at depth at most s. It is crucial that every group has an operand.

The checker admits identity, a matching bottom, K of a matching bottom, any composition power of D and previously certified transformations as depth-preserving seeds. There are three extensions.

* For the identity bottom a positive numeral seed preserves every such stack too.
* With seed $K(K I)$ the first argument leaves $K I$. Two copies of the next stack then give that stack itself, so the bound is restored if the first two operands in W are b.
* The seed can be a power of another constructor J of the same kind, of length $m\ge k$. Take the first actual suffix argument u of depth $p\le j+k-1$. The initial call is $J^{[m]}(K^{[k]}b)\,u$. Its inner unwinding starts at depth $j+k-1$ after the first operand. The m subsequent groups are bounded by $p+m-1,\ldots,p$. More generally a starting depth d followed by those groups finishes at depth at most $\max(p,d-m)$, by the same step estimate. Thus we return at depth at most $j+k-1$. The remaining outer groups complete the descent. This proves a family of self-applications including rows 175, 182 and 188.

At depth zero this is an exact bottom test. A resulting I can be used in a larger expression. I alone would fail literal numericality.

### A stack with an unknown exact depth

Let $G a=a K a$. Starting at $X=C_m$ the first step yields $K^{[m]}X$. At depth one we get $X(K X)=K X$. At depth at least two the first two operands remove two wrappers. All iterates therefore have the same bottom and depth at most m. The checker can forget the exact depth. One application of a map $z\mapsto z\,T(z)$ consumes a wrapper whenever there is one, even if the ignored argument is complicated. If the map also preserves numerical bottoms, a count at least m suffices. If the first step instead **produces** a stack bounded by the count, the remaining steps leave depth at most one. A final numeral finishes the job. Row 41 uses the first argument, 203 the second. For an exact stack of depth k and exactly k pops we return its actual payload without any bottom requirement. Row 109 makes such a stack on the first step and gets the very last pop from a separate operand.

## Observing one input of a growing function

In rows 146, 147 and 155 the constructor has the form $H a b=b^{[r]}(K(a I))$ for some fixed positive r. Test the seed only at I and require $A I=I$. Then $(H^{[k]}A)I=K^{[k]}I$. In fact the finished map is $b\mapsto b^{[r]}(K^{[k]}I)$ by substitution. On a positive numeral it yields $K^{[k]}I$. On a constant stack of positive depth it removes one wrapper. Hence applying **k copies of the finished map** from a numeral leaves $K I$.

The companion test in row 93 has $H a b=C_k b a$. At I one level disappears. Applying $H^{[k]}A$ to $b=\lambda z.z I$ executes k pops from $H^{[k-1]}A$ and gives $A I$. In both forms, a mere lower bound on the number of copies would be insufficient.

## Removing a function, one copy at a time

Rows 117–119 use an unused binder to preserve a changing residual function. Take initial state $C_m$.

* For $G a=K(a R\,I\cdots I)$ with s positive copies of I, the first update leaves $K(R^{[\max(m-s+1,0)]}I)$. Every later update removes s more reversals, saturating at I. This follows from $(R X) I=X$. **When s is one this would require m+1 updates.** The checker therefore requires at least two copies, so m updates suffice.
* For $G a=K(\lambda c.a D(K c))$ the first payload is $D^{[m-1]}$ because $D(K c)=c$. Whenever the old argument is a constant with payload $D^{[j]}$ and $j\ge1$, the new payload is $D^{[j-1]}$.
* For $G a=K(\lambda c.a K c c)$ the first payload is $K^{[m-1]}$. An old constant with payload $K^{[j]}$ similarly yields $K^{[j-1]}$ for $j\ge1$.

The last two rules require exactly m updates. All three end at $K I$. A positive outer numeral acting on the constant constructor result preserves it.

## Execution and limitations

The evaluator uses closure environments retaining just the live bindings. A result always represents terms with a lambda head. Thus an expansion $\lambda b.Y b$ when b is absent from a computed Y is justified by unfolding its lambda head with β. No η rule is used. Literal $C_1$ is tracked separately from I. On any represented value it acts like I. The [matched reversal calculation](231-cancel.md) also recognizes one source of literal $C_1$.

Numeral action on another positive numeral is exponentiation. Acting on a map forms a power, and successive powers multiply counts. Exact counters are products of $n$ and $n^n$, with a separate unit for one wrapper. Multiset inclusion proves divisibility. Matching each factor to an equal or larger one proves a sufficient inequality. An unknown counter is at least n and is never assumed equal to another unknown. When repeated applications produce the same abstract value, that set of terms is invariant under the update. A widening to all numerals of index at least n requires a separate application at that entire class. The test can take two initial steps because every such power count is at least two.

The alternative negative test at three can unroll small exact powers. A returned I, or at least three head lambdas, rules out all numerals. In 44-bit row 742 the operator $H a b=a(K b)$ is iterated q times and then applied to I and I. The result is $K^{[q]}I$, with $q>1$ at three. The witness need not be minimal.

On the [previous open lists](https://github.com/rain-1/church-growth/blob/6be61a1/results/strict42.csv) this pass gave 35, 37 and 100 decisions at 42, 43 and 44 bits, including the one rejection at 44. There were also 66 agreements on previously decided rows and no conflict. Rules overlap other new methods. On 42 bits the graph evaluator gave 156 literal answers among the 175 tests at inputs zero through four, with the remaining 19 exhausting the budget. These observations are checks, separate from the inductions. Run `python3 -m unittest test_flow42`. This search has explicit resource limits. A refusal gives no classification. The proofs are handwritten.
