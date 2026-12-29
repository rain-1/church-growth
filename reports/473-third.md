# 473. Two kinds of powers and a hierarchy of continuations

**All eight rows 16–23 of the [57-bit list](../results/orders60.tsv) normalize. All eight score below w218.** Row 18 yields a normalization theorem for arbitrary trees of a family of operations. Row 22 turns a very large number into a recursion index, then iterates a second diagonal at another such number.

Use left association, full β-reduction without η and the unshared BLC bit length of the result. Write $C_n=\lambda f z.f^{[n]}z$ for positive n, $M=C_2$, $D=M M=_\beta C_4$. Brackets count iterations. Write $V^k$ for the composition $\lambda z.V^{[k]}z$ at $k\ge1$. When V is already a lambda, $V^1=_\beta V$ by contraction under the binder. Two rules used repeatedly are $C_n C_m=_\beta C_{m^n}$ and $C_n(V^k)=_\beta V^{nk}$. We count any binder that remains in a normal form.

All eight sources are $(\lambda x.x\,x)L$. Rows 16 and 17 use $L=\lambda x.x(T x)$, the others $L=\lambda x.x T x$. In each row $T=\lambda g f y.b$ with b below. The [checker](../third57.py) reads the literal bits and verifies every launch in the table by closed head contractions, counting from the very first redex. It checks each three-argument rule also on free variables.

| Row | Rule | b | Steps | Launch |
|---:|---:|---|---:|---|
| 16 | 0 | $y(f(g M))$ | 3 | $T L(T(T L))$ |
| 17 | 10 | $y(g(f M))$ | 3 | $T L(T(T L))$ |
| 18 | 3 | $y(f g)M$ | 49 | $(M^{[4]}T)\,M\,(M^{[3]}T)\,M\,M\,M$ |
| 19 | 5 | $y(f(M g))$ | 10 | $T(M T)(T(M(M T)))$ |
| 20 | 8 | $y(f M)g$ | 21 | $M D M D M T$ |
| 21 | 9 | $y f M g$ | 21 | $M M M M T$ |
| 22 | 13 | $y(g f)M$ | 105 | given below |
| 23 | 16 | $y(g M f)$ | 10 | $T(D T)(T M T)$ |

## Common scale for the upper bounds

Write $g(x)=x^2$, $e(x)=2^x$ and $a_1=2$, $a_{i+1}=e(a_i)$. Use the [block interpretation of w218](383-triple.md) on integers from two and increasing functions $u\ge g$,

$$
 (P u)(x)=u^{[2^x]}(2),\quad P=\Phi_0,\quad
 (\Phi_{i+1}u)(x)=(\Phi_i^{[x]}u)(2),\quad Q=\Phi_1,\quad h_j=Q^{[j]}g.
$$

By [466](466-ladder.md#why-a-59-bit-spine-still-falls-short), $P u\ge u^{[2]}$, $\Phi_{i+1}u\ge\Phi_i^{[2]}u$. In particular $h_{j+1}\ge h_j^{[4]}$. Even the index $(\Phi_{10}g)(2)$ is at least $h_{512}(2)$ by repeated doubling. The 61-bit w218 reaches $(\Phi_{a_{18}-1}g)(2)$ before its seven final exponentiations. So a bound $h_{512}(2)$ on a bit length here suffices.

Two useful budget estimates follow from these definitions. First $P u(x)\ge u^{[x]}(x)$ since $2^x-x$ calls from two reach x. Second, for $x\ge8$,

$$
 (Q^{[2]}u)(x)\ \ge\ (P^{[8(x+1)]}u)(x).
$$

Indeed $Q(Q u)\ge P(Q u)$. Before the last of the $2^x$ calls of $Q u$ the argument is at least $2^{x+1}$ since each call adds at least two. The last call therefore supplies at least $8(x+1)+1$ P transformations of u at two. Reserve the last P. Its four calls cover changing the input from two to x because the preceding $8(x+1)$ transformations already give a value exceeding x at two. These budgets apply to **upper bounds**, even when a smaller computation uses its own outputs as loop counts.

## Row 18. An unlimited stack of continuation stages

Here $P_0=M,\ P_{j+1}=T P_j$ (subscripts distinguish these terms from the bound P). Put $K(v)=\lambda y.y\,v\,M$. We have

$$
 P_{j+1}v\to^* K(v P_j),\qquad K(v)w\to w\,v\,M.
$$

The literal launch gives $P_{16}(T^8) M M M$, hence $M P_{23} M M M$ by the rule of T. In particular we need to square an operation with 23 levels of self-reference and then feed the result back to M.

**Theorem.** Every application tree with leaves among positive Church numerals, $P_j$ for arbitrary j and normal neutral terms normalizes. We can also use K and positive composition powers anywhere in the tree. A neutral term here has a variable at its head and any number of normal arguments. Variables may be free, and fresh binders avoid capture.

We describe values up to β-conversion. Every stage below has three properties. Application of two values gives a value at that stage, positive composition powers stay within the stage and every value has a normal form. Neutral terms are essential for reading back a function under a fresh binder.

1. Start with all positive numerals, all normal neutrals and all their positive composition powers. Keep a bare neutral separate from its first power since they can differ without η. Powering a numeral $C_m$ to exponent p produces $C_{m^p}$. A numeral applied to a power multiplies its exponent. A power of a neutral applied to a value wraps that value's normal form in a finite chain of neutral applications. These are normal, and such a power itself has a normal form by taking its argument to be a fresh variable.
2. A **K stage** adds all $K(v)^p$ for v old, $p\ge1$.
3. Close under arbitrarily many finite K stages (take their union). A **P stage** then adds all $P_{j+1}^p$ when we have reached $P_j$. Follow this with another closure under K stages. Repeat as often as needed.

To verify a new stage call its new generators A and their powers $A^p$. In a K stage $A w=w\,v\,M$ maps any old w to an old value. In a P stage $A w=K(w P_j)$ does so because the old stage is closed under K. Positive powers therefore also take old inputs to old outputs. This already proves readback for the new powers by using a fresh variable, reading back the old result and binding that variable.

When w is itself new, $w\,v$ or $w P_j$ in the two rules is old by the preceding paragraph. Thus the first call brings a new argument back to the old class and the remaining calls keep it there. Finally consider **old** operators on new w. Numerals multiply exponents. A neutral uses the new readback proved above. An old $K(v)$ gives $w\,v\,M$, old again. An old $P_{i+1}$ gives $K(w P_i)$ with old payload. The resulting K is available in the current stage, even when adding K itself. Iterate these rules for any old power, handling old inputs by the earlier result. This proves the three properties. Unions preserve them since every particular pair already occurs at a finite stage of the union.

### A cost bound on the stages

Measure a description by the maximum of 8, its numerical index or power exponent where present, its P subscript where present, and the node count of its neutral base where present. For $K(v)^p$ also include one plus the measure of v. The cost to be bounded is the output measure of one application or the number of nodes of a full normal form, given input measures at most x. De Bruijn shifts leave node counts unchanged.

The initial stage has bound $h_1(x)$ since the formulas above require at most $x^x$ for an index and quadratic or cubic bounds for the neutral syntax. In detail the readback of a neutral power costs at most $x(x+1)+2$ nodes and applying it adds at most $x(x+1)$ nodes to the operand's readback. The numeral readback costs $2n+3$. All fit below $(P g)(x)=2^{2^{2^x}}$ for $x\ge8$.

If the old bound is u, either new stage has bound $P^{[8]}u$. Here is explicit accounting so the cost of the old-power rule is included.

* A new generator on an old argument uses at most two old operations or one and an increment. A generator on a new argument first needs a new power applied to an old argument. Write $u_i=P^{[i]}u$. The first case costs at most $u_1(x)$, a new power on old costs $u_2(x)$ by the iteration estimate, and a new generator on new costs $u_3(x)$. The whole new power on new costs $u_4(x)$. Its readback on a fresh variable, followed by old readback and one binder, costs at most $u_4(x)$ too.
* An old generator on a new argument needs at most the $u_2$ calculation and one old operation or increment, or a fresh readback followed by a neutral application. The same bound $u_5(x)$ covers multiplication of two exponents. Iterating an old generator at most x times therefore costs $u_6(x)$ even if some intermediate descriptions stay new. The two remaining P transformations are slack.

At a union of K stages, two descriptions of measure at most x need at most x layers of the new K syntax because each nested K costs one. Thus one P stage followed by K closure costs at most $P^{[8(x+1)]}u$ evaluated at x. This is covered by $Q^{[2]}u$ by the budget estimate. The initial K closure uses the same estimate without the P stage. We conclude that $h_{49}$ suffices through $P_{23}$, since $1+2(1+23)=49$.

Four applications from initial measure 23, a readback and the conversion from s nodes to at most $s(s+1)$ BLC bits fit below $h_{52}(2)$ by $h_{j+1}\ge h_j^{[4]}$ and $h_{49}(2)>23$. This settles the 57-bit source.

## Row 22. Squaring changes the kind of operation

With $T g f y=y(g f)M$ write

$$
 A=T M,\quad B=T T M,\quad R=T(T T)M,\quad S=T R M,\quad G=R(R S) M.
$$

The literal launch is the left spine

$$
 [M,(D,M)^{\times 8},M,A,M,M,M,B,M,G,M],
$$

where the pair is repeated eight times. The part before A is a positive even numeral by the Church rule.

Here $A f y=y(M f)M$, so $A^{[i]}M$ sends $C_x$ to the numeral of index $b_i(x)$ given by

$$
 b_0(x)=x^2,\qquad b_{i+1}(x)=b_i^{[2x]}(2).
$$

While $B C_x\to^* A^{[x]} M$ is an operation on numerals, **two** B calls return to a numeral. Indeed $B y=y A M$. For $U=A^{[x-1]}M$ we get

$$
 B(B C_x)=_\beta A U A M=_\beta A(M U)M M=_\beta (U^{[8]} M) M .
$$

Thus $B^{[2]} C_x$ has index $J(x)=e(b_{x-1}^{[8]}(2))$. Consequently $R C_n=C_n B M$ gives a numeral of index $J^{[n/2]}(2)$ on even n. Every index produced in these calculations is even and at least two.

The launch through the three M arguments after A now gives the numeral of index $e(b_x(2))$, where x is the index just before A. The next B and M give the R action. Independently $R S=S B M=B(R M) M M$ gives index $e(b_{J(2)}(2))$. Thus G gives another numeral by the R action and a final M. All remaining applications are between numerals.

For a size bound, $b_i\le P^{[i]}g$ since $2x\le2^x$. Consequently $b_x(2)\le h_1(x)$ and $b_{x-1}^{[8]}(2)\le (P^{[x]}g)(4)\le h_1(x+1)$, reserving one extra P transformation to change the argument from two to four. Both J and $e(b_x(2))$ are therefore at most $h_1^{[3]}(x)\le h_2(x)$, since $h_1$ dominates e. The R action is at most $(P h_2)(n)\le h_3(n)$. Fewer than 40 calls of $h_3$ from four cover the whole calculation, including each individual numeral application ($v^u\le h_1(\max(u,v))$), the nested computation of G and the length $5n+6$. This fits below $h_7(2)$.

## Four feedback loops ending in a neutral term

Write $W(v)=\lambda z.z\,v$ with fresh z. A W layer preserves the obligation to normalize its argument. From here on use the T and L specific to each row. The key distinction is between the power $V^k$ and the k-fold application $V^{[k]}x$ **on** an argument.

**Row 16.** Let $U=T M$, so $U f=W(f D)$. Unfolding the launch gives

$$
\begin{aligned}
 T L(T(T L))&=_\beta W(T(T L)(L M))
 =_\beta W^{[2]}(L M(T L M))\\
 &=_\beta W^{[3]}(D(T L M D))
 =_\beta W^{[3]}(D(D(M(L M)))).
\end{aligned}
$$

Now $L M=M U$, so this is $W^{[3]}(U^{64})$. On a fresh x, $U^{[64]}x=W(D^{[63]}(x D))$. The argument of W is a positive composition power of a neutral, with exponent $4^{63}$.

**Row 17.** Here $U=T C_{16}$ and $U f=W(C_{16}(f M))$. The launch satisfies

$$
\begin{aligned}
 T L(T(T L))&=_\beta W(L(T(T L)M))\\
 &=_\beta W^{[2]}(T(T L)M(T L D M))\\
 &=_\beta W^{[2]}(M(L(D M))(T L D))
 =_\beta W^{[2]}(U^{[32]}(T L D)).
\end{aligned}
$$

Indeed $D M=C_{16}$ up to β. For any v and $n\ge1$,

$$
 U^{[n]}v=_\beta W((C_{16} M\text{ alternating})(v M)),
$$

where the operation in parentheses means **composition** of n copies of $C_{16}$ with one M between each consecutive pair, starting and ending at $C_{16}$. This follows by induction using $W(q) M\to M q$. Now $T L D M=_\beta M(L C_{16})=_\beta U^{32}$. Thus the launch becomes $W^{[3]}(U^k)$ with $k=16^{32}2^{31}32=2^{164}$. Apply the same formula once more to a fresh x. It gives W on a positive composition power of $x M$, with exponent $16^k2^{k-1}$. These expansions are all neutral at the innermost application.

**Row 19.** Two W layers give $W^{[2]}((M(M T))(M(M(M T))))$. The payload is $T^{[4]}F$ for $F=T^8$. For a base b put $D_i(b)=M(T^{[i]}b)$. Unfolding $T g f=W(f(M g))$ gives

$$
 D_{i+1}(b)z=_\beta W(D_i(b)(z\,D_i(b))).
$$

For neutral normal b, $D_0(b)z$ gives $b(b z)$ on a normal neutral z. For each successive i first normalize $D_i(b)$ by taking a fresh variable as argument and abstracting it. Then $z\,D_i(b)$ is neutral after normalizing the argument, so the displayed induction step applies. This proves normalization on every neutral input and of the operator itself. For the special base F the bottom rule is instead $D_0(F)z=_\beta T^{[16]}z$. For any $n\ge1$,

$$
 T^{[n]}z=_\beta\lambda f.W(f\,D_{n-1}(z)).
$$

Thus the neutral-base result at 15 supplies the bottom rule at F. Apply the same induction through $D_3(F)$, which by the last formula completes the original payload.

**Row 23.** Since $T g f=W(g M f)$ the launch becomes

$$
 W(T^{[4]}M(T M T))=_\beta W^{[2]}((T^{[2]}M M M)(D T))
 =_\beta W^{[2]}(M(T M M M)(D T)).
$$

Here $T M M M=M(M M M)=_\beta C_{256}$. The final payload therefore gives $T^k$ with $k=4\cdot256^2$. For fresh x and $k\ge2$,

$$
 T^{[k]}x=_\beta\lambda f.W(f(M^{[k-2]}(x M M))).
$$

Indeed $T^{[i+1]}x M M=M(T^{[i]}x M M)$ by β. The innermost operation consequently takes a composition power of the neutral $x M M$.

**Size of these four readouts.** All fit below $a_{2^{100}}$ bits. For the three explicit powers, every exponent is below $a_6$ and a power of a normal neutral v read back on a fresh variable costs at most $2+p(1+|v|)$ nodes at exponent p. The fixed outer syntax and quadratic conversion to bits fit even below $a_9$. For row 19 the displayed D induction at level $i+1$ calls the preceding level twice, once on a fresh variable and once on an enlarged neutral. Count operations on normal syntax, with one operation for appending an argument, binding a variable, forming W or copying a variable. The bottom neutral case uses at most ten and each successor adds at most ten outside the two recursive calls. Constructing $D_{15}(z)$ uses one such input evaluation followed by abstraction. Consequently even including the four additional levels for F there are fewer than $2^{30}$ operations. Each at most doubles the largest current node count and adds four, and the final BLC length is at most quadratic plus linear in the node count. This suffices for the stated tower bound. In turn $a_{2^{100}}<h_2(2)$ since $(P g)(x)=e^{[3]}(x)$, $h_1(2)=a_{13}$, and $h_1(x)\ge(P^{[2]}g)(x)=a_{1+3\cdot2^x}$ for $x\ge2$.

## Rows 20 and 21. A final power

Each prefix before the final T gives $C_n$ by ordinary numeral exponentiation. The indices are $2^{4^{65536}}$ and $65536$ respectively. In either row $T g$ leaves g unchanged at the far right of a variable-headed body under two binders. Consequently $T^{[n]}x$ on a fresh x has a normal form by simply inserting the previous body there, once per layer. Its node count is at most $1+40n$. The final answer $T^n$ is its abstraction, still below $a_9$ bits by the same quadratic estimate.

## Replay and scope

~~~sh
python3 -BO third57.py
~~~

The explicit launches and the schematic three-argument reductions are checked by substitution. The class invariants, unbounded recurrences and inequalities are handwritten. This analysis covers exactly the eight listed source rows, with wider conclusions only for the families stated in the proof.
