# 383. Three feedback rounds in the same 61 bits

A four-bit transfer in the source transforms one expensive numerical operation into three. After the last round, the program spends the answer on a ternary tree. If $s$ is the **full normal-form bit length** of the 61-bit program on the [Busy Beaver wiki](https://wiki.bbchallenge.org/wiki/Lambda_Calculus), our 61-bit witness has normal-form bit length **greater than** $2^{2^{2^s}}$.

This compares two actual programs. The reference is the term called *w218* by [Tromp, Lemma 4](https://tromp.github.io/blog/2026/01/28/largest-number-revised), credited there to 50_ft_lock and Sam. The proof uses no identification with a particular fast-growing hierarchy.

## The two programs

Use full β-normalization, including under lambdas, without η-reduction. Count the bits of the unshared BLC syntax tree. Application associates to the left. Write $C_n=\lambda f x.f^{[n]}x$, with square brackets denoting iteration.

~~~text
M = C₂ = λf x. f (f x)
T = λg f y. y g f M
U = λx. x (x T)
L = λx. x T x x

W = (λu. u u u) U        reference
B = (λu. u u)   L        new witness
~~~

In positive de Bruijn notation and literal BLC these are

~~~text
W = (λ111)(λ1(1(λλλ132(λλ2(21)))))
0100010110101000011001100000000101011011101100000011100111010
B = (λ11)(λ1(λλλ132(λλ2(21)))11)
0100011010000101011000000001010110111011000000111001110101010
~~~

$T$ costs 37 bits. $U$ costs 47 and $L$ costs 51. The outer abstraction shrinks from 12 to 8, so both costs including the application are 61.

## The finite surprise

Let $[X_1,\ldots,X_n]$ mean the left-associated application with these leaves, and use a superscript $×k$ on a **list block** for $k$ repetitions, flattened into its containing list. Literal head β-contractions give

~~~text
W  →  [M×18, T, M×10]                  (129 contractions)
B  →  [M×18, (T, M×5)×3, L]            (145 contractions)
~~~

The head contains exactly the same 18 copies of $M$ in both programs. What follows them is the entire trick. A block of five copies after $T$ supplies the three arguments needed for the higher-order computation and two further exponentiations. The next $T$ gets to use that output as its own iteration count.

The [standalone checker](../verify_61.py) verifies both reductions from the bits. Each head redex is closed, so its substitution needs no shifts of the argument. An equivalent hand calculation abbreviates the redexes by $M f x\to f(fx)$, $T g f y\to y g f M$, $L x\to x T x x$ and $U x\to x(x T)$.

## Exactly what a block computes

All the following identities between terms are directed β-reductions to the indicated representation. For positive $m,n$ the Church rule $C_m C_n\to^* C_{n^m}$ follows by iterating the $n$-fold iterator $m$ times. Thus the initial spine represents $A=2\uparrow\uparrow18$, and appending one $M$ to a positive numeral applies $E(x)=2^x$.

On functions of the integers $y\ge2$ with values in that same range, put

$$
g(y)=y^2,\qquad
(R_0 h)(y)=h^{[2^y]}(2),\qquad
(R_{j+1}h)(y)=(R_j^{[y]}h)(2).
$$

For $t\ge1$ set $F(t)=(R_{t-1}g)(2)$. Then

$$
C_t\ T\ M\ M\ M\ \to^*\ C_{F(t)}.
$$

To see this, say a term $H$ represents $h$ if $H C_y\to^* C_{h(y)}$ for every $y\ge2$. The term $M$ represents $g$ by the Church rule. Write $P_j=T^{[j+1]}M$. Then $P_j H$ represents $R_j h$ whenever $H$ represents $h$.

* At zero, $T M H C_y\to^* C_y M H M\to^* H^{[2^y]} M$. This reduces to the required numeral by finitely many uses of the hypothesis on $H$.
* At the successor, $T P_j H C_y\to^* C_y P_j H M\to^* (P_j^{[y]}H) M$. The induction hypothesis applies $y$ times and the last argument selects the value at 2.

Finally $C_t T M\to^*P_{t-1}$. This proves the formula and termination for every finite block. Existence of these reductions suffices for full normal order by the normalization theorem.

## A lower bound that survives feedback

If $h(y)\ge y^2$ for all $y\ge2$, then $R_j h$ also dominates squaring and

$$
(R_j h)(2)\ \ge\ h(2)^2.
$$

For $j=0$, repeated squaring from 2 gives $(R_0 h)(y)\ge 2^{2^{2^y}}\ge y^2$. At 2, the first two of the four iterations already give $h(h(2))\ge h(2)^2$, and the remaining two only increase it. For the induction step put $h_i=R_j^{[i]}h$. Each still dominates squaring, and $h_{i+1}(2)\ge h_i(2)^2$. Hence $(R_{j+1}h)(y)=h_y(2)\ge h(2)^{2^y}\ge y^2$, with the desired bound at 2 as well.

Applying the lemma to $R_{t-1}g$ shows $F(t+1)\ge F(t)^2$ for every $t\ge1$. Since $F(1)=65536$, we have the convenient weak estimate $F(t)\ge E^{[2]}(t)$.

## Comparing the outputs

Let $a=F(A)$ and $J(t)=E^{[2]}(F(t))$. The finite reductions and the block lemma give

$$
W\to^*C_p,\qquad p=E^{[7]}(a),\qquad
B\to^*C_q L,\qquad q=J^{[3]}(A).
$$

Since $J(t)\ge E^{[4]}(t)$, the last two rounds give
$q\ge E^{[10]}(a)=E^{[3]}(p)$.

The reference has size $s=5p+6$. Our program reduces to $\lambda x.D_q$, where $D_0=x$ and $D_{i+1}=D_i\,T\,D_i\,D_i$. Each $D_i$ has head variable $x$ and all arguments are normal, including the closed $T$. This is a genuine normal form. Its body lengths satisfy $b_0=2$ and $b_{i+1}=3b_i+43$ from the three applications and the 37-bit constant. Including the binder gives

$$
|\operatorname{nf}(B)|=\frac{47\cdot 3^q-39}{2}
>2^q\ge E^{[4]}(p)>E^{[3]}(5p+6),
$$

where the last inequality uses $2^p>5p+6$ for $p\ge6$.

The output of $B$ is a tree, so this is a BBλ lower bound under the normal-form bit-length convention. It makes no claim to a strict Church numeral record, global maximality, priority, or a comparison with the 70-bit program.

## Reproduction and search limits

~~~sh
python3 -BO verify_61.py
~~~

The discovery pass screens 112 templates $(\lambda x.O)(\lambda x.D)$ where $O,D$ are binary application trees. $O$ has $p$ leaves labelled $x$, $D$ has $5-p$ copies of $x$ and one $T$, and $1\le p\le4$. Each program costs $41+4\cdot5$ bits. The bounded head probe found three plain spines starting with at least six copies of $M$ followed by $T$. It can miss useful terms. The checker then independently replays the two selected literal prefixes and checks the tree length formula for $0\le q\le7$. The proof above handles the unbounded iterations.

## What Lean checked

[Sixty.lean](../Church/Sixty.lean) starts at both literal programs. The theorem `review61` includes their encodings, closedness, source lengths, directed reductions, normality and the triple-exponential comparison. See the [printed statement and axioms](audit384/core.txt#L169-L187).

The kernel replay of the finite prefix uses a four-symbol language for $M,T,U,L$. Each instruction has a proof of directed β-reduction. The machine counts transitions, including pushing pending operands. Its 93 and 103 transitions start after the first β-step of the respective sources. The Python check counts individual β-contractions instead.

The infinite family needs no evaluator fuel. The formal proof uses a lower bound that is convenient to carry through higher-order iteration. Write $\operatorname{Acts}(v,s)$ if for every $x\ge2$ there is a reduction $v C_x\to^* C_y$ with $y\ge x^2$ and $y\ge s$. For $s\ge2$ the invariant proved in `raises` is

$$
 \operatorname{Acts}(v,s)\ \Longrightarrow
 \operatorname{Acts}(P_j v,s^{2^{j+1}}).
$$

At zero, $2^x$ calls suffice both to square the initial floor s and to exceed $x^2$. At the next level x iterations of the previous rule raise s to the power $(2^{j+1})^x$. This exponent is at least $2^{j+2}$ and at least $2x$, giving both required floors. Starting from $\operatorname{Acts}(M,2)$ proves the block estimate directly. Both computations reuse the same existential witness for the first block. The proof never constructs a number of size $2\uparrow\uparrow18$ by evaluation. The closed formula for the output length above is handwritten. Lean proves the needed inequality directly by induction on the tree.

One consequence concerns [Tromp's self-delimiting convention](https://tromp.github.io/blog/2026/01/28/largest-number-revised). Prefix the BLC of B with `00` for an unused lambda. The resulting 63-bit program discards any input and returns B. The theorem `ignore_input` checks the cost and β-step. Thus the same output improves the $w218$ lower bound at $\mathrm{BB}_{\lambda2}(63)$ under that convention.

Run `bash replay-lean.sh` at the repository root for the kernel and independent checker replay.
