# 538. Start the ordinal comparison one move later

[Local repair and rank](534-caps.md) · [Lean initial conditions and comparison](../OrdinalBridge/Bridge/AfterFirst.lean) · [Lower bound](533-branch.md) · [Why the input still matters](537-gap.md) · [Transcript](533-replay.txt)

Take $H_2=\lambda g a b y.y\,g\,g\,a\,b\,y$, $M=C_t=\lambda f x.f^{[t]}x$ and $X_0=M,\ X_{d+1}=H_2 X_d$. Use ordinary full β-normalization without η. Write $A(d,t)$ for the output index of $X_d M M M$ at positive height and base. An additional argument $M$ gives $A^+(d,t)=t^{A(d,t)}$. These are [terminating Church calculations](356-reserves.md). For the 61-bit program $P=\lambda m.m\,H_2\,m\,m\,m\,m$ the answer is $p(n)=A(n,n)$ at positive inputs.

Use [the stated Buchholz sequences](352-branches.md), $B_i=D_0 D_i0$ and $E(i)=F_{B_i}(i)$.

**Theorem.** For $n\ge2$ and $1\le d,t\le n$,

$$
A(d,t),\quad A^+(d,t)<E(4n-2).
$$

Consequently for every $n\ge6$,

$$
\boxed{E(n-4)<p(n)\le\max_{1\le t\le n}p(t)<E(4n-2).}
$$

The [earlier upper bound](534-caps.md) was $E(4n+4)$. The [two-call lemma](537-gap.md#why-comparing-two-inputs-is-delicate) implies the diagonal increases strictly from five, so this is a strict improvement for every $n\ge2$. The upper proof itself does not rely on monotonicity.

## The largest label disappears for free

A raw positive head $X_d$ replaces the first three operands $U,V,W$ by the spine $W X_{d-1} X_{d-1} U V W$. A zero head repeats its first operand $t$ times at depth at least two, or saves one application at depth one. Draw the operator as the last child of the operand. The very first raw move is forced.

~~~text
X_d M M M  →  M X_{d-1} X_{d-1} M M M
~~~

There has been **no save**. The resulting tree is a unary path with six labels from root to leaf, $0,0,0,d-1,d-1,0$. Every subsequent label is below $n$. We can begin the ordinal calculation here.

Use the [ordered reserve simulation](534-caps.md) with maximum physical paint $H=4n-4$. Keep the same charge $\ell(i)=4i+3$ for positive labels. The charge at $n-1$ is $H+3$. Why does this fit? Only the **first** reserve coordinate needs to be at most $H$. The **second** can be three larger.

Assign the root the flat triple $[H-1]$, the next two nodes $[H]$, and the last three nodes $(H,H+3,H)$. All edges, grandparent conditions and label charges hold by [`AfterFirst.initial`](../OrdinalBridge/Bridge/AfterFirst.lean). There are no earlier siblings. The top three layers have exactly the values required in the root case of [`OrderedRepair.rootPaid`](../Church/OrderedRepair.lean). Give every raw node a chain of $n$ positions all painted $H$, covering its own reserve and its inherited guards. Add the zero sentinel.

The rest of the [physical moves and rank proof](534-caps.md#physical-simulation-without-the-dummy-chain) applies unchanged. In particular a new link has first coordinate strictly below both intervening ancestors, so the active paint is at most $H$. No move requires a physical paint of $H+3$.

## Let a low-cost row pay for the larger tree

We now start from $S=6n+1$ physical nodes. Write $a$ for the initial rank, $k$ for the number of remaining raw steps, $m$ for the total saves. We have $m\le k$. The [rank argument](534-caps.md#shorten-the-rank-at-the-top) supplies the following conditions.

* The ranks decrease strictly, all at least $B_1$ and initially $a<B_{H+1}$.
* At size $s$ the rank costs at most $2s^2+2$. Each new size is at most $4n$ times the previous size.

Put $x=H+2=4n-2$, $b=B_{H+1}$ and $z=F_b(x)$. The simple notation $b$ costs just two. We can start at this row even when the initial rank $a$ is too large to compare with the target at $x$.

By [`start_fuel`](../OrdinalBridge/Bridge/BranchFuel.lean), $z\ge x^x$. As $x\ge6$ and $S\le3x$,

$$
2S^2+4\le18x^2+4\le x^4\le z,
\qquad z\ge\max(256,2n).
$$

The [chain theorem](../OrdinalBridge/Bridge/Control.lean) therefore applies at parameter $2n$. Seven calls at $a$ suffice for the ordinary index and nine for the extra argument, with the readout base increased from $t$ to $2n$ if necessary. Both results are strictly below $F_{a+1}(z)$.

We have $a+1\le b$ and $c(a)+1\le z$, hence $F_{a+1}(z)\le F_b(z)$. Finally $b+1<B_x$ and $c(b+1)=3\le x$. Putting everything together gives

$$
A(d,t),\ A^+(d,t)<F_{a+1}(z)\le F_b(F_b(x))
\le F_{b+1}(x)<E(x).
$$

The first call at $b$ makes the new starting cost affordable. The second pays for the whole descent.

## Two consequences for shorter clocks

Consider the [four sources of 359a](359a-race.md). Their starting heights are $n,n,n^2,n^n$. The extra argument changes the readout to $A^+$.

| Winner at input $n$ | Beats every output through $n$ of | From | Previous sufficient input |
|---|---|---:|---:|
| Quadratic, 69 bits | Both linear programs, 61 and 65 bits | 5 | 11 |
| Power, 65 bits | Both linear programs and the quadratic one | 4 | 7 |

Indeed the [direct launch](../Church/Launch.lean) and [finite lower bound](../Church/Bounds.lean) give $A(h,n)>E(i)$ whenever $n\ge2$ and $2\le i\le h-5$ with $h\le n^n$. Take width $i+3\le n^n$ and request $i$. For the first row choose $i=4n-2$ and use $4n+3\le n^2$ from five. For the second choose $i=4n^2-2$ and use $4n^2+3\le n^4\le n^n$ from four. The respective upper comparisons apply with prefix parameters $n$ and $n^2$. No assertion of earliest crossover is intended.

## Replay and limitations

~~~sh
cd OrdinalBridge
lake build Bridge.AfterFirst
lake env leanchecker Bridge.AfterFirst
bash replay.sh
~~~

Lean checks the initial reserve inequalities and the **conditional** implication from a rank chain to the ordinary answer bound. [`Chain.towers`](../OrdinalBridge/Bridge/Control.lean) supplies the extra exponentiation by taking three powers instead of two. The physical simulation, modified ordinal rank, assembly of the extra-argument comparison and the two earlier starting thresholds in the table are handwritten. The proof does not compare the actual 61-bit program with $E(n)$ at equal input.
