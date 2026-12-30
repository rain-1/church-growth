# 532. A hierarchy at input two and the price of normalization

[Paper](../output/pdf/hydra-61.pdf) · [Lean and replay](../paper/61/README.md) · [Printed statements](../paper/61/replay.txt)

Patcail asks about the following two-copy program on the [last page of Lambda Calculus Hydra Proof](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=26).

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Give the 61-bit source one Church numeral $M=C_n=\lambda f x.f^{[n]}x$ outside the budget. Use full β-normalization without η. The [termination proof](356-reserves.md) gives the identity at zero and the literal numeral $C_{p(n)}$ at every positive input. We add three bounds. Each is machine checked. In particular we can say something substantial at input **two**, where the earlier ordinal launch does not apply.

| Question | Answer | Lean |
|---|---|---|
| Can we price a tree before running it? | Yes, the price below increases whenever a positive head receives a compound third operand. The starting estimate is strict for every $n\ge2$. | [HydraFloor](../Church/HydraFloor.lean) |
| What happens at two? | $p(2)>F_{16}(239)$. More generally $p(n)>F_N(N)$ for $N=n^{n^n}$ and $n\ge2$. | [HydraIteration](../Church/HydraIteration.lean) |
| Can a different redex order avoid the cost? | From seven, **every** full normalization takes more than $F_{B_{n-5}+1}(n^n)$ ordinary β-contractions. | [Hydra61](../OrdinalBridge/Bridge/Hydra61.lean) |

## 1. Count the saves

Let $X_0=M$, $X_{j+1}=H X_j$, $H=\lambda g a b y.y\,g\,g\,a\,b\,y$. The initial term reduces to $X_n M M M$. Use the following rules on the operator spine with any remaining arguments untouched.

$$
M A B\to A^{[n]}B,\qquad X_{j+1} A B Y\to Y X_j X_j A B Y .
$$

At $M A$ save the outer application and continue in $A$. At $M$ stop. The [completed run](../Church/Evaluation.lean) with $s$ saves yields $M^{[s]}M$. For positive $n$ its index is $n^{n^s}$ by the Church exponent law. This is a count of pending applications, separate from the number of β-contractions. Write $\nu(V)$ for the save count on $V M M M$. In particular $\nu(M)=n^n$.

## 2. A numerical estimate for each intermediate tree

For $n\ge2$ set

$$
r_0=n,\quad r_{i+1}=r_i^{r_i^n},\qquad v(X_i)=r_i,\quad v(A B)=v(B)^{v(A)} .
$$

The zero rule preserves this value since $v(A^{[j]}B)=v(B)^{v(A)^j}$. At a positive head the old operator has value $r_i^{r_i^n}$, the new one $r_i^{r_i^{v(Y)}}$. Every tree has value at least $n$. Thus the price rises weakly, and strictly when $Y$ is compound. All pending operands preserve strictness. Restoring a saved outer $M$ raises the price to power $n$. Induction on the run gives $v(T)\le n^{n^s}$. The same proof works with any number of copies by replacing the two powers in $r_{i+1}$ by the corresponding number of powers.

For $T=X_n M M M$ even the strict inequality $n^{n^{n^{r_n}}}<p(n)$ holds. For $n\ge4$ three pairs of positive and zero moves expose a positive head with a compound third operand. At two a kernel calculation finds such a step within 179 transitions. At three one can compress the delayed step. Set $S=X_1$, $T=S S$, $q=3^{27}$. With a final $M$, $S A B M$ gives $(A^{[q]}B)M$ and preserves the price. Two initial descents give $S(S T)B M M M$ with $B=X_2(X_2 X_2)$. Twice applying the identity gives $(T^{[q]}D)M M M$ with $D=(S T)^{[q-1]}B$. Put $E=T^{[q-1]}D$ and $J=S^{[q-1]}E$. Two further uses give $(J^{[q]}M) M M$. In $J Z M M$ the operand $Z=J^{[q-1]}M$ is compound. Peeling a leading $S$ from $J$ replaces $Z$ by another compound operand. At $E Z' M M$ the head is $S S b Z'$ for some $b$ and earns a strict increase. See [the symbolic argument](../Church/HydraFloor.lean#L227-L326).

## 3. The second copy sets the number of iterations

Use $\succeq$ for a contextual projection that cannot increase the eventual save count. [Pruning](../Church/Embedding.lean) allows lowering labels and deleting operators. [The fan lemma](../Church/Fan.lean#L152-L160) gives

$$
S A B Y\succeq (A^{[t]}B)Y,\quad t\le n^{\nu(Y)}.
$$

This follows by replaying the observation of $Y$ with its root changed to $A$, trimming the new part away only in copied roots. Each save leaves another outer $M$. Then $(M^{[s]}A)B\to_\beta^* A^{[n^s]}B$. At $Y=M$ the fan supplies $N=n^{n^n}$ copies.

Define $V_0=M$, $V_{i+1}=S S V_i$. For a fixed $n$, put

$$
f_0(x)=x+1,\qquad f_{i+1}(x)=f_i^{[1+(N-1)n^x]}(x).
$$

**Claim.** If $2\le x\le\nu(B)$ then $\nu(V_i B)\ge f_i(x)$.

The base case follows by [strict pruning](355a-strict.md). In the successor case the initial $S S V_i B$ yields $(S^{[t]} V_i)B$ with $t=n^x$. There is still an $M$ on the spine. Put $A_j=S^{[j]} V_i$. Then $A_{j+1} B M$ yields $(A_j^{[N]} B)M$. Keep the leading $A_j$ and prune the other $N-1$ copies to $V_i$. After $t$ rounds we have $1+(N-1)t$ successive applications of $V_i$. Each call pays for the next by the induction hypothesis. The other observing arguments remain in place. This proves the claim without requiring monotonicity between different starting arguments.

Lower the initial head to $X_2$. Expansion and one repetition give $(S^{[n]} S)M M M$. Keep two leading copies of $S$. A fan at $S(S S)M M M$ gives $V_N M M$. Append two more seeds on both sides. A run with $s$ saves acquires exactly $n^s$ saves upon appending one seed, so after two it has $p(n)$ saves. The smaller side is the observation of $V_N M$. Thus

$$
p(n)\ge\nu(V_N M)\ge f_N(n^n).
$$

Define $F_0(x)=x+1$ and $F_{j+1}(x)=F_j^{[x]}(x)$. For $y\ge x\ge2$, induction gives $f_j(y)\ge F_j(x)$. Also each $f_j$ advances by at least one. With $L=1+(N-1)N$, the first of the $L$ calls at level $N-1$ raises $n^n$ by at least $L$. Spend the next $L-2$ calls comparing with $F_{N-1}$, and the final one to win strictly. This gives $p(n)>F_N(L-2)\ge F_N(N)$. At two, $N=16$ and $L=241$, giving the stated $F_{16}(239)$ bound. The Lean proof uses the more general lemma `amplify`.

## 4. One call pays for the final exponential

Now let $n\ge7$, $i=n-5$, $m=n^n$ and $f=F_{B_i}$ under [the specified branches](352-branches.md). The [launch and count inequality](../Church/Bounds.lean#L25-L35) gives $f^{[m]}(x)\le n^s$ for **every** $2\le x\le m$. At $x=m$ this is exactly

$$
F_{B_i+1}(m)\le n^s .
$$

The index is the ordinal successor of $B_i$, distinct from $B_{i+1}$. Each full normalizing path has length greater than $n^s$ by [the depth argument](../OrdinalBridge/Bridge/Speed.lean). This proves the third bound.

There is also a result about the counter itself. Let $y=f^{[m-1]}(m-1)=F_{B_i+1}(m-1)$. Then $y\ge m-1\ge n$. The notation for $B_1+1$ costs three under [the uniform comparison](358-uniform.md). Since $B_1+1<B_i$, we have

$$
n^y\le y^y<2^{y^2}\le 2^{2^y}\le F_{B_1+1}(y)<f(y)\le n^s.
$$

The penultimate row comparison uses the charge bound. Two iterations of $F_{B_1}$ already pay for the double exponential. Hence $F_{B_i+1}(m-1)<s$. At $n=7$ we have $B_i=\mathrm{BH}$ and $m=823543$. The result concerns ordinary β-contractions, including under lambdas. It gives no corresponding bound on the time to weak head form or on a compressed evaluator.

## Reproduction and limits

Run `bash paper/61/replay.sh` in a checkout with the pinned Lean dependencies. The [saved replay](../paper/61/replay.txt) includes the theorems, axioms, three module replays and a Nanoda check of 11,007 declarations. No astronomical numeral was constructed. These are lower bounds. The [upper comparison](359b-linear.md) still uses a handwritten tree simulation. The [consequence for Peano arithmetic](360-pa.md) additionally uses an external proof-theoretic theorem.
