# 512. Reusing the strip theorems inside a program

[The new prover](../strip512.py) shows that each accepted closed source applied to $C_n$ has **no head normal form for every $n\ge16$**. In the [round 507 matrix](../results/round507/summary.csv) this gives 5, 4, 17 and 35 proofs respectively at 38, 39, 40 and 41 bits. All five 38-bit examples escape the earlier [source recognizer](../odd37.py).

We use normal-order β reduction, no η, and literal Church numeral answers in full normal form. A head normal form allows leading lambdas, then requires a variable at the head of the body. Under weak head evaluation the first lambda already suffices. One of the five programs illustrates why that distinction matters. In all cases the numerical running record is constant from input 15 onward. The theorem leaves the earlier scores open.

## A pair lemma for both parities

Let $M=C_m=\lambda f x.f^{[m]}x$ with $m\ge16$, $q=m^m$, $T a b=b\,M\,a$, and $W_i=T^{[i]}T$. Bracketed exponents denote iteration. The captured numeral M can differ from the input. [The even strip](298-strip.md) and [the odd strip](303-odd.md) together give the following imported theorem for $h\ge4$ and $s\ge2$.

$$
W_h^{[s]}M\text{ has no weak head normal form.}
$$

For $i\ge1$ the action of $W_i$ on $x$ is $x\,M\,W_{i-1}$, so it demands $x$. Two consequences by β reduction are

$$
W_i T = W_{i-2}^{[q]}M\quad(i\ge2),\qquad
W_i W_j=W_{j-1}^{[q]} W_{i-1}\quad(i,j\ge1).
$$

Thus $W_i T$ fails even at weak head for $i\ge6$. We can propagate this obstruction to a much larger family of pairs.

**Pair lemma.** For $i,j\ge2$, the application $W_i W_j$ fails at weak head whenever $i=j$, $i=2$, or $|i-j|\ge6$.

**Proof.** Swap $(i,j)$ to $(j-1,i-1)$ by demanding the innermost application in the second identity. There are $q-1$ further strict copies of $W_{j-1}$ waiting outside it. Swap until one coordinate reaches one. The gap in absolute value is unchanged.

* At $(1,b)$ with $b\ge7$, demand $W_{b-1}T$, already impossible.
* At $(a,1)$, including $(1,1)$, the result is $W_{q+a-1}$. The first waiting copy of $W_a$ now demands $(a,q+a-1)$.

For an equal pair the second case applies. It also applies immediately after one swap when $i=2$. For a large gap one of the two cases must apply. The second case regenerates a gap $q-1\ge6$. Repeating either reaches the obstruction or gives an infinite chain of demanded applications.

Each swap starts with a head contraction, then uses directed reductions and demands the resulting innermost pair through strict appenders. At a return through $(a,1)$ group the step with the preceding swap, retaining the first surrounding copy. That swap reduces to $q$ copies of $W_a$ on $W_1$. Contract the innermost $W_a W_1$ to $W_{q+a-1}$ inside the stack. The remaining copies strictly demand the new pair. Thus each grouped transition strictly decreases any finite weak-head cost by the [head-step lemma](115-spine.md). An infinite chain is impossible at finite cost. This proves the claim without choosing a parity. The surrounding copy is essential, since a bare $W_a W_1$ returns an abstraction.

## Using failure as an induction hypothesis

Write $\bot$ for a term that has no head normal form under every substitution of the remaining free variables and every finite suffix of arguments. This property holds for the closed strip obstructions. It is preserved by adding arguments, by abstraction, and by application of a positive-level $W_i$. In particular $\lambda x.\bot$ can still expose a lambda. A positive numeral applied to $\bot$ gives $\lambda x.\bot^{[k]}x$, again bottom. In contrast $T\bot=\lambda b.b\,M\,\bot$ already has a variable head, so the prover must keep the actual appender in that case.

The procedure checks whether $G\bot$ reduces symbolically to $\bot$. Each occurrence of the marker can independently be **any** term with that property. When the check succeeds, unfold the first eight steps of $G$ from the proposed seed, stopping at the first bottom. By induction every larger iteration count is also bottom. This also handles a new, larger iteration clock outside a smaller one. A finite search limit only controls which proofs the procedure finds.

Each successful rewrite either preserves β-convertibility for the terms represented or gives the stated bottom property. The symbolic rules include

$$
C_u C_v=C_{v^u},\quad C_u(C_v f)=C_{uv}f,\quad
C_u T W_i=W_{i+u},\quad W_1 T=M M M.
$$

They also use positive powers of identity and constant functions, ordinary capture-avoiding substitution and recognition of the explicit appender $\lambda b.b\,M\,W_i$ as $W_{i+1}$. A tower keeps its exact captured numeral expression and exact height expression. Capped lower bounds are used only for inequalities. Checks for equal heights and equal captures require matching exact expressions. For instance knowing that two heights both exceed 16 gives no diagonal equation.

## The five 38-bit derivations

Set $M=C_n$ now, $A x=x T$, $I x=x$, $Z=C_0$, and $L_s=T^{[s]}$ as an operator. Three applications of A to any numeral $C_s$ give $L_s$, then $W_s$, then $W_s T$. Thus from $s\ge6$ the third step is bottom, and A preserves bottom.

| Rank | Applied source | Proof |
|---|---|---|
| 22418570 | $M(M A M)$ | The inner orbit reaches bottom in three steps. The outer numeral produces a lambda whose body has no head normal form. |
| 26471957 | $M(\lambda a.M a a)T$ | First $W_n$, then $n$ copies of $W_n$ acting on $W_n$. The innermost pair is diagonal. |
| 28874078 | $M A Z$ | The seed advances through $I,T,W_1,M M M$. The fourth state is a large numeral. Three more steps force bottom. |
| 32117806 | $M(\lambda a.a(a T))M$ | The first state is $L_{n^2}$, the second is $W_{2n^2}$, the third $W_{2n^2}(W_{2n^2}T)$. The inner obstruction is demanded by the outer appender. |
| 32202022 | $M(M A)M$ | The two clocks multiply, giving $C_{n^2} A M$. |

Every displayed step function sends bottom to bottom by the demand rules above. Rank 22418570 in particular has a weak head normal form throughout the tail. A classifier that reported weak-head divergence for all five would be incorrect.

## Checks and boundaries

Run `python3 -B -m unittest test_strip512 test_odd37`. [The new tests](../test_strip512.py) independently reconstruct the five archived programs, check positive and negative demand contexts, and simulate swaps and returns for sample gaps and both clock parities. The existing tests exercise the lower strip recurrences. The matrix records which archive rows were accepted. Finite tests do not replace the inductions. Failure to synthesize a proof leaves a program open, and none of these claims has been checked in Lean here.
