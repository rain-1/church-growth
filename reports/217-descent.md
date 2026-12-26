# Which ordinal descents survive substitution?

The [171-bit program](219-rows.md) uses its input to select a Veblen row. This note gives the ordinal calculus behind its termination and growth proof. The difficult part is comparing branches **at the very same numerical input**. Even if $\alpha<\beta$, it need not follow that $F_\alpha(3)\le F_\beta(3)$.

We study full β-normalization without η. A strict Church program on $C_n=\lambda f x.f^{[n]}x$ must give a literal $C_m$ at every input starting at zero. Our comparisons are of m, equivalently of unshared size $5m+6$. This note treats $x\ge2$. The [program proof](218-lift.md) and [boundary checks](219-rows.md) handle the connection to lambda terms.

## Conventions

Let $\varphi_0(a)=\omega^a$ and let $\varphi_{j+1}$ enumerate the fixed points of $\varphi_j$, in increasing order starting with index zero. These are normal functions. Thus $\varphi_1(a)=\varepsilon_a$ and $\varphi_2(0)=\zeta_0$. Write $\Omega=\varphi_\omega(0)=\sup_{j<\omega}\varphi_j(0)$ for the first common fixed point of all the finite rows. We use only ordinals below this ceiling and the ceiling itself.

Below $\Omega$, write Cantor sums, with repeated summands, of atoms $\varphi_j(a)$ in nonincreasing order. Use the **highest** possible row for each atom, so $a<\varphi_j(a)$. Indeed a power of ω that is its own exponent belongs to the next row. Continue while the same happens, which must stop below the ceiling. Atoms of row above j are fixed by $\varphi_j$. Normalize before taking a step. Set $r(A)=j$ on a single atom of row j and zero on sums of two or more atoms and on zero.

Take $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$, $F_\lambda(x)=F_{\lambda[x]}(x)$ at limits. Brackets on functions mean composition powers. Use $\Omega[x]=\varphi_x(0)$. For other limits retain the prefix and change just the last atom. At any row j and limit argument a use

$$
\varphi_j(a)[x]=\varphi_j(a[x]).
$$

The other limit cases are

$$
\begin{aligned}
\varphi_0(a+1)[x]&=\varphi_0(a)\,x,\\
\varphi_{j+1}(0)[x]&=\varphi_j^{[x]}(1),\\
\varphi_{j+1}(a+1)[x]&=\varphi_j^{[x]}(\varphi_{j+1}(a)+1).
\end{aligned}
$$

The first line uses ordinal multiplication on the right by a natural. The last two are increasing approximations to the next fixed point, starting strictly below it. In particular $\varepsilon_0[x]$ is the [same tower as before](182-epsilon.md), starting at 1 with x exponentiations. These choices matter to the inequalities.

## A descent with a restriction on intermediate states

At fixed $x\ge2$, take the predecessor at a successor and the displayed step at a limit. Write $a\leadsto_x b$ for any finite string of these steps including the empty one. Every run reaches zero since ordinals are well ordered. A positive ordinal passes through 1 since a nonzero limit has positive approximants. A retained Cantor prefix remains in place until the entire suffix is gone.

The implication $a\leadsto_x b\Rightarrow\omega^a\leadsto_x\omega^b$ is **false**. For $a=\varepsilon_0$ and $b=a[x]$ the very first step out of $\omega^a=a$ goes below $\omega^b$.

Call a path **safe** if it splits into blocks $u\leadsto_x v$ in which each source of a step, including u, has rank at most $r(u)$, and $r(u)\le r(v)$. Blocks can be arbitrarily long. Every single step from a rank-zero source qualifies. A safe path survives these two operations.

1. Add a fixed prefix to the left when its last summand is at least the leading summand of the initial suffix. Every step lifts literally. While the suffix is positive the prefixed expression has rank zero.
2. Apply any $\varphi_j$ to both ends. The resulting endpoints are joined by a safe path, possibly of a different length.

Here is a proof of the second rule. We simultaneously establish, in order of increasing j, the ability to lift **any** path all of whose step sources have rank at most j. None of those sources are fixed by $\varphi_j$. Limit steps lift literally. For predecessor steps we need

$$
\varphi_j(a+1)\leadsto_x\varphi_j(a).
$$

For row zero the first step gives x copies, then the extra copies drop away. For higher rows write $\mu=\varphi_j(a)$. The first step gives $\varphi_{j-1}^{[x]}(\mu+1)$. We can peel those iterates down to $\mu+1$ and then take the predecessor. In each row the entire block qualifies since the start has rank j and no atom of higher rank lies strictly between consecutive values of $\varphi_j$.

For precision, the peeling fact available **after** the lifting rule at row i is

$$
\varphi_i(\mu+1)\leadsto_x\mu+1
\quad\text{if }\mu\text{ is an atom of higher row.}
$$

At row zero the first step gives $\mu x$. The positive tail after the first copy must pass through 1. At row i above zero the first step gives $\varphi_{i-1}^{[x]}(\mu+1)$ since $\varphi_i(\mu)=\mu$. Use the previous peeling fact and its lifts. All sources before reaching $\mu+1$ have rank at most i, since we are strictly between consecutive values $\mu$ and $\varphi_i(\mu+1)$ of row i. So the proven lifting rule at i gives any additional peels needed between **positive** numbers of iterates. With seed 1 instead, simply descend from $\varphi_i(1)$ to 1. There is no higher-row atom below $\varphi_i(1)$. Again the lifted peels between positive heights are safe. The last peel to the seed itself need not be safe.

This proves the induction without assuming the lift at an as-yet untreated row. Finally, for an arbitrary safe block, if $r(u)>j$ then both ends are already fixed by $\varphi_j$. Otherwise apply the rule for sources of rank at most j, step by step.

## Two useful corollaries

**Sequence coherence.** If $\lambda<\Omega$ is a limit and $2\le t\le x$, there is a safe path $\lambda[x]\leadsto_x\lambda[t]$. Induct on the normal form. Strip the retained prefix. For a limit argument use the inductive path inside the row. For row zero with successor exponent drop surplus copies. For the other rows peel between positive heights as just proved. For the ceiling itself we claim only ordinary descent. Use $\varphi_{i+1}(0)\leadsto_x\varphi_i(0)$ successively, peeling to $\varphi_i(1)$ and using the predecessor block at row i.

**Substitution into a diagonal.** Consider any finite context C built from aligned left prefixes and row applications, with $\lambda<\Omega$ a limit. If $b<\lambda$ safely descends to $\lambda[x]$, then

$$
 C(b)\leadsto_x C(\lambda)[x]\quad\text{ safely}.
$$

Each operation is continuous and strictly increasing on the relevant arguments. For a prefix the claim is immediate. For $\varphi_j$ at a nonfixed limit the fundamental sequence commutes exactly. At a fixed limit a, we still have a safe path

$$
\varphi_j(a[x])\leadsto_x a[x].
$$

Indeed $a[x]$ remains fixed if the row of a is above $j+1$, or if that row is $j+1$ with a limit argument. In the remaining cases $a[x]$ is a positive-height tower of row j, and one peel suffices. Apply the lifting rules to compose the contexts. This argument is the reason for distinguishing safe descents.

## Numerical interpretation at every type

Use the [spaces of note 175](175-towers.md), on the common domain $x\ge2$. The elements of $A_0$ are strictly increasing functions at least successor s. An element of $A_{r+1}$ maps $A_r$ to itself, is inflationary and preserves pointwise comparisons on every tail. A comparison on a tail supplies identical remaining arguments and compares the results at all final numerical inputs on that tail.

Take $M_0=s$ and $M_{r+1}$ to iterate its first argument x times, with the count chosen at the final numerical argument x. Thus $M_1 f(x)=f^{[x]}(x)$ and $(M_{r+1}B)Y\cdots x=(B^{[x]}Y)\cdots x$ for $r\ge1$. These belong to their spaces by inflation, monotone iteration and the increasing count. Define

$$
 V_{r,0}=M_r,\qquad V_{r,a+1}=M_{r+1}V_{r,a},\qquad
 V_{r,\lambda}\cdots x=V_{r,\lambda[x]}\cdots x.
$$

In particular $V_{0,a}=F_a$. These operations belong to $A_r$. At a fixed final x, every ordinary x-descent weakly decreases the output. Prove these claims together by induction on a. A successor step uses inflation and the limit step is equality. For membership at a limit, compare the branches chosen at $t\le x$ by sequence coherence at x, then use strict numerical increase of the earlier branch. Inflation and preservation on tails follow at each final argument from the chosen branch. More explicitly, taking the diagonal of such a family at positive type amounts, after a fixed first argument, to the same construction one type lower. Its branch comparisons persist on the remaining lists, so induction on type gives membership down to the numerical case.

For $\alpha=0$ or the last Cantor exponent of $\alpha$ at least $\beta$ we have

$$
 V_{r+1,\beta}V_{r,\alpha}\ \ge\ V_{r,\alpha+\omega^\beta}.
$$

Induct on $\beta$. Zero gives the definition of successor. For $\beta=\delta+1$, x iterations of the previous operation append x copies of $\omega^\delta$, using pointwise preservation to substitute a lower bound between applications. The last expression agrees at x with the target limit. For a limit $\beta$, first use $\beta[x]$ on the left at x and apply induction. The substitution corollary for $C(b)=\alpha+\omega^b$ gives exactly the desired comparison. This replaces the equality available below $\varepsilon_0$ with an inequality sufficient at all the fixed points.

## Replay and scope

[veblen_steps.py](../veblen_steps.py) implements the normal forms, the step and sufficient tests for the short paths used here. It assumes already ordered sums. It can miss paths. In particular it need not discover a useful intermediate tower automatically. Run `python3 -m unittest test_veblen_steps` for fixed-point collapse, positive towers, nested contexts, the two restart cases of [note 218](218-lift.md) and a negative control. The universal claims are handwritten arguments.
