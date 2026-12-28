# 357a. How to round a collapse argument without changing its value

The 61-bit program $\lambda m.m\,(\lambda g a b y.y\,g\,g\,a\,b\,y)\,m\,m\,m\,m$ on Church numerals uses the finite-index notations of [352](352-branches.md). We study full β-normalization without η and the index of the output numeral. This note proves that the notation order supporting those bounds covers **exactly** the ordinals below $\psi_0(\Omega_\omega)$ on its countable part. [357](357-buchholz.md) defines the collapse and locates Bachmann–Howard.

## The apparent circularity

Write $C_j(a)$ for the least set containing all ordinals below $\Omega_j$ and closed under addition and under $\psi_k(t)$ for generated $t<a$. Write $\psi_j(a)$ for its least omitted ordinal. The semantic rule for a legal principal is $|D_j b|=\psi_j(|b|)$.

Call an ordinal *representable* if it is the value of a legal finite-index term. Zero and sums are representable. It is tempting to finish the proof by replacing every application of $\psi_j$ by $D_j$. But even if $b$ is legal, $D_j b$ need not be. Every argument exposed at level $j$ in $b$ must be strictly smaller than $b$. Nor can we invert an arbitrary hull derivation by assuming that $\psi_j$ is injective.

For a concrete example take $E=\varepsilon_{\Omega_1+1}$. We proved $E=\psi_1(\Omega_2)$. The principal for $E$ exposes $\Omega_2>E$ at level zero. Wrapping it directly in $D_0$ fails. Yet $\psi_0(E)=\psi_0(\Omega_2)$, and $D_0D_2 0$ is legal. The repair moved the argument **upward**.

## A least upper approximation

Fix a target hull $H=C_j(a)$, $a>0$. We seek the least $r\in H$ with $x\le r$, retaining a property $P(r)$. We use this twice, once with $P$ meaning membership in a source hull and once with $P$ meaning representability. In both applications $P$ contains zero, is closed under addition and admits $\psi_k(t)$ for $P(t)$ when $t<a$ and $k$ is finite.

The key strengthening in [Round](../OrdinalBridge/Bridge/Round.lean) is to ask for this approximation for **every suffix** $x-d$, with arbitrary ordinal $d$. Subtraction here removes a prefix. If $d\le x$ then $d+(x-d)=x$. [Support](../OrdinalBridge/Bridge/Support.lean) proves that a hull is closed under all such cuts. In particular removing a smaller prefix from an additive principal leaves it unchanged.

**Sums.** To round $x+y$ after cutting $d$, pass to a suffix of $y$ if $d\ge x$. Otherwise put $u=x-d$ and first round $u$ to $r$. If $u+y\le r$, minimality already gives the result. If $r\le u+y$, use

$$
(u+y)-r=y-(r-u).
$$

The induction hypothesis on $y$ applies to exactly this suffix. Round it to $s$ and return $r+s$. Every competitor $t\in H$ above $u+y$ has $t-r\in H$ above that suffix, so $s\le t-r$ and $r+s\le t$. This works even when the input sum is far from normal form.

**Principals.** Suppose $p=\psi_k(x)$ is missing from $H$. Round $x$ to $q$. Then round $p$ by the rule

$$
r=\begin{cases}
\psi_k(q)&q<a,\\
\Omega_{k+1}&q\ge a.
\end{cases}
$$

To see minimality, follow a derivation of any $t\in H$ with $t\ge p$. A seed this large would already include $p$. At an addition one summand must be at least $p$ by principality. A higher index puts $t$ above or at $\Omega_{k+1}$, and a lower one is impossible. At the same index, a generating argument $s<x$ could only work by equality, contradicting $p\notin H$. Thus $q\le s<a$ whenever this last case occurs. This proves both alternatives. The second answer is generated as $\psi_{k+1}(0)$.

## Two applications, in order

1. **Recover the exposed arguments.** Suppose $i\le j$, $y\in C_i(z)$, $y<z$, $\psi_j(y)=\psi_j(x)$ and $x\in C_j(x)$. Then $x<z$. Otherwise widening the hull to $C_j(x)$ would make $\psi_j(y)$ strictly smaller. Also $y\le x$ by strictness at the active argument $x$. For $y<x$ round $y$ inside $C_j(x)$, retaining membership in $C_i(z)$. The only possible result is $x$, since an intermediate generated argument would force a strict increase. [Pull](../OrdinalBridge/Bridge/Pull.lean) uses this for $z\le\Omega_\omega$. Larger cutoffs automatically bound all finite-index syntax. [Occurrence](../OrdinalBridge/Bridge/Occurrence.lean) finds the required principal in sums by tracking which summands survive ordinal addition. Together they prove that a legal term belongs to a hull exactly when all its exposed arguments lie below the cutoff.

2. **Construct legal terms.** For representable $x$, prove representability of $\psi_j(x)$ by transfinite induction on $x$, simultaneously in finite $j$. When $x\in C_j(x)$, the first application licenses $D_j$. Otherwise $x>0$. Round $x$ in $C_j(x)$ retaining representability, getting $r\ge x$. Every recursive collapse required by the rounding rule has argument **below $x$**. Also $C_j(r)=C_j(x)$. Indeed during any derivation with cutoff $r$, the first newly eligible argument in $[x,r)$ would contradict minimality of $r$. Therefore $\psi_j(r)=\psi_j(x)$ and $r\in C_j(r)$. We can form the legal principal immediately, even though $r$ may be larger than $x$.

The order of these proofs prevents circularity. [Exact](../OrdinalBridge/Bridge/Exact.lean) instantiates the same rounding lemmas with the two predicates.

## Why this gives every ordinal in the interval

The representable values are exactly $C_0(\Omega_\omega)\cap\Omega_\omega$. One inclusion follows by evaluating the finite syntax. For the other, induct on the hull derivation. A collapse with index $\omega$ would already be too large, and finite collapses are now covered. Below $\Omega_1$ the hull is an initial segment ending just before its least omission. Combining this fact with the order embedding yields [`notationIso`](../OrdinalBridge/Bridge/Exact.lean).

The isomorphism concerns legal notations. It does not assert that every syntactic string is legal or give a computable inverse on arbitrary set-theoretic ordinals. For the checked proof run `cd OrdinalBridge && ./replay.sh`. See the [audit](../OrdinalBridge/Audit.lean) for `exposed_iff`, `exact_range` and `notationIso_value`.
