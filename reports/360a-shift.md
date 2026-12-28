# 360a. Extracting a PA comparison before the output is printed

Take $P=\lambda m.m\,H_2\,m\,m\,m\,m$ with $H_2=\lambda g a b y.y\,g\,g\,a\,b\,y$. Use full β-reduction without η on the Church numeral $C_t$. For $t>0$ the two-copy machine saves $s$ applications and returns $C_{t^{t^s}}$. This note proves that **the small counter inside the two exponentiations already suffices** for the independence argument of [360](360-pa.md).

Write $G_\alpha$ for the rows of [Buchholz and Wainer, pp. 180–181](https://epub.ub.uni-muenchen.de/3843/1/3843.pdf#page=5), and $F$ for the rows of [352](352-branches.md). For $\alpha<\varepsilon_0$ let $a$ be its notation and $c(a)$ the [comparison cost](358-uniform.md). If $t\ge7$, $2\le n\le t$ and $c(a)\le n+1$, then

$$
G_\alpha(n)+1<s .
$$

Both inequalities in the argument below are uniform in $t$. A later choice of the input can never evade the bound.

## 1. Locate the ordinary Cantor terms

[Cantor](../OrdinalBridge/Bridge/Cantor.lean) proves that $\psi_0(x)=\omega^x$ below the first epsilon number and that $B_1=\psi_0(\Omega_1)=\varepsilon_0$. Here $\psi$ is the [least omitted ordinal](357-buchholz.md), with the same closure convention throughout.

For the lower bound suppose the positive additive principal $\psi_0(x)$ is $\omega^u<\omega^x$ for $x<\varepsilon_0$. Then $u<x$ and $u<\omega^u$. Therefore $u$ is already in the defining hull at $x$. Closing the hull under $\psi_0$ gives $\psi_0(u)<\psi_0(x)$, contradicting the inductive lower bound $\omega^u\le\psi_0(u)$. The same argument excludes $\psi_0(x)<\varepsilon_0$ for $x\ge\varepsilon_0$.

For the reverse inequality induct over the construction of the hull. Below $\Omega_1$ only zero, sums and index-zero collapses can contribute. A sum below $\Omega_1$ has both summands below it. A collapse at $u<x$ gives $\omega^u$ by induction, strictly below $\omega^x$. Since $\omega^x$ is additive principal, the hull misses it. At $x=\Omega_1$ use the same argument with the bound $\varepsilon_0$ and closure under $u\mapsto\omega^u$ below that bound.

Consequently a legal notation below $\varepsilon_0$ has only index zero, recursively. A positive index would contribute at least $\Omega_1$ at that node, and an enclosing zero collapse could never bring it below $\varepsilon_0$. Conversely a finite tree using only zeros is an ordinary Cantor sum below $\varepsilon_0$. The [order isomorphism](357a-rounding.md) supplies a notation for every such ordinal.

## 2. Two conventions differ by exactly one

[Shift](../OrdinalBridge/Bridge/Shift.lean) scans the final exponent in an expanded Cantor sum. A last exponent zero gives a successor. At a last exponent $b+1$, replace the final power by $n+1$ copies of $\omega^b$. At a limit exponent descend into it at the same request $n$. Structural induction identifies this scan with the repository's branch at $n+1$.

At a successor the published convention uses $n+1$ iterations, while our convention uses the request itself. These two offsets cancel under translation of both the input and the output. Induction on the notation gives

$$
G_\alpha(n)+1=F_a(n+1).
$$

At zero both sides give $n+2$. For a successor, the inductive identity propagates through each of the $n+1$ calls. At a limit, the scan just proved that both calls choose the same smaller notation. For example $G_1(n)=2n+1$ and $F_1(n+1)=2n+2$.

## 3. Remove two exponentials

Let $f=F_{B_{t-5}}$ with $B_i=D_0D_i0$. Use the actual finite run and the [launch construction](354-launch.md). The numerical part of [Finite.lower](../Church/Bounds.lean) gives, for $3\le x\le t^t$,

$$
t^{\,f^{[t^t]}(x)}\le t^{\,t^s}.
$$

Taking off the common base leaves $f^{[t^t]}(x)\le t^s$. At inputs $z\ge3$ the row $f$ doubles and even satisfies $f(z)\ge 2^z$ by the comparison with the finite row 2. Write $r_j=f^{[j]}(x)$. After the first call and $t$ further doublings, $r_{t+1}\ge(t+1)f(x)$. One last call gives

$$
 t^{f(x)} < 2^{t f(x)}\le 2^{r_{t+1}}\le r_{t+2}\le r_{t^t}\le t^s .
$$

Here $t+2\le t^t$ and each subsequent call increases its own argument. Thus $s>f(x)$. This compares successive iterates of one orbit and needs no assumption of monotonicity between different starting points.

Now $\alpha<\varepsilon_0=B_1<B_{t-5}$. The request $x=n+1$ is in range and pays for $a$. The [uniform comparison](358-uniform.md) gives $G_\alpha(n)+1=F_a(n+1)<f(n+1)<s$.

## What was checked

[Peano](../OrdinalBridge/Bridge/Peano.lean) contains `saves`, `saves_BW` and `below_epsilon`. [Speed](../OrdinalBridge/Bridge/Speed.lean) transfers the bound to all successful β-paths. Run `cd OrdinalBridge && ./replay.sh` from the repository root. The [PA application](360-pa.md) separately invokes the published classification of PA-provably computable functions. The argument here establishes the numerical comparison. It does not identify a weakest theory proving totality.
