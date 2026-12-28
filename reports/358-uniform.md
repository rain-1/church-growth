# 358. The smaller notation pays for the comparison

For the specific fast-growing hierarchy of [352](352-branches.md), Lean proves a uniform numerical rule. Let $d$ be the legal notation of a countable ordinal $\alpha<\mathcal B=\psi_0(\Omega_\omega)$. There is an elementary integer $c(d)$ such that

$$
\boxed{\alpha<\beta<\mathcal B,\quad n\ge\max(2,c(d))
\quad\Longrightarrow\quad F_\alpha(n)<F_\beta(n).}
$$

The threshold is independent of the larger ordinal. In particular **every row above Bachmann–Howard beats its row on every input from 2 onward**. The first result is [`row_strict`](../OrdinalBridge/Bridge/Beyond.lean) and the second is `BH_strict_all` in the same file. The actual ordinal interpretation is proved in [357](357-buchholz.md).

## Why a comparison theorem is needed

At zero return $n+1$. At a successor iterate the preceding row $n$ times starting at $n$. At a limit $a$ evaluate the row $a[n]$ at $n$. The sequence climbs to $a$ but early requests can land very low. For example $\omega[n]=n$ in this system. At input 4 the $\omega$ row ties the 4 row despite the strict inequality of their indices.

Cofinality alone gives, for fixed $d<a$, some step above $d$. In a recursive computation the upper index can change again before we have reached $d$. We need the **same request** to work throughout the descent.

## Two small integers

Think of the notation as a list, either empty or a principal $D_i b$ followed by a tail $t$. [Uniform](../OrdinalBridge/Bridge/Uniform.lean) computes two integers.

$$
\begin{aligned}
h(0)&=0,& h(D_i b+t)&=1+\max(h(b),h(t)),\\
c(0)&=1,& c(D_i b+t)&=\max(h(b),c(b),1+c(t)).
\end{aligned}
$$

Here $+$ displays the list structure. The numerical labels $i$ are absent. A list of $k$ copies of 1 has cost $k+1$, as the example at $\omega$ suggests. Every $D_0D_i0$ has cost 2 regardless of $i$.

**Uniform step lemma.** For every nonzero countable limit $a$ and legal $d<a$, if $n\ge c(d)$ then $d<a[n]$.

* On a repetition branch, matching one leading copy strips it off the competitor's list and uses one request unit. A smaller leading principal wins the comparison immediately. When the competitor is exhausted we need one copy left for strict inequality. This accounts for $1+c(t)$ and $c(0)=1$.
* On a collapse branch the path has a hole at $\Omega_{u+1}$. Write the context as $C$. Its successive replacements start at $s_0=1$ and continue with $s_{r+1}=D_u(C(s_r))$. The comparison lemma [`Path.compare`](../Church/Buchholz.lean) either settles the comparison before the hole or exposes a proper subargument. That argument still satisfies the support bound by legality. Each such move decreases $h$ and costs one substitution. At height zero the empty competitor loses to the positive seed. Thus the body needs at most $h(b)$ substitutions.
* When the branch is inside a body or further down a tail, follow it into the matching subterm. The defining maximum already pays for that comparison.

This is why the two measures differ. A substitution consumes depth, whereas a repetition consumes list length. A long string of large numerical labels need not make a comparison expensive.

**From steps to values.** Fix $d$ and $n$, then induct on the upper notation $a$. At a limit the uniform lemma gives $d<a[n]$, so use the induction hypothesis with the same $n$. At a successor $b+1$, $d\le b$. By equality or induction $F_d(n)\le F_b(n)$. Every row advances its argument on inputs at least 2, so the second iteration strictly exceeds the first, and all later iterations increase further. [Dominance](../OrdinalBridge/Bridge/Dominance.lean) proves this argument. It uses no premise of global pointwise monotonicity.

## What this buys for the programs

Use full β-normalization without η. Write $C_n=\lambda f x.f^{[n]}x$, and let $p$ be the index of the output Church numeral. With $H_c=\lambda g a b y.y\,\underbrace{g\ldots g}_c\,a\,b\,y$, the programs below take $C_n$ as their input. [The exact bit strings](../Church/Records.lean) count the source before application.

| Bits | Program | Proved range here | $i$ |
|---|---|---|---|
| 61 | $\lambda m.m\,H_2\,m\,m\,m\,m$ | $n\ge7$ | $n-5$ |
| 65 | $\lambda m.m\,H_2\,m\,m\,m\,m\,m$ | $n\ge8$ | $n-5$ |
| 68 | $\lambda m.m\,H_3\,m\,m\,m\,m$ | $n\ge7$ | $n-4$ |
| 69 | $\lambda m.m\,(m\,H_2)\,m\,m\,m\,m\,m$ | $n\ge3$ | $n$ |

[The four envelope theorems](../OrdinalBridge/Bridge/Beyond.lean) give one output $p$ beating $F_{|d|}(n)$ **simultaneously for all countable legal $d$ of Lean structural size at most $i$**. Here structural size is `sizeOf` on `Church.Buchholz.Term`, not the length of a lambda program. The thresholds are sufficient. See [355](355-lean.md) for positive totality, the exceptional values at zero and the earlier bounds.

There are two ingredients.

1. [Benchmarks](../OrdinalBridge/Bridge/Benchmarks.lean) projects the same finite run onto launches that pay for requests at the original $n$. In particular $p>F_{B_i}(n)$. This strengthens the earlier shifted input comparison for the linear sources.
2. Structural size bounds $c(d)$ and also counts the labels. If the size is at most $i$, comparison of the leading argument already gives $d<D_0D_i0$. Use the uniform theorem at the same $n$.

Thus for the **61-bit** program alone, every fixed $\alpha<\mathcal B$ with unique notation $d$ satisfies

$$
n\ge\max(7,\operatorname{sizeOf}(d)+5)\quad\Longrightarrow\quad p>F_\alpha(n).
$$

For the **69-bit** program we have the diagonal $p>F_{B_n}(n)$ at the same input. Here $B_n$ increases to $\mathcal B$. This does not put a fixed row above $\mathcal B$.

For the closed programs, [`at_four`](../OrdinalBridge/Bridge/Beyond.lean) proves $F_{\mathrm{BH}}(4)<F_{B_{11}}(4)<F_{B_{12}}(4)$. Comparing single calls at one argument does not automatically compare iterates at different arguments. [357](357-buchholz.md) explains how the closed bounds at the BH row follow directly by retargeting the finite runs.

## Scope and replay

The proof concerns the exact branch rule in this repository. Strict cofinality by itself would allow long delays, so the numerical result does not transfer automatically to other systems of fundamental sequences. The computed cost is a sufficient bound on the request. It need not be the least possible threshold or reflect the cost of checking a Lean term.

Run `cd OrdinalBridge && ./replay.sh`. The proof of `uniform_step` and `F_strict` uses only the standard-library parent code. Mathlib enters when translating the theorem to actual ordinals. The [audit](../OrdinalBridge/Audit.lean) includes the four envelope theorems and `beyond61`.
