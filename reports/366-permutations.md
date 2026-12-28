# 366. What changes if we permute the arguments?

> **Update.** [368](368-swap.md) proves weak-head divergence of the 61-bit swap on all positive even inputs. [369](369-copies.md) settles input two at 75 and 89 bits and explains the open 68-bit case. [Separate swap results](../results/hydra-swaps.csv) preserve the original table below.

Take the [Church hydras of 364](364-family.md). Leave the copies of g together and keep y in both its old places. Number the other slots **from the left**, reversing the subscripts of 364 for this note and [367](367-countdown.md). For $d\ge 2$, $c\ge1$ and a permutation $\pi$ of $1,\ldots,d-1$, put

$$
\begin{aligned}
H^\pi g\,a_1\cdots a_{d-1}\,y
  &= y\,\underbrace{g\,\ldots\,g}_{c}\,a_{\pi(1)}\cdots a_{\pi(d-1)}\,y,\\
P^\pi &=\lambda m.m\,H^\pi\,\underbrace{m\,\ldots\,m}_{d+1}.
\end{aligned}
$$

Use full β-normalization without η. Write $M=C_t=\lambda f x.f^{[t]}x$, $X_0=M$, $X_{k+1}=H^\pi X_k$ and $E=X_1$. Brackets denote iteration. A string of repeated arguments is written explicitly or with an underbrace. The program on input $C_t$ reduces to $X_t$ applied to d copies of M. We also study an independent starting height h in place of t.

All $(d-1)!$ orders cost exactly the same number of BLC bits. Every binder, de Bruijn index and application has the same multiplicity. But **only the identity preserves the old saturation invariant on all trees**. Two 76-bit permutations already give a different kind of output at input two. The [one-copy theorem](367-countdown.md) proves a difference at *every* input from two for a large family.

## Read the permutation from the number of lambdas

Fix $t\ge1$. Let $j=\pi^{-1}(i)$ be the position of slot i in the output. Use the probe

$$
 E\,\underbrace{M\cdots M}_{i-1}\,E\,\underbrace{M\cdots M}_{d-i+\ell},
 \qquad 0\le\ell<j .
$$

**Claim.** Its normal form has exactly $j-\ell$ leading lambdas. In particular with $\ell=0$ one can recover the entire permutation by probing all but one slot, even at base one.

Expanding the outer E gives $c+j$ consecutive M's followed by E and $d-j+\ell$ more M's. Since $C_p C_q =_\beta C_{q^p}$ for positive p and q, the prefix is a numeral $C_K$ with $K\ge1$. It consumes E and the next M to give $E^{[K]}M$. Each iterate normalizes by induction. The outside E takes one argument, leaving its final y unsupplied. Its body has neutral head y, with normalizable arguments. The remaining $d-j+\ell-1$ copies of M still leave $j-\ell$ binders. Even when two remain, the head is the **last** bound variable with $c+d$ arguments. No positive numeral has that head and zero has no such arguments.

Every nonidentity permutation moves some slot right, so choose $j>i$ and set $\ell=i$. The probe now ends with d copies of M. It is saturated in the sense of [315](315-hydras.md), with both positive labels at depths at least d. Immediately after expanding the outer E the inner E is at depth $d-j+i<d$. The result fully normalizes to a nonnumeral. The identity preserves saturation by the unchanged argument order in the tree rule of 315, for any copy count. This proves uniqueness. This test uses a specially chosen tree. It does **not** show failure on the diagonal $P^\pi$.

For a swap at $d=3$ this gives $E\,E\,M\,M\,M$. Even the source can fit the original budget. For $c=2$ the following program costs 61 bits.

~~~text
λm.(λe.e e) (λa b y.y m m b a y) m m m
~~~

Removing the g binder saves two bits. The self-application combinator and its application cost ten. The outer application chain loses two copies of m and two applications, saving eight. Whether the **canonical** 61-bit swap $H g a b y=y\,g\,g\,b\,a\,y$ gives numerals on every positive input remains open here, as does the 68-bit swap with three copies.

## Recognizing a failure at input two

Take $h=2$, $t\ge2$, $d\ge3$ and $1\le c\le d$. This includes the actual input two when $t=2$. Put $B=M$ for one copy, $B=E$ otherwise. Write $A=E^{[t-1]}B=E Z$. We have

$$
 X_2\,\underbrace{M\cdots M}_{d}
 \to^* M\,\underbrace{E\cdots E}_{c}\,\underbrace{M\cdots M}_{d}
 \to^* E\, A\,\underbrace{E\cdots E}_{\max(0,c-2)}
              \,\underbrace{M\cdots M}_{d-\mathbf 1_{c=1}} .
$$

Thus the next E has M for its final y and $c-1$ surplus M's. Among its slots, the first $\max(1,c-1)$ are occupied by A followed by zero or more E's. Let j be the *earliest output position* of these occupied slots. Put $e=1$ if $\pi(j)=1$ and $e=0$ otherwise. The first non-M argument R is respectively $E Z$ or E.

After the expansion, $c+j$ copies of M precede R and $d-j+c-1$ arguments follow it. The prefix numeral $C_K$ iterates R on the next argument. That gives the outside E exactly $1+e$ arguments. The rest of the spine supplies $d-j+c-2$ more. Thus the number of unused binders is

$$
                 L=j-c+1-e .
$$

**If $L>0$, the full normal form exists and has exactly L leading lambdas.** The iterates have neutral bodies and all their arguments normalize by the same induction as in the probe. The answer is a nonnumeral. A nonpositive L gives no verdict.

For two copies this simply asks whether slot one moved past position two. It catches $(d-3)(d-2)!$ permutations for $d\ge3$. At one, all orders give $C_1$. At zero the result is $C_0$ for even d and the identity for odd d, by the same pairing as in 364.

## The exact size of the two 76-bit answers

Take $d=4,c=2,t=h=2$. With arguments named a,b,c the orders **b c a** and **c b a** both leave one binder. They return literal numerals at zero and one and first fail numericality at two. In both cases the calculation begins

~~~text
X₂ M M M M  →*  M E E M M M M
             →*  E (E E) M M M M
             →*  M M M M M (E E) M M .
~~~

The prefix of five twos is $C_K$ for $K=2^{65536}$. Put $F_0=M$ and $F_{r+1}=(E\,E)\,F_r$. For order b c a its normal form is

$$
 F_{r+1} =_\beta \lambda c\,y.y\,M\,M\,F_r\,c\,E\,y .
$$

For c b a exchange $F_r$ and c. The final answer is $F_K\,M$. The unshared BLC lengths of M and the normalized E are 16 and 68. Each layer adds 123 bits. At the outermost layer we apply the first binder to M, adding 16 in place of a three-bit variable and removing a two-bit binder. Therefore the exact unshared output length in both cases is

$$
                     123\cdot 2^{65536}+27 \text{ bits}.
$$

No part of this calculation requires building the tower-sized normal form. It also says nothing about termination of the [unpermuted 76-bit program at four](361-j.md).

## If we want numerals, we can order all the permutations

There is a second experiment using only the variable m as seed. Write $T_k(m)$ for the left-associated application of k copies of m. Give every slot a different argument and define

$$
 R^\pi=\lambda m.H^\pi\, T_{2d-2}(m)\, T_2(m)\,T_4(m)\cdots T_{2d-2}(m)\,m .
$$

These programs have equal size across permutations, for example 85 bits at $(d,c)=(3,2)$. They return zero and one on the corresponding inputs. At zero each even T is the identity. At one each is $C_1$.

**At every input $n\ge2$, their numeral outputs are strictly ordered lexicographically by the output list of slot indices.** The same is true of running maxima from input two onward.

Indeed the even T's have strictly increasing indices. Write B for the largest. Before the permuted list arrives, the exponent is at least $B^n\ge B^2$. A slot with index value a updates the current exponent x to $a^x$. At the first disagreement the larger base wins by a ratio of at least $(1+1/B)^{B^2}\ge B+1$. If $x\ge(B+1)y$ and $y\ge B$, any following bases $2\le u,v\le B$ satisfy

$$
 \frac{u^x}{v^y}\ge \frac{2^{(B+1)y}}{B^y}\ge 2^y\ge B+1 .
$$

The final common base n preserves strict order. All values on inputs from two exceed one, so one can compare at the maximizing input of the smaller program. This experiment separates the effect of order from the recursive feedback in the diagonal.

## Replay and scope

[The table](../results/hydra-permutations.csv) contains all 197 nonidentity canonical orders through 100 bits. The height-two rule certifies 133 nonnumerals. [367](367-countdown.md) covers 113 of these at every height and base from two. Blank cells mark unanswered questions for these rules. The 197 orders exclude the identity programs in [the earlier atlas](../results/hydra-family.csv).

~~~sh
python3 hydra_permutation.py --bits 100 > /tmp/perms.csv
diff results/hydra-permutations.csv /tmp/perms.csv
python3 -m unittest test_hydra_permutation
~~~

The [classifier](../hydra_permutation.py) constructs each BLC program and applies sufficient rules. The [checks](../test_hydra_permutation.py) include literal β-reductions of the probes, the zero and one answers, the prefix of each 76-bit calculation and five successive layers. These are handwritten proofs with finite checks. No new Lean claim is made.
