# 603. One unused binder saves every large even input

The [earlier strip theorem](303-odd.md) gives divergence from input three for repeated self-squaring of $\lambda a b.b\,M\,a$. In **36.7493734** the captured argument is protected by one unused binder.

~~~text
000101100001101000000101100011110110
P m = m (λa.a a) (λa b.b (λc.m) a)
~~~

Supply $M=C_n=\lambda f x.f^{[n]}x$, $Z=\lambda u.M$. Use full normal-order β reduction without η. Only a literal $C_j$ earns j. For **every $n\ge6$** the third square gives M on even n, and diverges before weak head on odd n. Thus the even score is $d^{[n-3]}(n)$ for $d(t)=t^t$. Each further square demands its argument as operator. The running maximum therefore has a primitive recursive bound including the finite prefix, below $F_\omega$ eventually.

## Two parallel towers

Set $W a b=b Z a$, $H_i=W^{[i]}W$, $Y_i=W^{[i]} Z$. Use U for either sequence, retaining the same choice throughout each formula. For positive i and j,

$$
U_i x=x Z U_{i-1},\quad U_i M=M,\quad U_i Z=M U_{i-1},\quad
U_i U_j=U_{j-1}^{[n]}U_{i-1}.
$$

In particular each positive level strictly demands its argument. Also $U_i W=U_{i-2}^{[n]}Z$ for $i\ge2$ by applying two consecutive Z operands to $U_{i-1}$. These equations are forward β reductions. The first square is $H_1$, the second $H_1 H_1=H_n$ and the third $H_n H_n$.

Here is a useful propagation rule. If $U_j^{[n]} Z=M$ then $U_{j+1}^{[r]} Z=M U_j$ for every $r\ge1$, since the second iteration reproduces the first result. If additionally $U_j U_{j+1}=M$, then
$$U_{j+2}^{[2]} Z=(M U_j) U_{j+1}=M.$$
Moreover $U_{j+2}U_{j+1}=U_j^{[n]}U_{j+1}=M$ and $U_{j+2}U_{j+3}=U_{j+2}^{[n]}U_{j+1}=M$. Thus this pair of hypotheses propagates in steps of two. We use $U_i M=M$ throughout.

Since $Y_1 Z=Z$, we have $Y_2^{[2]} Z=M$. Also $Y_2 Y_1=Z^{[n]}Y_1=M$ and $Y_2 Y_3=Y_2^{[n]}Y_1=M$. Therefore for every even $j\ge2$, $Y_j^{[n]}Z=M$ and $Y_{j+1}^{[n]}Z=M Y_j$.

## Even input

The connective calculation is

$$H_1^{[2]} Z=W^{[n]}Z W=Y_n W=Y_{n-2}^{[n]} Z.$$

At even n this gives M. Since $H_1 W=Z$, we get $H_1 H_2=H_1^{[n]}W=M$. Now the propagation rule applies to the H sequence at every **odd** j. In particular

$$H_1 H_n=H_{n-1}^{[n]}W=M,$$

because the first call $H_{n-1}W=H_{n-3}^{[n]} Z$ gives M. Consequently $H_2 H_2=H_1^{[n]}H_1=M$ after $H_1 H_1=H_n$ and this last calculation. Every larger diagonal has the same value by the product formula.

## Odd input

Now $H_1^{[2]}Z=M Y_{n-3}$ and $H_1^{[3]}Z=M W$, since $Y_{n-3}^{[n]}Z=M$. The second and third answers alternate. Therefore

$$H_2^{[2]}Z=(M W)H_1=H_{n+1}.$$

But $H_2 H_{n+1}=H_n^{[n]}H_1$ demands $H_n H_{2n-1}$ after the first call $H_n H_1=H_{2n-1}$. At a pair with both indices above one the product formula forces the pair with indices swapped and each decreased by one. After $n-1$ swaps we need $H_1 H_n$. This requires
$$H_{n-1} W=H_{n-3}^{[n]}Z.$$
A double application $H_i^{[2]}Z$ requires $H_{i-1}^{[n]}Z$ for $i\ge2$. Descend until reaching $H_2^{[n]}Z$, which requires the third call $H_2 H_{n+1}$ again. At each demand through an iteration the repeated operator has positive level. Grouping a head contraction with the subsequent reductions and demands strictly decreases any finite head cost by [the spine lemma](115-spine.md). The cycle is impossible at finite cost.

Finally the diagonal $H_n H_n$ demands $H_2 H_2$, hence $H_1 H_n$ after the innermost step. It reaches the cycle just proved. The gap between indices regenerates itself despite the extra wrapper.

The [tests](../test_returns602.py) reduce the original H and Y calls, detect repeated demands and check both parities on finite examples. Run **python3 -B -m unittest test_returns602**. The all-input tail argument is handwritten. No claim about the first cutoff of divergence is needed.
