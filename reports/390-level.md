# 390. A 57-bit program chooses the level, and the 61-bit comparison

**Handwritten theorem.** Our most interesting find below 61 bits is

~~~text
M = λf x.f (f x)
T = λg y.y g M
J = λx.x (x T)
B = (λu.u (u u u)) J

010001100101101010000110011000000101101100000011100111010
~~~

This is Double from [386](386-melo.md). Its answer exceeds the output of **every** member of the infinite family in [388](388-spines.md) up to a source budget of $8p^2+39$ bits, where $C_p$ is the **normal form of Melo's 49-bit program**. It ties a much longer member exactly. Yet it falls short of a remarkably small intermediate stage in [w218](https://tromp.github.io/blog/2026/01/28/largest-number-revised). We compare the programs without using ordinal estimates.

Use full β-normalization without η and count unshared BLC bits. Write $C_n=\lambda f x.f^{[n]}x$, and take application left-associatively. All compared outputs here are numerals, with length $5n+6$. The letter B below always denotes the 57-bit program.

## A number becomes a level

For $r\ge1$ put $R_r=\lambda g y.(y^{[r]}g) M$. The programs from 388 are

$$
 W(r,s)=(\lambda v.(v^{[s+1-r]}(v v))v)R_r,\qquad
 s\ge1,\quad 1\le r\le s+1.
$$

They cost $43+4s$ bits. To make the comparison self-contained, let

$$
 f_0(x)=x^2,\quad f_{i+1}(x)=f_i^{[x]}(2),\quad A(x)=2^{f_x(2)},\qquad
 d_1(x)=A^{[x/2]}(2),\quad d_{j+1}(x)=d_j^{[x]}(2)
$$

on even $x\ge2$. Then $W(1,s)$ gives $C_{d_s(2)}$. At a fixed s this is the smallest member, and every member is smaller than $W(1,s+1)$ by the uniform comparison in 388. In the notation of 386, $d_s=G_{s+1}$ and $p=d_2(2)$.

The three-step cycle of J acts on numbers by

$$
 K(x)=d_{2x^2}(2),\qquad J^{[3]}C_x\to^* C_{K(x)}.
$$

Here is the mechanism. One call builds $\lambda z.T^{[x^2]}z$. A second joins two copies into $T^{[2x^2]}T$. The third supplies that expression with the arguments needed to run it. Pairing the calls of $T T$ at the bottom gives $d_1$, and every additional T raises the level. The detailed reductions in 386 give $B\to^* C_{K^{[m]}(p)}$ for $m=2(p-1)/3$. This is a positive integer because p is a power of two with even exponent.

Put $z=K^{[m-1]}(p)$. We have an exact identity of full normal forms

$$
 \boxed{\operatorname{nf}(B)=\operatorname{nf}(W(1,2z^2)).}
$$

The latter costs $43+8z^2$ bits. In particular $z\ge p$, so every member with $s\le2p^2-1$ is strictly smaller. This includes the 51-, 55- and 59-bit programs of [385](385-melo.md). Together with the separate orderings in [386](386-melo.md) and [387](387-ticks.md), this puts Double above those selected witnesses too. It is an upper bound on the cost of representing this level by self-application. It gives no minimum over arbitrary encodings.

## A four-level upper bound

Now take $S=\lambda g h y.y g h M$ from w218. On increasing functions on even integers from two, define

$$
 (\Phi_0 h)(x)=h^{[2^x]}(2),\qquad
 (\Phi_{j+1}h)(x)=(\Phi_j^{[x]} h)(2).
$$

Write $g(x)=x^2$ and $H(t)=(\Phi_{t-1}g)(2)$. The block $C_t S M M M$ returns $C_{H(t)}$ for $t\ge1$, as proved by the two-type iteration argument in [383](383-triple.md). We claim

$$
 \boxed{ K^{[m]}(p) < H(4). }
$$

Work with strictly increasing even-valued h satisfying $h(x)\ge x^2$. Each $\Phi_j$ preserves this class and satisfies $\Phi_j h\ge h^{[2]}$ pointwise. At zero, $2^x-2\ge x$ iterations from two suffice to reach x before the last two. At a successor, applying the preceding rule x times gives at least $h^{[2^x]}(2)$, proving the bound again. Increasing x strictly increases the value at two of the iterated function, since each application more than preserves it. This proves closure at every step. We shall also use $\Phi_0^{[x]}h\ge h^{[2^x]}$ pointwise.

**First use of $\Phi_1$.** We have $(\Phi_1 g)(x)\ge A(x)$. Indeed $(\Phi_0 g)(y)=2^{f_1(y)}$ by repeated squaring. Inductively $\Phi_0^{[i]}g$ dominates $y\mapsto 2^{f_i(y)}$ for $i\ge1$. At the successor keep y of the $2^y$ calls, using the previous comparison in the final call to supply the outer exponential. Evaluating at two with $i=x$ proves the assertion.

**Second use.** Write $h=\Phi_1^{[2]}g$. Since $\Phi_0(\Phi_1 g)(y)\ge A^{[y/2]}(2)=d_1(y)$, induction gives $\Phi_0^{[j]}(\Phi_1 g)\ge d_j$ for $j\ge1$. Consequently

$$
 h(x)\ge d_x(2),\qquad h(2)\ge p.
$$

**Third use.** Let $u=\Phi_1 h$. Then $u(x)\ge h^{[2^x]}(2)$. Before the last call the argument is at least $2^{2^x}\ge2x^2$, since h at least doubles each even input. Hence $u(x)\ge h(2x^2)\ge K(x)$. We also have $u(2)\ge p$.

**Fourth use.** At two the next application gives
$$
 (\Phi_1 u)(2)=(\Phi_0^{[2]} u)(2)=(\Phi_0 u)^{[4]}(2).
$$
The first call of $\Phi_0 u$ already gets beyond p. The second therefore performs at least $2^p$ calls of u from two. Its first call of u reaches at least p, and $2^p-1>m$ calls remain. The result strictly exceeds $K^{[m]}(p)$.

Finally $(\Phi_3 g)(2)=(\Phi_2^{[2]}g)(2)$. For any v we have $(\Phi_2 v)(2)=(\Phi_1^{[2]}v)(2)$. To apply this observation twice we need a comparison of **functions**, since an inner call is used away from two. We claim $\Phi_2 g\ge h$ pointwise for $h=\Phi_1^{[2]}g$. At two there is equality. For even $x\ge4$, each application of $\Phi_1$ at least doubles the iterate count as proved above. Hence
$$
 (\Phi_2 g)(x)=(\Phi_1^{[x-2]}h)(2)
 \ \ge\ h^{[2^{x-2}]}(2)\ \ge\ h(x).
$$
For the last inequality, doubling at each call before the last gives an argument at least $2^{2^{x-2}}\ge x$. Each $\Phi_j$ is order preserving by induction comparing paired iterates. We conclude
$$
 H(4)=(\Phi_1^{[2]}(\Phi_2 g))(2)\ge(\Phi_1^{[4]}g)(2)>K^{[m]}(p).
$$

The index $H(t)$ increases strictly with t by the same inflation estimate. The published 61-bit witness starts this block at $t=2\uparrow\uparrow18$, then appends seven copies of M. Thus the gap remains enormous. The same holds for the stronger 61-bit witness in 383 by transitivity.

## Replay and limits

Run the following from the repository root for the finite source and reduction checks.

~~~sh
python3 -BO melo_search.py
python3 -BO small_spines.py
python3 -BO verify_61.py
~~~

The identity, the comparison to all the specified levels and the upper bound are handwritten. The argument does not say all programs shorter than 61 bits fall below w218. The intermediate stage $H(4)$ measures a computation inside its numerical family, with no assertion that the literal spelling of that block fits in 60 bits.
