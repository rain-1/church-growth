# 387. An extra five bits can lose a diagonal

Replace the Church two in Gustavo Melo's [49-bit entry](https://wiki.bbchallenge.org/wiki/Lambda_Calculus#Champions) by three, then by four. Also try placing the numerical operator in the other half of the source. In increasing order of **actual full normal-form sizes** the five sources go

$$
\boxed{54\ \text{bits}\ <\ 49\ \text{bits}\ <\ 53\ \text{bits}\ <\ 59\ \text{bits}\ <\ 57\ \text{bits}.}
$$

For the seed substitution alone there is an infinite pattern. Increasing an even seed by one always loses. Increasing it by two always wins, with a large quantitative gap. An intermediate term alternates between a number and a program for computing a number. The final instructions do radically different things in the two cases. At 57 bits a rearrangement gets two successive uses of the same high-level iteration.

These are handwritten inequalities. [The finite checker](../alt_ticks.py) replays the source reductions. There is no claim of optimality or historical priority for the variants.

## One family, two roles

Use full β-normalization without η and positive-index BLC. Application associates to the left. Write $C_m=\lambda f x.f^{[m]}x$ with brackets for iteration. A literal answer $C_p$ costs $5p+6$ bits in the unshared tree. For each integer $m\ge2$ define

~~~text
M = Cₘ
T = λa b.b a M
L = λx.x (x T)
Wₘ = (λu.u u) L
~~~

Expand these definitions in place. M costs $5m+6$, T adds 13 bits, L adds 10 and the outer self-application adds 10. The sources are

~~~text
49  0100011010000110011000000101101100000011100111010
54  010001101000011001100000010110110000001110011100111010
59  01000110100001100110000001011011000000111001110011100111010
~~~

Put $D=T T$. It acts by $D x\to_\beta^* x T M$. The whole opening takes eleven head β-contractions independently of the seed. Each line below contracts one complete head call, with L taking one step and T taking two.

~~~text
Wₘ  →  L L
    →  L (L T)
    →  L T (L T T)
    →  T D (L T T)
    →  L T T D M
    →  T D T D M
    →  T D M D M
    →  M D M D M
~~~

Two more steps give $(D^{[m]} M) D M$. We need to know what survives after m applications of D.

## A number after every second call

For fixed m put $P_j=T^{[j]}M$. Define functions on integers at least two by

$$
 p_0(x)=x^m,\qquad p_{j+1}(x)=p_j^{[x]}(m),
 \qquad E_m(x)=m^x,\qquad b_m(t)=m^{p_t(m)}.
$$

Then $P_j C_x\to^* C_{p_j(x)}$. At level zero use $C_u C_v\to^* C_{v^u}$ for positive indices. At the next level $T P_j C_x\to^* C_x P_j M\to^* P_j^{[x]}M$, a finite iteration of the preceding operation. These reductions prove existence of a numeral by induction. They do not require a separate normal-form computation for each partially applied operator.

The first application of D to $C_t$ returns $P_t$. The second reads that program back as a number. For $t\ge1$,

$$
 D P_t\to^* P_t T M\to^* M P_{t-1} M M
 \to^* (P_{t-1}^{[m]}M) M\to^* C_{b_m(t)}.
$$

The **two trailing arguments** in the source are D and M. When they meet a numeral $C_q$ with q even, they start another $q/2$ pairs of calls. When they meet $P_q$, for $q\ge2$, they perform the much shorter operation

$$
 P_q D M\to^* P_{q-1} T M M M\to^* C_{E_m^{[2]}(b_m(q-1))}.
$$

Thus with $r=\lfloor m/2\rfloor$ and $q_m=b_m^{[r]}(m)$ the exact result of $W_m$ is $C_{w_m}$, where

$$
\boxed{
w_m=
\begin{cases}
 b_m^{[q_m/2]}(m),&m\text{ even},\\[2pt]
 E_m^{[2]}(b_m(q_m-1)),&m\text{ odd}.
\end{cases}}
$$

In the first case $q_m$ is even since it is a power of an even integer. Normalization holds in both cases for every finite seed.

## Comparing different bases

Write $p_{m,j}$ to expose the base. On arguments at least two these functions are strictly increasing and at least squaring. For the latter, iterating a function at least squaring x times from m gives at least $2^{2^x}\ge x^2$. Both properties follow by induction on j. Raising m increases the value weakly by comparing iterations with ordered starting values. At the base argument itself,

$$
 p_{m,j+1}(m)\ge p_{m,j}(m)^2\ge p_{m,j}(m)+2.
$$

Consequently $b_m$ increases with its input by a factor at least two per step and increases weakly with m. Also $p_{m,t}(m)\ge4+2t$, so $b_m(t)\ge8t$ and $b_m(t)>2^t$ for $t\ge2$.

**Changing the base costs two levels.** For $k\ge2$, $m=k+1$ and $t\ge1$ we claim

$$
 b_m(t)+2\le b_k(t+2).
$$

First prove $p_{m,j}(x)+1\le p_{k,j+1}(x+1)$ for $x\ge2$. At zero,
$x^{k+1}\le k^{(k+1)x}<k^{k^{x+1}}=p_{k,1}(x+1)$.
Here $(k+1)x<k^{x+1}$ starts at $x=2$ and persists since the right side grows by a factor of k. For the induction, start the larger iteration one step early. Its first value $p_{k,j+1}(k)$ is at least $m+1$ since $p_{k,1}(k)=k^{k^k}\ge k+2$. Then apply the previous comparison x times, keeping the one-unit lead.

Now $p_{k,t+1}(k)\ge k^{k^k}\ge m+2$. Two applications at k therefore give

$$
 p_{k,t+2}(k)\ge p_{k,t+1}(m+2)
 \ge p_{k,t+1}(m+1)^2\ge(p_{m,t}(m)+1)^2.
$$

The middle step uses the fact that increasing the argument by one at a positive level performs one more application of a map at least squaring. Finally $k^2\ge m$ and $k^{(a+1)^2}\ge k\,m^a\ge m^a+2$ for $a\ge1$. This proves the claim.

## Why the odd seed loses

Take $k=2r$, $m=k+1$ and $b=b_k$. Initially $m+2\le b(k)$. By the two-level bound, every application of $b_m$ can now be matched by one of b while preserving a two-unit lead. Thus

$$
 q_m+2\le b^{[r+1]}(k),\qquad
 b_m(q_m-1)\le b^{[r+2]}(k).
$$

On this domain $E_m(x)\le b(x)$ because $m\le k^2$ and $p_{k,x}(k)\ge2x$. Hence $w_m\le b^{[r+4]}(k)$. The preceding even seed gets $q_k/2\ge8^r r>r+4$ iterations, proving $w_{k+1}<w_k$.

## How much the next even seed gains

Keep $k=2r$ and b as above. Write $Q=q_k$. The next even seed $k+2$ gets $q_{k+2}\ge b(Q)$ since it has an additional application and a larger base. Therefore

$$
 w_{k+2}\ge b^{[(b(Q)-Q)/2]}(w_k).
$$

The count is a positive integer. Already $b(Q)\ge8Q$.

For the wiki source, $A=q_2=b_2(2)=2\uparrow\uparrow6$. Indeed $p_{2,1}(x)=2^{2^x}$ and $p_{2,2}(2)=p_{2,1}(16)$. Thus $w_2=b_2^{[A/2]}(2)$ and the 59-bit source gets at least $(b_2(A)-A)/2$ further applications of this same diagonal **after reaching the 49-bit index**. In particular if $N=5w_2+6$ is the wiki program's full normal-form length,

$$
 |\operatorname{nf}(W_4)|>2^{2^N}.
$$

Indeed $w_2\ge16$, so the first of the many extra applications exceeds $2^{w_2}>N$. The next two suffice for the displayed bound.

## Turning the source around

Now fix $M=C_2$, retaining $T,D$ and $b=b_2$. Put T on the **left** of the outermost application, with a short duplicator on the right. The two forms that matter here are

~~~text
S = (λx.x (x T)) (λu.u (u u))
01000110011000000101101100000011100111010000110011010
R = (λx.x T x)   (λu.u (u (u u)))
010001011000000101101100000011100111010100001100110011010
~~~

Write $J=T D$, so $J x\to^*x D M$. The right argument of S sends T to J. In R the right argument sends T to $T J$, which applies that same argument to J and then supplies M. Therefore

$$
\begin{aligned}
S&\to^*J(J J)\to^*D D M M\ D M,\\
R&\to^*J(J(J J)) M\to^*D D M M\ D M\ D M\ M.
\end{aligned}
$$

The common prefix $D D M M$ reaches seven consecutive M's in 16 head β-steps. For example $D D M M\to^*M T M M M M$, and the first four terms $M T M M$ reduce to $M M M M M$. Counting from the sources, the finite checker reaches the two complete spines with seven initial M's after 27 and 29 steps respectively.

Let $B=2^A=2\uparrow\uparrow7$. Every pair of arguments D and M following an even numeral of index t replaces its index by $b^{[t/2]}(2)$. Thus the 53-bit S and 57-bit R have respective numeral indices

$$
 s=b^{[B/2]}(2),\qquad z=2^{b^{[s/2]}(2)}.
$$

Certainly $w_2<s$. For the 59-bit source $q_4=b_4^{[2]}(4)\ge b(A)>2^A=B$, so $s<w_4$.

The comparison in the other direction uses the two-level bound twice. It gives $b_4(t)+4\le b(t+4)$. Applying it to both stages of the 59-bit computation,

$$
 q_4+4\le b^{[2]}(8)\le b^{[3]}(2),
 \qquad w_4+4\le b^{[q_4/2]}(8)\le b^{[q_4/2+1]}(2).
$$

But $s\ge b^{[4]}(2)\ge8\,b^{[3]}(2)$. Consequently $s/2\ge q_4/2+4$, enough for the 57-bit program to reach $w_4$, call b at least three more times and exponentiate again. This proves $w_4<z$ and completes the five-program comparison.

## Inserting the new cases into [386](386-melo.md)

The notation in 386 uses $F=b_2$, $G_2(t)=F^{[t/2]}(2)$ on even t, $G_3(t)=G_2^{[t]}(2)$ and $A_j=2\uparrow\uparrow j$. Our S is its **Right3**. The combined order of numeral indices in this interval is

$$
 \mathrm{Right3}<\mathrm{Diagonal}<w_4<z<\mathrm{Right4}.
$$

Indeed 386 places Diagonal below $G_2(6 A_{33})$. For $t\ge1$, $p_{2,t}(x)\ge2^x$ by the squaring bound on the preceding row. Therefore $p_{2,t+1}(2)\ge2^{p_{2,t}(2)}$. Starting at $p_{2,1}(2)=16$ gives $q_4\ge b(A)>6 A_{33}$. Thus $w_4\ge G_2(q_4)$ beats Diagonal.

At the upper end $G_2^{[2]}(2)=w_2>A_7$, since $G_2(2)=A_6$ and even two applications of F to two already exceed $A_7$. So $G_2^{[3]}(2)\ge s+2$, using strict increase and evenness. Hence

$$
 G_3(4)=G_2^{[4]}(2)\ge G_2(s+2)=F(G_2(s))>2^{G_2(s)}=z.
$$

Right4 outputs the still larger index $G_3^{[2]}(A_9)$. The 57-bit R is a useful way to see the effect of using a computed answer a second time, even though moving the parentheses again can buy much more.

## Replay

~~~sh
python3 -BO alt_ticks.py
~~~

The script uses the closed-head β-reducer in [verify_61.py](../verify_61.py). It checks the five source literals, the eleven- and thirteen-step reductions for $2\le m\le32$, the identities used to read both kinds of intermediate state for $2\le t\le8$, and the two reversed spines. It does not evaluate the huge outputs. The all-seed theorem and inequalities above are handwritten.
