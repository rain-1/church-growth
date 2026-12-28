# 369. The three-copy swap enters on the other parity

Keep the input convention of [368](368-swap.md), with $c\ge3$ copies and $t\ge2$.

~~~text
H g a b y = y g … g b a y     (c copies)
P m       = m H m m m m
68 bits     00010101010110000000000101010101011011110111101111011011101010101010
~~~

Put $M=C_t$, $X_0=M$, $X_{i+1}=H X_i$, $E=X_1$, $T_i=E^{[i]}E$, and $u_1=t$, $u_{j+1}=t^{u_j}$. A string $M^c$ means c arguments. We use call-by-name head β-reduction. The prefix arrow and opaque E convention of 368 apply here too.

**Results.** For every $c\ge3$ and every even base t, $T_i M M M$ has no weak head normal form for every **positive even** i. This proves divergence of $X_2 M M M$ for every even copy count. In particular it settles input two of the **75- and 89-bit swaps**. For the canonical **68-bit** program the entrance index is instead always odd. On every positive input from two it reaches the same form of prefix $T_3 M M M$, with base and waiting arguments depending on the input. Its ultimate behavior remains open.

## A descent that leaves the third argument intact

Use $R=u_{c+1}, N=u_{c+2}, K=u_{2c+1}$ and $L=u_{2c+2}$. As in 368, fix $i\ge2$, $A=T_{i-2}$ and $F_p=(E A)^{[p]}M$. Then

$$
\begin{aligned}
 T_i M M M &\leadsto F_N M,\\
 F_p z &\longrightarrow z\,M^c\,F_{p-1}\,A\,z,\\
 F_p M &\leadsto (F_{p-1}^{[R]} A)\,M,\\
 F_p M &\leadsto A\,M^c\,F_{p-2}\,A\,A\,M^c\,F_{p-2}\,A\,(F_{p-1} A)
                       \qquad(p\ge2).
\end{aligned}
$$

The second and third lines require $p\ge1$. The last opens all R copies outside first, retaining two blocks. Since $c\ge3$, we get the next prefix $T_{i-2} M M M$ immediately. This decrement works at odd bases too.

For $i=2$, the last line instead starts with $E M^c=C_K$ after one opening. The prefix is now

$$
 C_K\,F_{N-2}\,E\,E\,M^c .
$$

For $q>0$ the prefix $C_K F_q E$ is $F_q^{[K]} E$. Opening K copies gives $E M^c F_{q-1} E E M^c\ldots$ since $K\ge2$. Hence the prefix with q is restored with $q-1$. At zero we have $C_K M E E M^c =_\beta T_L M^c$. For even t, L is even. This proves the cycle. Notice how the extra copy changes the inner countdown from steps of two to steps of one.

## The canonical entrance

At height two the head is $M E^c M M M$, or $T_t E^{c-2} M M M$. For any $i\ge1$, the surplus E's disappear by

$$
\begin{aligned}
 T_i E E &\longrightarrow E M^c E T_{i-1} E =_\beta T_{K+i-1} E,\\
 T_i E M M M &\longrightarrow M^{c+1} E T_{i-1} M M M =_\beta T_{R+i-1} M M M .
\end{aligned}
$$

The entry index is exactly $t+(c-3)(K-1)+(R-1)$. For even bases it has the parity of c. For odd bases it is always odd. In particular $c=3$ gives $t+R-1$, which descends to three, for both parities of t. Treating the first $E$ in $T_0=E$ as one iteration would change this answer by one and give a false divergence proof.

At three copies every $h\ge3$ reaches $X_2 M M M$ in $2h-1$ raw head moves. To see it, after two moves the prefix is $X_{h-1} A X_{h-1} M M M$, with $A=X_{h-1}^{[t-1]}X_{h-1}$. Two further moves give $X_{h-2} B X_{h-2} X_{h-1}$, with $B=X_{h-2}^{[t-1]} X_{h-2}$. The fifth exposes $X_{h-1} X_{h-3} X_{h-3} X_{h-3}$. Now the prefix $X_j X_{j-2} X_{j-2} X_{j-2}$ becomes $X_{j-1} X_{j-3} X_{j-3} X_{j-3}$ in two moves when $j\ge3$. At $j=2$ stop. This is a prefix result. If the smaller call ever returns a lambda, the deferred arguments can change its answer.

## A 79-bit program that really does enter the cycle

At three copies use

~~~text
λm.(λe.m e e) (H m) m m m
~~~

Its body on input t is exactly $T_t M M M$. It diverges on every positive even input. This gives a small way to test a prover on both sides of the parity distinction. The canonical 68-bit source is different.

## The odd entrance at even bases

Specialize to $c=3$ and t even. Let $G(Z)=Z M M M$, $B=T_1$, $D_j=E^{[j]}M$, $W=D_{N-1}$ and $V=W^{[N-1]}M$. In the calculation for $T_3$ we have $A=B$, and $G(B)\leadsto D_N M = (E W) M$. The final line of the descent therefore gives

$$
 F_p M \leadsto G(B)\,F_{p-2}\,B\,B\,M^3
        \leadsto F_{p-2}\,M^3\,M\,W\,F_{p-2}\,B\,B\,M^3 .
$$

At $p=2$ retain the intermediate prefix $G(B)\,M\,B\,B\,M^3$. It reduces as follows.

$$
\begin{aligned}
 G(B)\,M\,B\,B\,M^3
 &\leadsto (W^{[N]}M)\,B\,B\,M^3\\
 &\leadsto G(B)\,V\,D_{N-2}\,B\,B\,M^3\\
 &\leadsto G(V)\,M\,W\,V\,D_{N-2}\,B\,B\,M^3 .
\end{aligned}
$$

[371](371-pairs.md) proves that the enormous call $G(V)$ returns an even numeral. It also simplifies the resulting prefix. The obstruction is the next encounter with B, since $G(B)$ itself has just one remaining binder. We have no inference from the failure of a sufficient rule to either termination or divergence.

## Replay

[The classifier](../hydra_swap.py) distinguishes the two entrances. [The table](../results/hydra-swaps.csv) has one row per swapped two-slot program through 100 bits. The last verdict column applies to the even ladder, not to the canonical input. [The tests](../test_hydra_swap.py) replay the height descent directly and inject small numerical exponents into the E rule for copy counts three through eight. This is a handwritten argument, separate from the project's Lean results.

~~~sh
python3 hydra_swap.py > /tmp/swaps.csv
diff results/hydra-swaps.csv /tmp/swaps.csv
python3 -m unittest test_hydra_swap
~~~
