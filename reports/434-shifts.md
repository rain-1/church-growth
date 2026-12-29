# 434. The first large shift inside wrapper 14

~~~text
0100011010000110011000000001111001110011100111010
(λu.u u) (λx.x (x B))
B a b c = a (b (b (b c)))
~~~

Call-by-name reaches a lambda by [427](427-composition.md). Full β-normalization without η is open. The shortest remaining suffix of [430](430-suffixes.md) is $A^2 Z^3$. Its next expansion has nine nonempty segments. Six follow from 430, one more is proved here and **two remain**. This count is internal to one of the original five open suffixes.

## Reaching the new segments

Use composition words as in [429](429-separator.md). A neutral N always carries the separate obligation to normalize its operands. Use juxtaposition for word composition and parentheses for application where needed. Write

$$
 D(u)=B\,u,\quad F_u(t)=u\,t^3,\quad
 \Phi_u(t)=D(F_u^{[3]}(t)),\quad H_j=D^j(N).
$$

Thus scanning $D(u)$ on t gives $F_u(t)$. The names below agree with 430. Here R denotes a **word**. We write out ‘rigid’ for the property used in 432.

$$
 R=B H_3^3,\quad L=D(R),\quad X=D^2(R),\qquad
 V=B(D^3(R))^3,\quad A=D(V),\quad Z=D^2(V).
$$

Scanning $A^2 Z^3$ on N gives $F_V^{[2]}(F_A^{[3]}(N))$. The only new segment is $V^2 A^3$, whose scan gives $\Phi_X^{[2]}(F_V^{[3]}(N))$. Open the two marked layers using the rule from 430. The first produces prefixes ending in the next marker of the form $X^c$. The second drops each surviving X to L and puts three X's on the right of any nonempty L run. Expanding the last marker $F_V^{[3]}(N)$ puts $V^3$ before its first neutral. The nonempty segments are exactly the suffixes of $L^3 X^3 V^3$. The [finite check](../semantic_suffix.py) performs both marker passes, including the shorter pieces between neutral boundaries.

Set $Q_0=N$, $Q_{k+1}=\Phi_X(Q_k)$ and $W=F_L^{[3]}(Q_3)$. The three demands with L scan to $F_R^{[t]}(W)$ for $1\le t\le3$.

## A carrier of shifts

Take any carrier C between rigid heads and all normalizers as in [432](432-semantic.md). Put $T_n=E^n(C)$ where $E(A)=A\to A$. Each $T_n$ for $n\ge1$ is a monoid under composition. Say f admits shift s if for some threshold and every n above it,

$$
 f:T_n\to T_{n+s},\qquad s\ge0.
$$

Write $\Sigma$ for the union over finite shifts. It contains the rigids and is contained in the normalizers by testing on a fresh variable. Composition adds witnesses. A shift is a sufficient type, possibly one of many.

Every licensed word of 430 has shift zero. To see this, induct on the licensing stages. Applying a terminal block ends first in a reset, so any input from $T_n$ is saved as a normalizable operand. The rest returns a composition of earlier blocks, each belonging to $T_n$ for large n by its zero shift at $n-1$. The argument is uniform in the decorated neutral. In the other rule the block returns a composition of earlier blocks and copies of the input, again in $T_n$. The threshold can be increased at each finite stage. In particular all $H_j$ are licensed.

B has shift one. If $f,g\in T_n$ for $n\ge1$, then $B f g=f\circ g^3\in T_n$. Hence R has shift one. R also sends $\Sigma$ into $E(\Sigma)$. Indeed $H_3$ preserves $\Sigma$ by the explicit rule $H_3(t)=H_2\,t^3$ and closure under composition. For $f\in\Sigma$, $B f$ preserves $\Sigma$ by the same argument.

## A whole family with one L

For $1\le k\le3$ let $J_k=F_X^{[3]}(Q_{k-1})$. Each $J_k$ is licensed. For $k=1$ its blocks end in N. For $k=2,3$ split it into $X^i Q_{k-1}$ blocks. They act by

$$
 t\mapsto F_L^{[i]}(F_X^{[3]}(Q_{k-2})\,t^3).
$$

This is a concatenation of copies of t and $L^a X^b Q_{k-2}$ blocks. When the last marker is N these are terminal blocks. When it is $Q_1$, one more scan of such a block on an arbitrary argument gives copies of that argument and the licensed terminal blocks $R^a L^b X^c N$ of 430. This is precisely the second licensing rule. The same calculation shows $J_k$ preserves $\Sigma$ for $k=2,3$, since these licensed blocks belong to $\Sigma$.

On input with shift s the action of L has shift $1+3s$, and the action of $Q_k=D(J_k)$ has shift $3s$. Thus $F_L^{[b]}(Q_k)$ preserves $\Sigma$ for **any** finite b. Scanning $L X^b V^k$ on N gives $R(F_L^{[b]}(Q_k))^3$ as a word. Evaluate this composition on a fresh rigid. The three inner copies stay in $\Sigma$, then R returns a member of $E(\Sigma)$, which normalizes. The fresh-variable test proves the word normalizes, hence the original segment does too. This settles $t=1$.

## Two steps into t = 2

Write P for the composition $R W^3$, and set $x_0=N$, $x_{i+1}=P(x_i)$. The next word is $R P^3$, so a sufficient target is to put $x_3$ in $\Sigma$ or another carrier on which R acts safely.

First $x_1$ is licensed. To see why, decompose W into $L^j Q_3$ blocks. Acting on t, each yields copies of t and blocks $R^a X^b Q_2$. Each such block sends licensed arguments to licensed words. Before its R's the action gives copies of the argument and licensed $L^e X^f Q_1$ blocks. The action of R wraps the result after finitely many insertions of $H_2$ and repetitions. Consequently any finite sequence of these blocks ending in N is licensed by the terminal rule. Starting on N, the three scans of W produce concatenations of just such sequences. The final R preserves licensing.

Next $x_2=D(M)$ where $M=F_{H_2}^{[3]}(W^3(x_1))$. Apply the affine rules to the 40 letters of W, three times from right to left starting with shift zero. Then multiply the result by 27 for the three $H_2$ insertions with tripling. This gives a witness d for M,

~~~text
606520647953772565917702214460224703656997449566640101351
~~~

Thus $x_2$ sends a shift s to a shift $d+3s$. Every finite power of $x_2$ preserves $\Sigma$. This integer witnesses a shift in a typing argument. The output size remains unknown.

Where does the proof break? The rightmost three $Q_3$'s in W preserve $E(\Sigma)$ because $J_3$ preserves $\Sigma$ and $E(\Sigma)$ is a composition monoid. The next L takes $y\in E(\Sigma)$ to $R\circ y^3$, for which we have only $\Sigma\to E(\Sigma)$. The next $Q_3$ would have to iterate that heterogeneous arrow. We have no inclusion that licenses the iteration. This leaves $L^2 X^3 V^3$ and $L^3 X^3 V^3$ open.

## Checks

~~~sh
python3 -BO remaining49.py
python3 -BO semantic_suffix.py
python3 -BO semantic_blocks.py
~~~

The first two scripts check the source, reductions, finite marker sets and affine calculation, with small literal controls. The general automatic search of 432 independently finds an iteration proof for R in meet mode with one cyclic vertex. It misses V at the same settings. The unbounded shift and licensing arguments above are handwritten.
