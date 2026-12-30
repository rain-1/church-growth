# 580. Two successive long jumps in 79 bits

[Executable checks and domain function](../reverse580.py) · [The other argument order](578-branch.md) · [The 75-bit tree](575-root.md) · [Following the surviving argument](579-stream.md)

Can a tree select a distant subtree which then selects another? **Yes.** Exchange the last two operands of the 79-bit step in [578](578-branch.md).

~~~text
K x y   = x                 S x y z = x z (y z)
D x a   = a x               L x     = x S K
G g x   = g (x S K) (g (λa.a x)) x
V n     = n G n n

0001010110000001010111001011000000001011110100111010000011001110000110110101010
~~~

Count the literal BLC source. Supply $N=C_n=\lambda f x.f^{[n]}x$ for free. Use β conversion without η, call by name for weak heads and full normal order for normalization. Write $x\,a^k$ for k trailing arguments, $a_k$ for k copies of a associated to the left, and $a^{[k]}x$ for iteration.

**Theorem.** For $n=20k+4$ with $k\ge1$ the first jump demands a right subtree of height $10k+4$. That subtree demands one of height $5k+3$. Both jumps depend on n. The second subtree diverges in its first few leaves. The full classification is as follows, with $t_1=2$, $t_{i+1}=2^{t_i}$, $u=t_5$, $a=t_{3u-1}$.

| n | Result |
|---|---|
| 0 | $I=\lambda x.x$ |
| 1 | $C_1$ |
| 2 | $C_{t_{a+1}}$ |
| Positive multiples of 20 | Arbitrarily many leading lambdas, no finite normal form |
| All other inputs | No weak head |

At two, **the old tower becomes a height**. The [75-bit tree](575-root.md#the-exceptional-tower-at-input-two) returns $C_a$. Moving the seed to the end of each sibling pair raises the height to $a+1$. The root still cannot enumerate every program.

## The stack geometry

The iteration creates $T_0(x)=N x$ and $T_{h+1}(x)=T_h(L x)\ T_h(D x)\ x$. The root is $T_n(N)$. Fix h and x and put
$$
q_i=L^{[h-i]}x,\qquad r_i=T_{i-1}(D q_i).
$$
The stack is
$$
N\,q_0\ r_1\ q_1\ r_2\ q_2\ \cdots\ r_h\ q_h .
$$
After $N q_0$ number positions from one. The sibling $r_i$ occupies position $2i-1$ and the seed $q_i$ occupies position $2i$. Indices restart on entry to each subtree. Let $Z=C_0$, $M x y=x y x$. The [left-edge lemma](552-fold.md#the-fold-still-chooses-a-program) gives $L^2 N=I$ for $n\ge7$, and L cycles through $I,Z,K,S,M,I$. Thus $q_0$ on the main tree is S, M, I, Z, K according as n is 0, 1, 2, 3, 4 modulo five.

This reversal also preserves the external vertex construction of [573](573-vertex.md). The same modification to the arithmetic as in [578](578-branch.md) suffices since a seed $K^{[4h]}P$ encounters $2h$ arguments along the left edge and $2h$ more on its stack. Here we study the actual root.

## Four traps

A trap is a prefix with no weak head, independent of all later operands. The following calculations assume $n\ge7$.

* **I at the left edge, with $q_1=M$.** The prefix $N I(N(D M)) M$ becomes M followed by n copies of M. Already $M M M$ repeats.
* **M at the left edge, with $q_1=S$.** Put $U x=x S^n$. The prefix $N M U S$ gives $U S U(M U)\cdots=S_{n+1} U(M U)\cdots$. This is precisely the divergent prefix in [575, residue 1](575-root.md#reading-the-first-few-leaves). In detail, $S_i x y=x y(S_{i-2} x y)$ for $i\ge3$, so the prefix reaches $U(M U)\cdots$ and then $S_{n+1} U S S\cdots$. Two uses of that same recurrence produce a head and two operands each with at least two syntactic left-spine arguments over S and U. The [three large operands lemma](575-root.md#a-reusable-divergence-test) applies.
* **$q_2=M$.** Then $q_1=I,q_0=Z$. The prefix $N Z r_1 I$ gives I. Next $r_2=T_1(D M)$ begins with $N A W$ where $A=L(D M)$ satisfies $A x=x(K x)x$ and $W x=x d^n$ with $d=D M$. Now $A W=W(K W)W=d_{2n-1} W$. The first three copies of d give $M M d$, repeating via $M d M$ and $d M d$. Each outer A demands its argument.
* **$r_4$ when $q_4=M$.** This is $T_3(D M)$. Its local seeds begin $Z,C_1,A$. After $N Z r_1 C_1$ the head is $C_1$, which demands the next sibling $T_1(D A)$ when applied also to A. This sibling begins with $N F W$, where $F=L(D A)$ satisfies $F x=x(K x)x(K x)$, and now $W x=x d^n$ with $d=D A$. Again $F W=d_{2n-1} W(K W)$. Already $d d=A A$ loops through $A(K A)A$. F is strict.

This settles main residues 1, 2 and 3. In the remaining two we only need the third and fourth traps.

## The first jump from K

For $n\ge9$ in the K residue put $J=D Z$. Then $q_1=Z$ and $r_1=N J$ appends n copies of Z. The prefix $N K r_1$ skips positions 2 through $n+1$. Position $n+2$ receives the Z's.

* For $n=10m+9$ this position is $r_i$ with $i=5m+6$. Here $q_i=Z$. The subtree has local $q_2=L^{[i-3]}(D Z)=M$ by $L(D Z)=K$ and the cycle, so it diverges.
* For $n=10m+4$, $m\ge1$, the position is $q_i=M$ with $i=5m+3$. The result $M Z^n=Z$ skips $r_{i+1}$ and exposes $q_{i+1}=S$. Then $S r_{i+2} K r_{i+3}$ demands $r_{i+2}$, a tree of height $5m+4$ seeded by $D K$.

Since $L(D K)=I$, that last subtree starts in exactly the same S phase as the main residue zero. Its stack is shorter, so we will check that the second jump actually fits.

## The jump from S

In either S phase the main seed prefix is $S,K,Z,I,M$. Put
$$
U x=x K^n,\qquad W x=x J^n,\qquad E_i=K^{[i]} W .
$$
Here $r_1=U$ and $r_2=N K W J=E_{n-1}$. Thus the stack begins
$$
N S U K E_{n-1}\ Z\ r_3\ I\ r_4\ M\cdots.
$$
The part ending with $E_{n-1}$ gives $U a_n a_{n+1}$ for $a_0=K,a_1=E_{n-1},a_{i+2}=a_i a_{i+1}$. Indeed each S maps the two remaining operands $x,y$ to $y,x y$. Direct induction gives
$$
a_{2i}=E_{n+1-i}\quad(i\ge1),\qquad a_{2i+1}=E_{n-1-i}
$$
through $a_{n+1}$. Let $p=\lfloor n/2\rfloor$. Use $J J=I$ to collapse pairs.

| n | $a_n K^n a_{n+1}$ | Reduced prefix |
|---|---|---|
| $2p$ | $W K^{p-1} E_{p-1}$ | $J K^{p-2} E_{p-1}$ |
| $2p+1$ | $W K^{p+1} E_{p+1}$ | $K_p E_{p+1}$ |

For even $n\ge14$, $J K^{p-2}=K_{p-5}$ since $J K K=Z$ and $J K K K=I$. At ten the result is I, treated separately below. A string of K's gives K at odd lengths and $K K$ at even lengths.

* At $n\equiv1,2\bmod4$, excluding ten, the prefix $K K E_i Z r_3 I r_4$ demands $r_4$. This is the fourth trap.
* At $n\equiv0\bmod4$, $K E_{p-1} Z$ leaves $E_{p-1}$ starting at position 5. Thus position $p+4$ receives n copies of J. It is $q_j$ for $j=(p+4)/2$.
* At $n\equiv3\bmod4$, $K E_{p+1} Z$ similarly selects position $p+6$, which is $r_j$ for $j=(p+7)/2$.

### Finishing the K residue

The K residue reached this S phase only at $n=10m+4$. Odd m gives the fourth trap. For $m=2k$ the second jump lands on $q_{5k+3}=I$ in a tree of height $10k+4$. Here $5k+3$ and the next index both fit, even at $k=1$. The J's cancel in pairs. Thus the next sibling, of height $5k+3$ and seed $D M$, becomes the operator. Its local $q_2=L^{[5k+1]}(D M)=M$, since the first three L steps give $A,C_1,Z$. The third trap proves divergence.

### Odd surviving multiples of five

Here $n=20k+15$ and $j=5k+7$. The jump gives $r_j J^n$ followed by $q_j=Z$ and the remaining stack. The height $h=j-1$ tree seeded at $D Z$ starts with K and $r_1=N J$. The n erasers now skip $2h-1$ internal operands and $n-2h+1$ copies of J. The residual expression before $q_j$ is
$$
(N J)\, J^{2h-1}=J Z^n J^{2h-2}=I
$$
by odd n and $J J=I$. Thus $q_j$ drops $r_{j+1}$ and $q_{j+1}=I$ demands $r_{j+2}$. Its height is $5k+8$, its seed is $D M$, and the third trap applies again.

### The exception at ten

At ten $I E_4$ erases $Z,r_3,I,r_4$. The result $W M=M J^{10}=J$ feeds Z to $r_5=T_4(D S)$. This subtree starts with $N K(N J)$, so ten erasers discard its seven remaining internal arguments and then $Z,S,r_6$. The next seed is K. Now $(N J)K=K Z^{10}=Z$. Thus $Z r_7 Z r_8 I$ demands $r_9$. Here $q_9=L N$ still precedes the five-cycle. The [flow checker](562-front.md) proves $L^2(D q_9)$ divergent at depth one in 2,012 queue events with $q_9$ normalized. The remaining L's and the first leaf iterator all demand this term.

## Why the positive multiples of twenty produce a stream

Now $n=20k$, $k\ge1$, and $j=5k+2$. The selected $q_j$ is Z. Since $Z J^n=J$ for even n, this demands the next sibling $r_{j+1}=T_j(D I)$ with Z as first argument.

Write $B f x y=f(x y)$, $P=D B$, $H x y=x x$. The first two L steps from $D I$ reach B and $L B=B$. Since $j\ge7$, local seeds through $q_5$ are B. The spine starts
$$
N B\ (N P)\ B\ A_2\ B\ A_3\ B\ A_4\ B\ A_5\cdots,
\qquad A_i=T_{i-1}(P).
$$
There are enough arguments for $N B f x_1\cdots x_{n+1}=f(x_1\cdots x_{n+1})$, since the internal stack has $2j=n/2+4$ entries and the external one starts with Z and then positions $2j+2$ through $2n$. Hence $N P$ appends n B's to the **whole** argument beginning $B A_2 B A_3$.

Here $L P=H$ and $A_2=N H t P$ for $t x=x P^n$. Since $H t=K(t t)$ and $H(K z)=K z$, we get $A_2=t t=P_{2n}$. Direct β reduction gives $P_9=P_{13}$ as in [579](579-stream.md#one-sibling-hides-the-next). Thus $P_{2n}=P_{12}$, and
$$
P_{12}\,a\,b\,c\,d\,e=a\,B\,b\,c\,(d e).
$$
Consequently
$$
B A_2 B A_3 B A_4 B A_5
=P_{12}(B A_3) B A_4 B A_5
=A_3(B B)A_4(B A_5).
$$
The third sibling really is demanded.

Now $L H=S S$ and $L(D H)=\Delta=\lambda x.x x$. The subtree $A_3$ starts
$$
N(S S)\ (N(D H))\ H\ w,\qquad
w=N\Delta\ (N(D^2 H))\ (D H).
$$
For any f, $S S f H w=H w(f H w)=w w$. To see why w produces arbitrarily many leading lambdas, put $v=N(D^2 H)$. The first self-application gives $v v=(D H)_{2n}$. The first pair $(D H)(D H)$ reduces to $H H$, which unfolds literally as $\lambda y.H H$. Any finite application preserves arbitrarily many leading lambdas, including all the further self-applications and the remaining stack. Therefore these roots reach weak heads but have no finite normal forms.

## Small inputs and two reused numerical calculations

At zero and one direct normalization gives the first two entries of the table. The flow checker applied to the literal source at 4, 5 and 6 excludes weak heads at depths 4, 5 and 5, in 1,117, 1,921 and 670 events respectively.

**Two.** Here $N=C_2$, $d=D N$, $f x=x(x(K x))$, $w x=x d d$. The main spine begins $N Z r_1 C_1 r_2 N=r_2 N$. Since $L d=f$ and $N(D d)=w$, this is
$$
N f w\, d\, N=f(f w)\,d\,N=C_a\, d\, N.
$$
The [input-two identity of 575](575-root.md#the-exceptional-tower-at-input-two) gives $f(f w)=C_a$. Each d maps $C_m$ to $C_{2^m}$. Iterating it a times from N gives $C_{t_{a+1}}$.

**Three.** Here $N=C_3$, $d=D N$, $v=D d$, $Y x=x(x(x(K x)))$, $F x=x N(K x)$. The main seeds begin $I,K Z,L N,N$. The prefix through $L N$ gives I, leaving $r_3 N$. We have $L d=Y$, $L Y=S$ and $L v=F$. Its local second sibling is
$$
N F (N(D v))\,v=K C_e
$$
because [579](579-stream.md#two-enormous-numerals-are-hidden-in-the-answer-at-three) proves the same expression before the final v equals $K(K C_e)$ for a positive e. Thus
$$
r_3 N=N S(N(D Y))\,Y\,(K C_e)\,d\,N
=C_e\,Y\,Y\,Y\,(C_e C_e)\,d\,N .
$$
Indeed the two-seed S recurrence starting at $Y,K C_e$ gives $C_e,C_e,C_e C_e$ next. Already $C_e Y Y$ diverges, since the flow checker certifies $Y Y$ at depth one in 63 events and every outer Y is strict. An astronomically large inner normalization is compatible with a divergent root.

## Replay and limits

Run **python3 -B reverse580.py**. The checks include exact source bits, flow certificates, the stack lemma, period equalities and marked sibling calculations through several cycles. The unbounded arguments are handwritten. The function **outcome(n)** classifies the root without constructing the giant numerals.

The two successive jumps use the **same n** as a skip count both times. The intermediate subtree turns n into a half-length skip by pairing erasers in the S recurrence. The second subtree has already landed in a fixed trap. This proves an internal two-stage selection mechanism in a source that still fails to enumerate. Whether a different step can keep producing a new usable count at each selection remains open.
