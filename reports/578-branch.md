# 578. A 79-bit jump, a tower at three and the last surviving argument

[Reduction checks](../branch578.py) · [The 75-bit root](575-root.md) · [The old vertex compiler](573-vertex.md) · [Other selectors](576-selector.md)

The [75-bit tree](573-vertex.md) can contain an arbitrary program. At the addresses used by its compiler the root discards all the right subtrees it might have selected. Can four bits repair that? Put the current seed x between the two recursive results. This doubles the number of arguments waiting along the left edge.

~~~text
K x y   = x                 S x y z = x z (y z)
D x a   = a x               L x     = x S K
F g x   = g (x S K) x (g (λa.a x))
P n     = n F n n

0001010110000001010111001011000000001011110100111010000011010011100001101101010
~~~

Count the literal BLC source. As usual the free input is $N=C_n=\lambda f x.f^{[n]}x$. Use call by name for weak heads and full normal order for normal forms. All equations use β alone. A **stream of lambdas** means the term can expose arbitrarily many leading lambdas, so it has a weak head and no finite normal form.

**Theorem.** This program really does demand a subtree about halfway down the tree on the old compiler's inputs. But it fully normalizes exactly at inputs 0 through 3. Its largest strict Church answer occurs at 3. For $f(m)=m^{3m}$ the answer is
$$
\boxed{C_{f^{[26]}(3^{3^{27}})}} .
$$

| Input | Result |
|---|---|
| 0 | $I=\lambda x.x$ |
| 1 | $\lambda a.a\, C_1$ |
| 2 | $C_4$ |
| 3 | The numeral above |
| 4 | One lambda, then weak-head divergence in the body |
| 5, 6 | Weak-head divergence |
| $n\ge7$, multiple of 10 | Stream of lambdas |
| All other $n\ge7$ | Weak-head divergence |

The address mechanism failed in an interesting way. An early argument can erase nearly half a tree, yet a *second* small computation can decide the outcome without inspecting the remaining height. We give the jump and the exceptional numeral first. The proof of completeness follows them.

## The jump

Write $T_h(x)$ for the tree produced by $h$ steps with N at its leaves.
$$
T_0(x)=N x,\qquad T_{h+1}(x)=T_h(Lx)\ x\ T_h(Dx).
$$
Thus $P N=T_n(N)$. This tree retains the universal vertex construction. At height h, the seed $K^{[4h]}Q$ suffices for arbitrary Q. The h left steps use $2h$ arguments and the alternating seeds and siblings use $2h$ more. On the first of these, N iterating a constant function gives the same answer as applying it once. In the [self-description proof](573-vertex.md), simply compute $4h$ in place of $3h$ before passing the arithmetic code to itself. This observation still takes a vertex externally.

For a tree of height h with seed x put $q_i=L^{[h-i]}x$ and $r_i=T_{i-1}(D q_i)$. Its whole spine is
$$
N\,q_0\ q_1\ r_1\ q_2\ r_2\ \cdots\ q_h\ r_h .
$$
After $N q_0$ number the positions from 1. Thus $q_i$ is odd and $r_i$ is at $2i$. On the main tree, $L^2N=I$ for $n\ge7$ by [the two-seed recurrence](552-fold.md#the-fold-still-chooses-a-program), and L cycles through
$$
I,\quad Z=C_0,\quad K,\quad S,\quad M=\lambda x y.x y x,\quad I.
$$

On the addresses $n\equiv4\bmod5$, $n\ge9$, we have $q_0=K,q_1=Z$. Thus $N K Z$ skips positions 2 through $n+1$. Then Z skips position $n+2$. **Position $n+3$ is in charge.**

* At $n=10k+9$ this is $r_j$ for $j=5k+6$, with $q_j=Z$.
* At $n=10k+4$, $k\ge1$, this is $q_j=S$ for $j=5k+4$. The new head is $r_j\,r_{j+1}\,(q_{j+1}\,r_{j+1})$ before the remaining suffix.

In both cases the subtree entered has height $j-1$. Its own $q_2$ is M, since $L(DZ)=K$, $L(DS)=M$ and the cycle has period five.

**Why M in this position is fatal.** In any tree with $q_2=M$ and $n\ge2$ the prefix is
$$
N Z I\ (N(D I))\ M\ T_1(D M).
$$
The first three terms give I, and $N(D I) M$ gives M followed by n copies of I, hence I. Write $A x=x(K x)x$. The next tree begins with $N A(D M)$ since $L(D M)=A$. Now $A(D M)=M M$ and $A(M M)$ loops. Indeed $M M u=u M u$, so with $u=K(M M)$ we get
$$
M M u(M M)\ \longrightarrow^*\ M M u(M M).
$$
Every additional A demands its argument. This trap is independent of every later sibling.

## Why input three is so large

Here use $N=C_3$ and the following local names.
~~~text
T x y = y (x y)          R x = x (x (x (K x)))
U x   = x N (K x)        V = D(D N)
~~~

The main seeds from the left are $I,K Z,T,N$. Thus the root reduces to $r_2 N r_3$. Since $L(D T)=I$,
$$
r_2=T_1(D T)=T(D T)(D T)(D T)=T(T(T T)).
$$
The key open identity, before substituting the numeral, is
$$
r_2 a = a(a(a(T a))).
$$
Hence $r_2 N$ iterates $T N$ exactly $3^3=27$ times. In particular **the next operator uses N again**. It acts by $x\mapsto x(N x)$.

For the other operand $L(D N)=R$ and $L R=S$. Therefore
$$
r_3=N S R\ (N(D R))\ (D N)\ T_1(V)=C_{27}\,T_1(V).
$$
To see the last equality put $u=N(D R),v=D N$. The S recurrence gives $R a_3 a_4$ where $a_0=u,a_1=v,a_{i+2}=a_i a_{i+1}$. Here $a_2=N R$ since $R N=K N$ and $R(K N)=N$. Hence $a_3=K N$ and $a_4=N$, giving $N N=C_{27}$.

Finally $L V=U$. Expanding the first of three U steps gives
$$
U V=V N(K V)=(K V)N N N=V N N=N N N N=:H.
$$
Positive Church numerals satisfy $C_p C_q=C_{q^p}$ and $C_p(K z)=K z$. Thus $H=C_{3^{3^{27}}}$, $U H=K H$ and $U(K H)=K(K H)$. One sibling consumes one binder. This gives $T_1(V)=K H$ and $r_3=C_{27}(K H)=K H$.

The first $T N$ removes the K. Every further step sends $C_m$ to $C_m(N C_m)=C_{(m^3)^m}$. There are 26 such steps. In fact for any $b,h\ge1$ this same prefix satisfies
$$
r_2 C_b(K C_h) = C_{g_b^{[b^3-1]}(h)},\qquad g_b(m)=m^{bm}.
$$
Here $r_2$ is held fixed from input three. Only the two arguments supplied to that local program vary.

## Closing the other residues

The first three small results are direct normalizations. At input four the source reaches a lambda. Apply it to a fresh atom to test the body. The [lazy flow prover](562-front.md) excludes a weak head. On the literal trees expanded by the displayed recursion the proof uses depth 4 and 838 queue events for this check, then depth 3 and 1,372 and 579 events at five and six. No timeout is used as evidence.

For $n\ge7$ the following cases use only the left cycle.

* At residue 3 the main $q_2$ is M. Apply the trap above.
* At residue 2 the prefix $N I M\ (N(D M))\ S$ becomes S applied to n copies of M and then another operand. Already $S M M M$ reaches $M M(M M)$ and then the self-loop $M M M$ with an extra operand.
* At residue 1 the prefix is $N M S\ (N(D S))$. The following second trap applies.

**The M trap.** Write $S_j$ for j copies of S associated to the left. With $a=S(M S)$ and $b=M(M S)$, the displayed prefix reaches $S_{n+2}\,a\,b$ with additional arguments. Indeed $M^{[n]} S\,u$ gives $S\,u\,S\,(M S)\cdots(M^{[n-1]} S)$. Now $u=N(D S)$ appends n copies of S to $M S$. For $j\ge3$ the S rule gives $S_j x y=x y(S_{j-2} x y)$ by induction. Put $X_j=S_j a b$. Then
$$
X_j=a b X_{j-2}=X_{j-2}(b X_{j-2})(S(b X_{j-2})).
$$
The flow prover certifies divergence of $X_3,X_4$ at depth one in 510 and 492 events. Each further step demands a previous divergent case. This proves the claim without any upper bound on the run of S's.

### Multiples of five

Here $n\ge10$ and the main spine starts
$$
N S K\ (N(D K))\ Z\ r_2\ I\ r_3\ M\ r_4\ S\cdots.
$$
The part ending at Z gives $a_n$ for $a_0=N(D K),a_1=Z,a_{i+2}=a_i a_{i+1}$. The term $a_2$ is Z with n copies of K. For even n this gives K and the recurrence reaches I,I at indices 6,7. For odd n it gives $K K$ and from index 5 cycles through $K,K K,K(K K)$. This leaves four possibilities.

| Condition | $a_n$ | Next computation |
|---|---|---|
| Even | I | $r_2$ with the stack beginning at position 5 |
| Odd, $n\equiv2\bmod3$ | K | $r_2$ with the stack beginning at position 6 |
| Odd, $n\equiv0\bmod3$ | $K K$ | $M r_4 S$ |
| Odd, $n\equiv1\bmod3$ | $K(K K)$ | $r_3 r_4 S$ |

**The two short jumps.** Here $r_4=T_3(D M)$. With $C=C_1$, its local seeds begin $Z,C,A$. Thus its prefix passes control to $N(D C) A$ followed by $T_1(D A)$. Since $A C=C$ and $C C=C$, this demands $T_1(D A)$. Its first iterate uses $L(D A)=\lambda x.x(K x)x(K x)$ on $D A$, giving $A A$ with a further argument. Now $A A\to A(K A) A\to^* A(K A) A$. This proves divergence of $r_4$.

The term $r_3=T_2(D I)$ has local seeds $B,W,D I$ where $B f x y=f(x y)$ and $W x=x(K x)$. In general
$$
N B f\,a_1\cdots a_{n+1}=f(a_1\cdots a_{n+1})
$$
by induction. There are enough arguments since the outer stack beginning with $r_4$ has $2n-7$ entries. Here the inner application begins
$$
(N(D W))\ (D I)\ T_1(D^2 I)\ r_4.
$$
Its first two terms give $D I$ followed by n copies of W, reducing to W since $W I=Z$ and $W W=W$. Also $L(D^2 I)x=x I(K x)$ fixes $D^2 I$, so $T_1(D^2 I)=N(D^3 I)(D I)=D I$. Finally $W(D I)=D I$. This exposes $r_4 I$ inside a strict W, proving the last row too.

**The two long jumps.** Since $L(D Z)=K$,
$$
r_2=T_1(D Z)=K^{[n-1]}(D Z).
$$
It selects $r_j$ and passes it Z, for $2j=n+4$ in the even case and $2j=n+5$ in the odd case. Its initial seed is $D Z$ for even n and $D S$ for odd n. In both cases its own spine starts $N K Z$.

* For odd n, $j=5k+5$ with $n=10k+5$. The local stack has $2j-2=n+3$ positions. The same jump to position $n+3$ therefore selects its **last** right subtree, $T_{j-2}(D^2 S)$. Its local $q_2=L^{[j-4]}(D^2 S)=M$ because $L^2(D^2 S)=I$ and $k\ge1$. The first trap applies.
* For even n, $j=5k+2$ with $n=10k$. There are only $n+2$ local positions. The next operand is the Z passed from outside. This Z discards $q_{j+1}$ and demands $r_{j+1}=T_j(D I)$. That last tree explains the infinite lambdas.

### How the last jump becomes a stream

Here $L^2(D I)=B$ and $L B=B$. Since $j\ge7$, the prefix of $T_j(D I)$ is
$$
N B B\ A_1\ B\ A_2\ B\ A_3\cdots,\qquad A_i=T_{i-1}(D B).
$$
There are $2j=n+4$ arguments after $N B$. In particular the B rule above can use $n+1$ arguments and the resulting outer B can consume two more. This puts $A_1 B A_2 B A_3$ at the head with at least $n-3$ more operands.

Put $J x y=x x$. Then $L(D B)=J$ and $L J=S S$. We have

* $A_1 B$ is a left-associated string of $n+1$ copies of B.
* $A_2=B B$ since $J(D B)=K(B B)$ and J fixes this last value.
* $A_3$ begins with $N(S S) J\,a\,b$ for $a=N(D J)$ and $b=D B$. Already $S S f a b=a b(f a b)$, and $a b$ reduces to $B B$ applied to $n-2$ copies of J. The prefix $B B J J J J$ gives $(J J)(J J)$. But $J J$ exposes one lambda and returns to $J J$ after every argument.

To check that $A_3$ is demanded, denote a left-associated string by $B_i$. Direct reduction gives $B_6=B_{10}$ so only $B_7,B_9$ are needed at odd lengths at least 11. Five further arguments suffice. On free variables,
$$
\begin{aligned}
B_7(B B) B\,r\,u\,v\,w\,x\,y &= r\,u\,v\,(w x y),\\
B_9(B B) B\,r\,u\,v\,w\,x\,y &= r\,(u(v w)x)\,y .
\end{aligned}
$$
With $r=A_3$ both results expose arbitrarily many lambdas. This completes the table.

## Replay and scope

Run **python3 -B branch578.py**. It checks the source, small cases, flow proofs, open identities for the arithmetic and the finite cycles. The marked-stack tests verify the selected index and new operands over multiple periods. The extensions to arbitrary heights and to astronomical Church values are handwritten arguments. This is a result for one placement of an extra operand. Other placements and other sources below 80 bits remain possible.
