# 584. Turning the second half of a 79-bit jump into a programmable stack

[Checks](../reverse584.py) · [The original two jumps](580-reverse.md) · [The 98-bit pair scanner](583-relay.md)

The reverse jump in [580](580-reverse.md) leaves a long sequence of alternating right siblings and seeds. In the original program it gives control to one of the siblings and gets trapped. **Can we make the surviving seeds carry a computation instead?** Yes, by changing just the starting seed. The same jump can run an arbitrary sequence of state transitions, even if every right sibling after the first diverges.

This is a theorem about the interface of the original 79-bit step. Supplying the new seed costs bits. We give an explicit 141-bit two-input example and explain where the assumption of a separately supplied program enters.

## Two readings of a cell

Use untyped β conversion without η, with full normal order for normalization and call by name for weak heads. Take $N=C_n=\lambda f x.f^{[n]}x$. Applications associate to the left. Write $a\,b^m$ for a with m trailing copies of b.

~~~text
I x       = x             Z x y   = y
K x y     = x             S x y z = x z (y z)
L x       = x S K         D x a   = a x
G g x     = g (L x) (g (D x)) x
E y u a b = b y u         W y     = E y Z
~~~

A cell $E\,y\,u$ stores its predecessor y and its data u. On the way down the left edge, $L(E\,y\,u)=y$. On the way back, $(E\,y\,u)\,a\,Z=u$, regardless of a. This works even for a divergent a.

Keep the old recursion $T_0(x)=N x$ and $T_{h+1}(x)=T_h(L x)\ T_h(D x)\ x$. The original source returns $T_n(N)$. Here we use $T_n(q_n)$ where $q_0=K$ and $q_i=E\,q_{i-1}\,u_i$. Induction exposes the exact stack

$$
N\,K\,r_1\,q_1\,r_2\,q_2\cdots r_n\,q_n,
\qquad r_i=T_{i-1}(D q_i).
$$

## The jump leaves a fixed number of programmable pairs

Take any even $n\ge4$. Put

$$
j=n/2+1,\qquad
k=\begin{cases}
j+1 & n\equiv0\pmod4,\\
j+2 & n\equiv2\pmod4 .
\end{cases}
$$

Assume only $u_i=Z$ for $1\le i<k$. The remaining data are arbitrary terms. Then

$$
\boxed{T_n(q_n)=_\beta u_k\,r_{k+1}\,q_{k+1}\cdots r_n\,q_n.}
$$

This equality holds with arbitrary replacements for $r_2,\ldots,r_n$ on both sides of the stack calculation. In particular the jump itself never inspects those right subtrees.

**Proof.** Write $Q=W K$. The first sibling $r_1=N(D Q)$ appends n copies of Q to its operand. $N K r_1$ erases the following n positions. The next one is $q_j$, so the stack starts with $q_j Q^n$. Since $q_j=W q_{j-1}$, the first two copies give Z. Thereafter the following open rules alternate.

$$
(W y)\,Q\,Q=Q\,y\,Z=Z,\qquad
Z\,Q\,Q=Q,\qquad Q\,Q\,Q=Z .
$$

At $n\equiv0\bmod4$ this leaves Q. Now $Q\,r_{j+1}\,q_{j+1}=q_{j+1}\,K\,Z=u_{j+1}$. At $n\equiv2\bmod4$ it leaves Z, which discards $r_{j+1}$. Then $q_{j+1}\,r_{j+2}\,q_{j+2}=q_{j+2}\,q_j\,Z=u_{j+2}$. This proves both formulas.

In either case there are exactly $d=n-k=2(\lfloor n/4\rfloor-1)$ pairs left. This number is always even. At 4 and 6 there are none. Each increase by four adds two more pairs.

## Executing a sequence of instructions

Take $d>0$. Use the controller $A(s)=\lambda r q.q\,I\,Z\,s$. Make $u_k=A(s_0)$ and for $1\le i<d$ set $u_{k+i}=\lambda s.A(F_i\,s)$. Use $u_n=P$. The key identity is

$$
A(s)\,r_i\,q_i=q_i\,I\,Z\,s=u_i\,s.
$$

We obtain exactly $P(F_{d-1}(\cdots(F_1\,s_0)\cdots))$ by induction. No right sibling after the first is forced. The $F_i$ may differ, and nothing assumes they normalize. Taking one input with sufficiently many pairs and padding with identities lets us realize any finite list of transformations. This construction presupposes a seed containing their descriptions.

For example, take $n=12$, giving $j=7,k=8,d=4$. The four pairs suffice to run three transformations and a final readout. The jump skipped the first twelve operands after $r_1$, and the entire computation uses only $r_1$ and seed information.

## An explicit seed with no index arithmetic

There is a way to send a single payload P through this mechanism with the same code for every even $n\ge4$. Set all data through $u_{n-1}$ to Z and take $u_n=P$. Each pair of remaining pairs then acts as follows.

$$
Z\,r_i\,q_i\,r_{i+1}\,q_{i+1}
=q_i\,r_{i+1}\,q_{i+1}=u_{i+1}
\quad (u_i=Z).
$$

Since d is even, the result is P. To generate $n-1$ ordinary cells, build n of them and read the first field once. The seed can share that field selector b. In the following literal source $W=\lambda y a b.b\,y\,Z$ and G expands as above.

~~~text
H = λn p.n G n (λa b.b (n W K b b) p)

000001010111000000101011100101100000000101111010011101000001100111000011011010110000001011001010101111100000000101101110000010000011010101110
~~~

Indeed the first application of L gives $N W K K K=W^{[n-1]}K$. The final Z read returns P without forcing the other field. Thus $H\,C_n\,P=_\beta P$ for every even $n\ge4$. In particular both weak-head convergence and full normalization agree with P. Confluence and standardization justify the conclusion even when the displayed calculations make reductions inside arguments.

## Cost and limits

The example uses **141 bits** for H alone and takes P as a second input. Its purpose is to test the mechanism. It gives no improvement to the one-input enumeration bound. The original 79-bit source still has exactly the [domain in 580](580-reverse.md). A shorter enumerator would need to generate useful, varied instructions inside these cells from the one numeral, without moving the cost of the program to a second input.

Run **python3 -B reverse584.py**. The checks parse the literal source and match it to the displayed definition, run the two-input source with an open marker, replace every sibling after the first by divergent terms or distinct labels, and test the state transformations. The finite sweep covers every even n from 4 through 64. The all-input proof is the stack calculation above.
