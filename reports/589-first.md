# 589. Two divergent residue classes of the 90-bit enumerator

[Source and fold proof](552-fold.md) · [Prefix checks](../first589.py) · [Three large operands](575-root.md#a-reusable-divergence-test)

Use ordinary β reduction and a free Church input $N=C_n$. Weak-head evaluation stops at the first lambda.

~~~text
U n = n F I n n
F g t x = g (g t (x S K)) (λa.a x)
L x = x S K                D x a = a x
I x = x                    Z x y = y
K x y = x                  S x y z = x z (y z)
M x y = x y x
~~~

**Theorem.** $U N$ has no weak head for every $n\ge5$ congruent to zero or one modulo five. At zero and one it returns I by direct reduction.

The fold produces $N\,x_0\,x_1\ldots x_{2^n-1}$, the leaves of the complete depth-n tree rooted at N with edges L and D. The initial $2^d$ leaves are precisely the depth-d descendants of $L^{[n-d]}N$. From $n\ge7$ we have $L^2 N=I$ and the L cycle is $I,Z,K,S,M,I$. Outside the small cases we use only 16 or three leaves, so all later arguments can be arbitrary.

## Multiples of five from ten

Take $d=4$. The seed is M and the first four leaves are $S,D K,K,D^2 Z$. Define $a_0=K$, $a_1=D^2Z$ and $a_{i+2}=a_i a_{i+1}$. Each S replaces two pending arguments $u,v$ by $v,u v$. Thus the prefix reduces to
$$
(D K)\,a_n\,a_{n+1}=a_n\,K\,a_{n+1}.
$$
By finite β reduction $a_{10}=Z$ and $a_{11}=a_{12}=I$. Hence this gives I at ten and Z thereafter. For each of these two starts, normalize after appending each leaf from index 4 through 14. The [depth-zero flow calculation](562-front.md) excludes a weak head when leaf 15 is appended, in 184 events in each case. The checker generates the literal leaves from M and verifies both certificates.

## One modulo five from eleven, and the exceptional five

Take $d=3$. The seed is Z and the first three leaves are $M,D S,I$. At five the same seed occurs because $L^2 C_5=Z$ directly. Write $Q_0=D S$ and $Q_{j+1}=M Q_j$. Inductively
$$
Q_j\,x = x\,S\,Q_0\ldots Q_{j-1}
$$
since $M Q_j x=Q_j x Q_j$. Thus $N M(D S) I=Q_n I$ begins $S Q_0 Q_1 Q_2$.

These Q's are unary operators appending fixed operands in the S language. The [three large operands lemma](575-root.md#a-reusable-divergence-test) therefore applies. Starting from that four-term prefix, use the displayed unary rule, the S rule and ordinary application decomposition. After 114 such stack operations, the head and its next two operands each have at least two syntactic left-spine arguments. This is the divergent configuration certified by the lemma. The verification checks all 114 operations and replays the finite automaton saturation.

## Six

Here $L^2 C_6=Z$, so the three-leaf trap does not apply. Build the literal six-bit paths in order, normalizing the prefix after each leaf from index 0 through 20. For indices 21 and 22 stop reduction at the first lambda. After adding leaf 23, depth-three flow excludes a weak head in 535 events. This leaves 40 more arguments which can never be reached.

Run **python3 -B first589.py**. The checks use no timeout to establish divergence. These conclusions concern the literal fold with its original input and leaf order.
