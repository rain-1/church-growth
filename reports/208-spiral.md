# Two classes force the next pair forever

The 41-bit rank **221848685**, `01000110100001100000010111001100111101010`, has domain exactly $\{0,1\}$. It returns $C_0$ and $C_1$ there and **has no weak head normal form** on any $C_n$ with $n\ge2$. Use ordinary leftmost head steps for divergence and full β-normalization without η for literal Church results. Write $M=C_n$, $D a=a\,a$, and $f^{[r]}x$ for $r$ applications.

The program is $D F$ with
$$F d=d\,G_d,\qquad G_d a b=a\,(H_d b)\,b,\qquad H_d b=b\,(d\,b).$$
Here $H$ abbreviates the displayed expression. The proof also covers the extended syntax below.

## A grammar for permanent computation

Let $N$ range over positive Church numerals, allowing different indices at different occurrences. Form two classes by finite derivations

$$
P ::= Q\,P \mid G_Q\,Q,\qquad
Q ::= P \mid N \mid G_Q \mid N\,Q .
$$

Repeated letters denote independent choices. Every term with head spine $P\,P$ followed by any additional arguments diverges. To see the progress step, if the left $P$ has the form $Q P$ and its $Q$ is itself derived from $P$, expose that earlier pair and put the spare argument on the stack. This structural descent is finite. The other possibilities are as follows.

- $N\,p\,p'$ for $N=C_s$ goes to $p\,(p^{[s-1]}p')$. Both are in $P$ by closure of $Q\,P$.
- $(N q)\,p\,p'$ goes to $(q^{[s]}p)\,p'$, again a pair.
- $G_d\,q\,p$ goes to $q\,(H_d p)\,p$, where $d,q\in Q$ and $p\in P$. As $d p\in P$, also $H_d p\in P$, giving the next pair. This case covers $G_d\,p'\,p$ too.

Each actual transition takes positive head steps and consumes none of the spare stack. Thus we get an infinite head reduction. Merely finding a divergent subterm would not suffice.

## How the pair arises

Take $n\ge2$. Define $B=G_F M$, so that $B c=(H_F c)^{[n]}c$. Expanding the diagonal gives

$$
D F M=G_F G_{G_F} M=M(F M)(M B)M=G_M^{[n^2]}(B^{[n]})\,M.
$$

Unfolding the last tower produces $B^{[n]}$ applied to
$$
H_M^{[n^2]}M,\ H_M^{[n^2-1]}M,\ \ldots,\ M .
$$
Each argument is a positive numeral because positive numerals are closed under application. Write $c_0=C_s$ for the first one. We will need only that $s>0$.

Since $F c_0=c_0 G_{c_0}$, $H_F c_0$ acts as $s^2$ applications of $G_{c_0}$. Thus
$$c_1=B c_0=G_{c_0}^{[L]}c_0,\qquad L=n s^2\ge2.$$
In particular $c_1\in P$, by $G_Q Q$ for the first copy and closure thereafter.

The crucial test is $F c_1=c_1 G_{c_1}$. On an argument $z$, the tower $c_1 z$ expands to
$$c_0\,(H_{c_0}^{[L]}z)\,(H_{c_0}^{[L-1]}z)\,\cdots\,z.$$
Set $z=G_{c_1}$. Then $c_0 z\in Q$ by $N Q$, so the **first** iterate $z(c_0 z)$ lies in $P$. The **second** iterate already has the form $p(c_0 p)$, a divergent pair. Later iterates retain a divergent head. The positive numeral $c_0$ has at least two arguments here and calls its first one at the head. Consequently $F c_1$ diverges.

The same display shows that $c_1$ applied to any head-divergent argument diverges. Hence $H_F c_1=c_1(F c_1)$ diverges, and so does $B c_1$. Also $B$ sends any divergent argument to a divergent result. We have reached divergence in $B^{[n]} c_0$ after two copies, and the spare arguments cannot restore a weak head. The preliminary β rewrites are legitimate by confluence and standardization. A reduct of a weak-head-normalizing expression would have a weak head normal form as well.

## The two small inputs

For $Z=C_0$, every $H_d Z=I$ with $I x=x$, so $D F Z=I\,I\,Z=Z$. At $M=C_1$, $H_M M=M$ and $F M=G_M$. Hence $H_F M=G_M$ and $D F M=G_M B M=B M M=G_M M M=M$. In these equations $C_1$ applied to an abstraction reduces to that abstraction by β alone.

## What the automatic rule accepts

[spiral41.py](../spiral41.py) additionally permits
$$H_d b=B_1(b)(B_2(b)(\cdots(B_k(b)(b(d b)))\cdots))$$
with any number of extra operators. Each $B_i$ is an application tree in $b$ alone. The checker marks the leaf $G$ and marks an application $P$ if both children are marked and either the left is $G$ or the right is $P$. A mark proves $Q$ membership when $b=G_q$ with $q\in Q$, directly by the grammar.

The proof changes only locally.

- On $p\in P$ all the extra branches are in $P$. Hence $H_d p$ stays in $P$ for $d\in Q$, and the second iterate still gives a divergent pair. On $z=G_{c_1}$ the extra branches are in $Q$ by the test and preserve the first iterate's membership in $P$.
- On a positive numeral each branch is a positive numeral. Write $e$ for the product of their indices at M, using one for the empty product. The initial expansion $D F M=(H_F M)(H_{G_F} M)M$ now gives $G_M^{[n^2 e]}(B^{[ne]})M$, still with at least two copies of B. The descending list of arguments is again numerical. At $c_0$ the additional branches multiply $L$ by the product of their indices there. At $C_1$ every branch reduces to $C_1$. At zero each branch reduces to $Z$ or $I$, either of which maps $I$ to $I$.
- A branch on a divergent argument diverges at its leftmost leaf. A branch on $c_1$ with at least two leaves is already a $P\,P$ pair, and a single leaf is strict as proved above. Thus all required divergent calls remain at the head.

Replay `python3 -m unittest -v test_spiral41` for the original, further accepted examples, both small inputs and negative syntax checks. The grammar is sufficient and does not decide all rejected trees.
