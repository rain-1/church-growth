# 436. A ladder of types and its exact obstruction

**The first four iterates inside wrapper 136 normalize.** This note gives a search algorithm, a proof it can replay, and a reason why adding more search space to this particular rule cannot carry the next step. [437](437-diagonal.md) changes the rule.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

The problem concerns full β-normalization without η. Weak-head termination is known by [427](427-composition.md). We study the base demand $p(N)$ of [431](431-combs.md). Take $m\ge4$ even, $K=2^m$, and use $D(g)=B\,g$, $C=B^{[m]}$ as a composition. N is any rigid head with normalizable arguments. In the actual source $m=24$.

$$
 f=N\circ C,\quad X=D(f)\circ C,\quad T=D^{m+1}(X)\circ C,\quad
 Y=D(T)\circ C,\quad x_0=N,\quad x_{i+1}=Y\,x_i.
$$

Here Y is the operator called $Y(N)$ in 431. The fresh seed and the N in f may be different rigids. We need $2K$ iterations even in this one subproblem. [433](433-mixed.md) gave the first two.

## Types indexed by finite lists of lists

Use the interval from rigid-headed normalizers R to all normalizers H, modulo β-conversion, as in [432](432-semantic.md). Put $F(J)=J\to R$ and $E(J)=J\to J$. Retain the first pair of 433. Give the second pair a longer cycle so even the empty index exposes the full lifting depth,

$$
 L=A\to R,\quad A=L\to H,\qquad
 U_O=F^{m-2}(S_O\to R),\quad S_O=U_O\to L,\qquad L\subseteq U_O.
$$

As in 433 take any fixed point for L and the greatest fixed point for $U_O$. There are m domain reversals in the equation for $U_O$. To check the displayed inclusion, $L\subseteq F^2(L)$ since $F(L)\subseteq A$, and $L\subseteq (L\to L)\to R$ since $L\to L\subseteq A$. Thus L is post-fixed by even lifting. This padding of the empty index will matter in the base case.

An index is the empty list O or a list $v::a$ obtained by putting the index v at the front of the index a. All lists are finite trees. Put

$$
 U_{v::a}=F^{m-2}(S_a\to S_v),\qquad S_{v::a}=U_{v::a}\to L.
$$

Write $s\preceq O$ always. Compare nonempty lists by

$$
 v::a\preceq w::b\quad\text{if}\quad w\preceq v,\quad a\preceq b.
$$

An empty list cannot be below a nonempty one. Equivalently, the list on the left must be at least as long, and its matched entries must be greater than or equal to their partners. This is a partial order by induction, including antisymmetry of finite trees.

**Soundness.** First $L\subseteq U_s$ and $S_s\subseteq A$ for every s. Indeed $S_a\subseteq A$ implies $L\subseteq S_a\to S_v$. Also $L\subseteq F^2(L)$ since $F(L)\subseteq A$. Apply monotonicity of the even power to get the first inclusion, then the second. For the upper endpoint $S_s\subseteq S_O$, proceed by induction. Since $S_a\subseteq S_O$, we have $(S_O\to R)\subseteq(S_a\to S_v)$. By even lifting $U_O\subseteq U_s$ and $S_s\subseteq S_O$. The two arrow reversals in the tail and one in the entry now give

$$
 a\preceq b\ \Longrightarrow\ S_a\subseteq S_b.
$$

This is a sufficient syntactic comparison. The interpretation need not reflect strict inequalities.

The proof of 433 gives $X\in E(S_s)$ at every index. To check the only new premise, each $y\in U_s$ preserves some carrier. At every index including O, $U_s$ has the form $J\to R$ since $m-2>0$. Thus $y$ preserves J. This makes $C y$ normalizable and $f y$ rigid. As before, $x\in S_s$ preserves L, and $D^{m-1}x$ preserves A. Testing $X x y$ on A gives L.

## Transport through the boxes

For $j\ge0$ and positive h, if $g^{[2^j h]}$ takes P to Q, then $(D^j g)^{[h]}$ takes $F^j(P)$ to $F^j(Q)$ for even j, with the direction reversed for odd j. Prove this by induction using

$$
 (D g)^{[h]}u=\lambda z.u(g^{[2h]}z)
$$

up to β-conversion. The same one-step reversal works with any common result type in place of R. In particular if $g^{[K]}:S_a\to S_b$ then $(D^{m-1}g)^{[2]}:U_{v::b}\to U_{v::a}$. First precompose once at the arrow with result $S_v$, then lift through the even $m-2$ layers of F. More explicitly $(Dg)^{[2^{m-1}]}$ precomposes by $g^{[K]}$ before the even lift.

Write $(a,b)$ for the judgment that a term takes $S_a$ to $S_b$. If $b\preceq a$, every positive power of that term has the same judgment. Here is the new rule.

* Suppose y has judgment $(a,b)$ with $b\preceq a$. Choose v freely, put $p=v::a$ and $p'=v::b$.
* Suppose $x^{[K]}$ takes every term with judgment $(p,p)$ to a term with judgment $(d,w)$.
* Then $Y x y$ has judgment **$(w::d,\ p::p')$**.

For the proof use the open β identities of 433. First

$$
 T\,y\,u\,z\ \to^*\ u\big((D^{m-1}X)^{[4]}((D^{m-1}y)^{[2]}z)\big).
$$

The inside takes $U_{p'}$ to $U_p$ by transport and preservation by X. Consequently $T y$ takes $S_p$ to $S_{p'}$ and may be repeated since $p'\preceq p$. Next

$$
 Y\,x\,y\,z\,a'\ \to^*\
 z\big((D^{m-2}x)^{[4]}((D^{m-1}X)^{[4]}((D^{m-1}(T y))^{[2]}a'))\big).
$$

Start $a'$ in $U_{p::p'}$. The innermost power takes it to $U_{p::p}$, then the X power preserves that set. The last power takes it to $U_{w::d}$ by the even lift since $4\cdot2^{m-2}=K$. A z in $S_{w::d}$ now gives L. This proves the rule. In particular the repeated variable in the first component of $(p,p)$ is deliberate. It chooses the common codomain of the inner precomposition.

## A small synthesized certificate

Let $P(t)=O::t$. For $x=N$ in the rule, the rigid power sends every normalizable operand into every carrier. In particular it works with $w::d$ any nonempty index. To obtain domain O, use the same even lift with target $S_O\to R$ underneath the $m-2$ layers. Choosing $v=O$ now proves that $x_1$ takes a term of judgment $(t,t)$ to one of judgment $(O,P^2(t))$. The latter preserves $S_{P^2(t)}$. Repeat K times. Since $P^{2K}(t)\preceq [O,O,O,O]$, we have a uniform output interval $(d_1,w_1)=(O,[O,O,O,O])$ for $x_1^{[K]}$ on every such input.

Seek a list $t_1$ with successive tails $t_2,t_3,\ldots$ satisfying

$$
 d_i=w_{i-1}::d_{i-1},\qquad w_i=t_{i-1}::t_{i-1},
 \qquad w_i\preceq t_i\preceq d_i\quad(i\ge2).
$$

The rule with $p=p'=t_{i-1}$ now proves that $x_i$ maps every endomorphism of $S_{t_i}$ to an operator of judgment $(d_i,w_i)$. Such an operator still preserves $S_{t_i}$ by the two inequalities. Consequently the same output judgment works for every positive number of repetitions of $x_i$. This supplies the premise for the next row.

The [solver](../ladder49.py) discovers the following three-level proof. Put $a=[O,O,O,O]$ and $b=[a,O,a]$.

| i | $t_i$ | $d_i$ | $w_i$ |
|---|---|---|---|
| 1 | $[O,a,b,a]$ | O | a |
| 2 | $[a,b,a]$ | $[a]$ | $t_1::t_1$ |
| 3 | $[b,a]$ | $[w_2,a]$ | $t_2::t_2$ |

For example $a\preceq t_1$ by length and maximality of O, and $w_2\preceq b\preceq t_2$ by componentwise comparison. Thus $t_3\preceq d_3$ and $w_3\preceq t_3$. In particular $x_3$ can be repeated on endomorphisms of $S_{t_3}$. Applying the transport rule once more with $t_4=[a]$ proves $x_4$ takes endomorphisms of $S_{t_4}$ to terms with judgment $(w_3::d_3,t_3::t_3)$. This suffices for normalization by testing on a fresh variable. No inclusion between this last pair of endpoints is needed.

## Why this exact search stops here

Suppose four levels of the same certificate exist. Write $t_i=a_i::t_{i+1}$ where a first entry is needed. The condition $t_4\preceq d_4$ forces $t_4$ to have at least three entries and gives $w_3\preceq a_4$. From $w_3\preceq t_3$ we obtain $t_2\preceq t_4$, so $a_4\preceq a_2$. Finally $w_2\preceq t_2$ implies $a_2\preceq t_1$. Combining,

$$
 t_2::t_2=w_3\preceq a_4\preceq a_2\preceq t_1=a_1::t_2.
$$

Taking tails shows that the tail of $a_2$ equals $t_2$. But $t_2$ begins with $a_2$. A finite tree cannot contain itself as a proper subtree. This obstruction is about the displayed structural inequalities. It supplies no divergence result. [The next proof](437-diagonal.md) lets the carriers change between repetitions.

## Search and replay

The search writes the unknown list as a chain of constructors with unknown entries and an unknown final tail. It queues the inequalities above. If the upper side is a constructor, force a constructor on the lower side, enqueue the reversed comparison on the entries and the forward comparison on the tails. Suspend an inequality whose upper side is unknown and wake it if that side acquires a constructor. At quiescence fill unforced leaves with O. A separate forward pass checks the resulting trees. A search limit gives no conclusion.

~~~sh
python3 -BO remaining49.py
python3 -BO ladder49.py
~~~

Literal enumeration through ten constructors tries 23,714 finite lists and misses the third level. Constraint propagation finds the displayed witness. The code checks the 49-bit source, open β identities, and the structural inequalities. The semantic interpretation and impossibility proof are handwritten.
