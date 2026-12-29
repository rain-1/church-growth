# 443. Two recursive types replace the finite forest

**Every finite run of Y normalizes on a rigid seed.** The previous construction in [439](439-reset.md) was designed to reach $33\,554\,432$ applications at height 24. Now the length is arbitrary. The parameters of Y can even change between applications. The payoff for the next nested case is that the output is a legal input for another run, with a precise type that survives the intervening boxes.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

This is wrapper 136. We study existence of full β-normal forms without η. Its weak head is known. Its full answer remains open. This theorem concerns an internal family of its computations.

## Statement

Use open terms modulo β-conversion. R consists of normalizers with a free head and no leading lambda. H is the set of all normalizers. A carrier lies between R and H. Write $s\to t$ for all functions mapping s into t by application. This is a carrier by rigid application and the fresh-variable test of [432](432-semantic.md). Put $E(s)=s\to s$ and let V be the union of all $E(s)$.

For $p\ge1$ put $m=2p+2$, $K=2^m$, $d=2K$. Write $g^{[j]}x$ for j applications of g to x. Define

$$
 \begin{aligned}
 D(g)&=B g, & C(v)x&=v(D^m x), & f&=C(v),\\
 X(v)&=C(D(f)), & T(v)&=C(D^{m+1}(X(v))), & Y(v)&=C(D(T(v))).
 \end{aligned}
$$

Call v Good if $C(v)\in V\to R$. This includes every rigid v. If g preserves s then $D(g)$ preserves $s\to t$ for any t by precomposition, hence every box of g belongs to V.

**Theorem.** For every p there is a single carrier J with $Y(v)\in E(J)$ for every Good v. Thus $Y(v_n)(\ldots(Y(v_1)z))$ normalizes for every finite n and every $z\in J$, in particular every rigid z. At the actual height take $p=11$. [444](444-insert.md) explains why the particular J matters.

## Solving the signs

Let $G(s)=(s\to H)\to R$, let L be its least fixed point and put $A=L\to H$. Then $L=A\to R$ and $L\subseteq A$ by [441](441-arrow.md). Use $O=E(L)$ as a ceiling, so $L\subseteq O\subseteq A$. This O replaces the empty-list type of the earlier proof. Define a cell

$$
 [v;s]=G^p(s\to v)\to L.
$$

It reverses inclusion in v and preserves it in s. For $L\subseteq s\subseteq O$, the cell lies between L and O, for every carrier v. Indeed $L\subseteq s\to v\subseteq A$. The map G preserves the interval $[L,A]$ since it fixes L and $G(A)\subseteq A$. Taking the final arrow into L proves both bounds.

Here are the equations we need.

$$
 \begin{array}{ll}
 a=[b;[O;a]], & b=[a;[O;b]],\\
 c=[b;d'], & d'=[a;c],\\
 a\subseteq c\subseteq O, & b\subseteq d'\subseteq O .
 \end{array}
$$

The prime distinguishes the second domain from the repetition count d. A single row $a=[a;[O;a]]$ would use a both negatively and positively. A monotone fixed-point argument would fail. Two rows let the negative occurrences point **across** the pair.

1. For fixed v let $F(v)$ be the least solution of $s=[v;[O;s]]$ on $[L,O]$. The right side increases in s. Equivalently, on the full carrier lattice join it with L before taking its least fixed point. The ceiling O is pre-fixed, and the lower bound makes the join redundant. We take least fixed points by intersecting the pre-fixed carriers. As v grows, the map decreases pointwise and its least fixed point decreases too.
2. Now $F\circ F$ is monotone. Set $a=\mu(F\circ F)$ and $b=F(a)$. These give the first row.
3. With a and b fixed, solve $c=a\cup[b;d']$ and $d'=b\cup[a;c]$ by monotone composition on $[L,O]$. Then $d'\supseteq[a;c]\supseteq[O;a]$, so $[b;d']\supseteq[b;[O;a]]=a$. The join with a can be removed. The other join disappears symmetrically.

The two phases need not be distinct as sets. No assumption about that enters the construction.

## How one application exchanges the phases

Put $M_0=c\to a$, $M_1=d'\to b$ and $J=E(M_0)\cap E(M_1)$. Both $M_i$ are contained in A since their domains contain L. Consequently $L\subseteq J$. We prove

$$
 Y(v): E(M_1)\to E(M_0), \qquad
 Y(v): E(M_0)\to E(M_1).
$$

Suppress v. The open equations used in Lean are

$$
 \begin{aligned}
 X x y z &= f(f y)\big((D^{m-1}x)^{[2]}z\big),\\
 T y z u &= z\big((D^{m-1}X)^{[4]}((D^{m-1}y)^{[2]}u)\big),\\
 Y x y z u &= z\big((D^{m-2}x)^{[4]}
   ((D^{m-1}X)^{[4]}((D^{m-1}(T y))^{[2]}u))\big).
 \end{aligned}
$$

Each use of $(D g)^{[j]}w\,z=w(g^{[2j]}z)$ reverses a domain. Pairing reversals with successive results H and R lifts a map through G. In particular a map $g^{[4^p j]}:s\to t$ lifts to $(D^{2p}g)^{[j]}:G^p(s)\to G^p(t)$. With an extra box, $g^{[2\cdot4^p j]}:s\to t$ gives a map $G^p(t\to w)\to G^p(s\to w)$ for any w.

By the first equation X sends O into every cell with tail in $[L,O]$. Indeed the first argument preserves L, so its odd lift preserves A. The second argument belongs to V since $G^p$ ends in an arrow into R. Both applications of f give rigids. This proves membership in $A\to R=L$ after the first two arguments of X.

Fix $x\in E(M_1)$ and $y\in M_0$. Then y preserves a. Write $u_0=[O;a]$. We claim $T y$ preserves $u_0$. Its operand starts in $G^p(a\to O)$. The odd lift of y preserves this type. The odd lift of X also preserves it because X sends a into a by the equation for a. Thus the second displayed equation proves the claim.

Finally take $z\in c$ and $u\in G^p(u_0\to b)$. Follow the third equation from the inside out.

| Operation | Type after the operation | Why |
|---|---|---|
| $(D^{m-1}(T y))^{[2]}$ | $G^p(u_0\to b)$ | $T y$ preserves $u_0$ |
| $(D^{m-1}X)^{[4]}$ | $G^p(O\to b)$ | X sends O to $u_0\subseteq O$ |
| $(D^{m-2}x)^{[4]}$ | $G^p(d'\to b)$ | $O\to b\subseteq M_1$ and x preserves $M_1$ |
| z | L | $c=[b;d']$ |

Hence $Y x y z\in[b;u_0]=a$. This proves the first exchange. Swapping the phases proves the second, giving the invariant J for arbitrary runs.

The last application also has a different useful type. For $z\in J$ we have $Y z\in E(V\to L)\to H$. Put $s=V\to L\subseteq O$ in place of a in the argument for $T y$. Now X sends s into s by Good and the same odd lift, so $T y$ preserves $[O;s]$ when y preserves s. The table with $[O;s]$ in place of $u_0$ and z as the incoming operator gives a carrier for $Y z y$. We only need its inclusion in H. This is `phaseLast`.

## The return through the boxes

There is a second invariant, $G^{p+1}(J)\subseteq J$. If $s\subseteq t\to H$ then $G(t)\subseteq s\to H$, hence $G(s)\subseteq G(t)\to R$. Apply the resulting implication repeatedly to $J\subseteq M_1\to H$. We get

$$
 G^{p-1}(J)\subseteq G^{p-1}(M_1)\to H,\qquad
 G^p(J)\subseteq G^p(M_1)\to R\subseteq c .
$$

Thus $M_0\subseteq G^p(J)\to H$, so $G^{p+1}(J)\subseteq M_0\to R\subseteq E(M_0)$. Repeat with the phases exchanged. This is the step that lets a proof about Y feed back into a proof about X.

## Search and replay

[phase49.py](../phase49.py) searches the finite generalization with one predecessor j per phase i and equations $a_i=[a_j;[O;a_i]]$, $c_i=a_i\cup[a_j;c_j]$. It applies the existing [signed graph checker](../semantic_check.py) to the recursive components separately. In the first component each predecessor edge reverses sign, so every directed cycle of the predecessor function must have even length. This suffices since the other edges inside the components are positive self-loops or positive tail links. Requiring a single assignment of signs across the components would reject the swap. The tail links force equal signs on the two domains while the joins tie them to opposite signs on the two rows.

| Phases | Wirings passing | Tried |
|---:|---:|---:|
| 1 | 0 | 1 |
| 2 | 1 | 4 |
| 3 | 6 | 27 |
| 4 | 57 | 256 |
| 5 | 680 | 3,125 |

The search checks variance and independently compares with cycle parity. It discovers the least wiring **within this template**. A failed sign test does not disprove existence of other solutions. [ForestPhase.lean](../Church/ForestPhase.lean) checks the minimal wiring, the semantic equations, both exchanges, arbitrary-length iteration for a fixed parameter and the return inclusion. Mixed parameters follow by induction using `phaseY`. The [abstract term algebra](../Church/ForestAlgebra.lean) is assumed. The interpretation in open lambda terms and the entrance calculation from [431](431-combs.md) are handwritten.

~~~sh
lake build Church.ForestPhase
printf '%s\n' 'import Church.ForestPhase' 'open Church.ForestReset.Algebra' \
  '#check phaseY' '#check at24All' '#print axioms at24All' \
  '#print axioms folded' | lake env lean --stdin
python3 -BO phase49.py
python3 -BO -m unittest test_phase49
~~~
