# 449. The five-step counterexample passes the real tests

[448](448-outside.md) found a normal function z and a normal input y whose application has no full normal form. That ruled out a tempting inclusion of recursive types. **The very same z can start arbitrarily long runs of the operator we wanted to type.** The way to see it is to record the arguments actually supplied by the proof.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))       B a b c = b (a (a c))

Δ = λx.x x                      k = λb c. Δ
z = λu. r (u r k)               y = λa w. a (w r r Δ)
~~~

The source is wrapper 136. We ask for existence of full β-normal forms, without η. The witness uses a free variable r. In five contractions $z\,y$ becomes $r(r(\Delta\Delta))$, with no normal form. We will prove that $X(A_1)^{[j]}z$ normalizes for every finite j. The wrapper's full answer is still open.

## What does the induction use?

Use open terms modulo β-conversion. H is the normalizers and R the normalizers with a free head and no leading lambda. A carrier lies between R and H. Arrows are by application. Every arrow between carriers is a carrier, by rigid application and testing on a fresh variable. Write $E(s)=s\to s$, $V=\bigcup_s E(s)$, $G(s)=(s\to H)\to R$, $L=\mu G$, $A=L\to H$ and $O=E(L)$. Then $L=A\to R$ and $L\subseteq O\subseteq A$.

Set $m=2p+2\ge8$, $K=2^m$, $D(v)=B\,v$ and $C(v)x=v(D^m x)$. Superscripts in brackets count repeated application. As in [446](446-orbit.md) use

$$
\begin{aligned}
 X(v)&=C(D(C(v))), & T(v)&=C(D^{m+1}(X(v))),\\
 Y(v)&=C(D(T(v))), & P v&=D^{m+1}(Y(v)),\\
 g&=N\circ P, & A_N(v)&=P v\circ(D^{m-1}g)^{[2]} .
\end{aligned}
$$

Take N rigid and $f=C(v):V\to R$. Write $X'=X(A_N(v))$, $X=X(v)$ and $Y=Y(v)$. The application in [431](431-combs.md) has $p=11$, $K=16\,777\,216$ and v rigid, giving $A_N(v)=A_1$.

We use two instances of the phase construction of [443](443-phase.md). For an arrow stack $\Pi$, put $[v;s]=\Pi(s\to v)\to L$. For $i=0,1$ and $h=1-i$ the phases satisfy

$$
 a_i=[a_h;[O;a_i]],\qquad c_i=[a_h;c_h],\qquad
 L\subseteq a_i\subseteq c_i\subseteq O,\qquad
 M_i=c_i\to a_i,\qquad J=E(M_0)\cap E(M_1).
$$

The ordinary diagram uses $\Pi=G^p$. The diagram of 446 uses $\Pi(s)=G^{p-2}((((s\to H)\to H)\to L)\to O)$. Mark quantities in the latter diagram with a star. Y preserves both J and $J^*$.

Put $Q_i=M_i^*\to H$. The invariant of 446 is

$$
 \mathcal D=\{y\in H\mid y^{[K]}:R\to J^*\},\quad
 \mathcal P=E(J^*)\cap E(Q_0)\cap E(Q_1),\quad
 \mathcal B=\mathcal D\to\mathcal P.
$$

The proof only tests probes $W a=(D Y)^{[K]}a$ with $a\in R$ or $a=D^m t$ for $t\in U$. Here $U=G^p(S_0\to O)$ with $S_0=U\to L$ chosen by the least construction of [445](445-gate.md). Define

$$
 \mathcal E_v=\{x\in H \mid
 \text{for each probe and both i},\quad x^{[K]}(W a)\in Q_i\to H\}.
$$

Then $\mathcal B\subseteq\mathcal E_v$ by the probe lemma of 446. Conversely the observation argument there only uses these two tests on x. For each $y\in\mathcal D$ it proves $X' x y$ preserves both $M_i^*\to t$ for every t. Taking $t=M_i^*$ and $t=H$ gives $X':\mathcal E_v\to\mathcal B$. Thus a single successful entrance suffices forever.

## Let each function choose its own carrier

The witness needs a type for self-application. In fact $\Delta\in O=E(L)$ because $b\in L\subseteq A$ implies $b b\in R\subseteq L$. So $\Delta\in V$. The identity also belongs to V.

**X preserves $E(V)$.** Given $x\in E(V)$ and $u\in V$, we can give a concrete carrier preserved by $X x u$. Set $s=G^p(V\to R)$. For $b\in s$ we have

$
 X x u b=f(f u)\big((D^{m-1}x)^{[2]}b\big).
$

The head is rigid. Each box sends preservation of a carrier t to preservation of $t\to q$ for any q, by precomposition. The first box gives preservation of $V\to R$. The remaining $2p$ boxes give preservation of s. Thus the operand normalizes and the whole term is rigid, hence in s. This proves $X x u\in E(s)\subseteq V$. Also $L\subseteq V$, so $E(V)\subseteq A$.

## The last argument of Y

Here is the useful generalization of 443. Suppose $s\subseteq A$, X preserves s and $h\in E(s)$. Then for **every** $w\in J$, $Y w h$ normalizes. We only need the ordinary phases.

Put $u=[O;s]$. Since $s\subseteq A$, $L\subseteq s\to O$ and $u\subseteq O$. The open T equation of 443 shows $T(v)h$ preserves u by lifting the actions of h and X on s. Also $X:O\to u$ by the rigid-head calculation of 443. Finally $w^{[K]}:(O\to a_0)\to M_0$ since $c_0\subseteq O$ and w preserves $M_0$. In the open Y equation start the last argument in $G^p(u\to a_0)$. The lifted $T(v)h$ preserves it, the lifted X takes it to $G^p(O\to a_0)$, and the lifted w takes it to $G^p(M_0)$. Giving the third argument type $G^p(M_0)\to L$ therefore returns L. Both test types contain a fresh variable. This proves the claim. The old proof required $s\subseteq O$. Its only use was to obtain $u\subseteq O$, for which the weaker hypothesis suffices.

## A family of safe readers

Let k satisfy $k b\in E(V)$ for **every term b**, including terms with no normal form. This holds for the displayed k by the diagonal calculation. In particular k normalizes by testing on a fresh variable.

**For all $w\in J$, $W a\,w\,k$ normalizes.** The equation $W a\,w=a(Y^{[2K]}w)$ proves it immediately for rigid a. For $a=D^m t$ it becomes

$$
 (Y^{[2K]}w)\,h,\qquad h=(D^{m-1}t)^{[2]}k,\qquad
 h\,c=k\big((D^{m-2}t)^{[4]}c\big).
$$

Thus $h\in E(E(V))$ even for arbitrary t. Apply the last-argument lemma with $s=E(V)$ and seed $Y^{[2K-1]}w\in J$. The quantifier over b saved us from having to normalize the term inside k.

It follows that $z=\lambda u.r(u\,r\,k)$ sends every probe into R. It sends R back to R and itself normalizes by a fresh test. Hence $z^{[K]}(W a)$ is rigid, giving $z\in\mathcal E_v$. For the displayed witness, [448](448-outside.md) proves $y\in\mathcal D$ and $z y$ has no normal form. This proves the inclusion $\mathcal B\subsetneq\mathcal E_v$ is strict in the lambda interpretation.

## How much is automatic?

[polar49.py](../polar49.py) parses the closed template $\lambda r u.r(u\,r\,(\lambda b c.d))$ and searches for a proof that $d\in V$ with $c:V,r:R$. There are no assumptions on b or u. A successful derivation cannot use either variable. The resulting k is independent of u. See [452](452-iteration.md) for the witness search and its surprising connection with totality on Church inputs.

An earlier experiment in the same file uses the alternating pair $B_-=\mu F^2$, $S=F(B_-)$ for $F(t)=t\to R$ from 431. It searches for $d\in S$ with $c:S,r:R$. This is a separate sufficient rule. Indeed $B_-\subseteq S$ by leastness, $B_-\subseteq A$ since $F^2(A)=F(L)\subseteq A$, and hence $L\subseteq S\subseteq V$. If x preserves S, its odd lift preserves $B_-$ by alternating the two types. The same open X equation on $u\in S,b\in B_-$ gives a rigid, so X preserves $E(S)$. The proof above goes through with $E(S)$ in place of $E(V)$ as the argument of the last-argument lemma. This variant is handwritten.

On all **1,797 closed β-normal bodies d of at most 22 BLC bits**, the original alternating search certifies 172, including the diagonal. The V search with at most two explicit arrows certifies 1,786, including all 172. Both counts concern fragments inserted into a fixed reader. The template is supplied by hand. A failed search is inconclusive.

~~~sh
lake build Church.ForestProbes
printf '%s\n' 'import Church.ForestProbes' 'open Church.ForestReset.Algebra' \
  '#check exactLive' '#check probeOnSeeds' '#print axioms separator24' | lake env lean --stdin
python3 -BO polar49.py
python3 -BO -m unittest test_polar49
~~~

[ForestProbes](../Church/ForestProbes.lean) checks the general argument and height-24 instance in the abstract term algebra. The interpretation in lambda syntax, the counterexample and Python search correctness remain handwritten. [450](450-transport.md) tracks these tests through the enclosing operator.
