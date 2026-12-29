# 450. Transporting the actual probes through a partially applied Y

For wrapper 136 we have a new arbitrary-iteration theorem. **For all finite i and j,**

$$
 (X')^{[j]}\big((Y'\,x\,y)^{[i]}z\big)
$$

**has a full β-normal form** for the readers z of [449](449-probes.md), rigid x, and y satisfying the power test below. Every rigid y passes. This includes the reader that defeats the broader type in [448](448-outside.md). The argument uses two different recursive types in a single calculation.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))       B a b c = b (a (a c))
~~~

The source has a weak head. We study full normalization without η. The full answer for the source remains open. In particular this theorem iterates **the two-argument partial application**. In $Y'(Y'r)$ the first argument of the outer operator is itself a partial application with only one argument, and we cannot assume it rigid.

## Statement and parameters

Work modulo β-conversion with R the rigid normalizers, H all normalizers, and arrows between carriers in $[R,H]$ defined by application. Use $E(s)=s\to s$, $V=\bigcup_s E(s)$, $G(s)=(s\to H)\to R$, $L=\mu G$. For $m=2p+2\ge8$, $K=2^m$, set $D(g)=B g$ and $C(v)x=v(D^m x)$. Use

$$
\begin{aligned}
 X(v)&=C(D(C(v))), & T(v)&=C(D^{m+1}(X(v))),\\
 Y(v)&=C(D(T(v))), & P v&=D^{m+1}(Y(v)),\\
 g&=N\circ P, & A_N(v)&=P v\circ(D^{m-1}g)^{[2]} .
\end{aligned}
$$

N is rigid and $C(v):V\to R$. Primes denote evaluation at $A_N(v)$, in particular $Y'=Y(A_N(v))$. The actual height is 24 with v rigid. Bracketed powers repeat application.

Use the **ordinary** phase diagram of [443](443-phase.md) for $J=E(M_0)\cap E(M_1)$, where $h=1-i$ and

$$
 M_i=c_i\to a_i,\qquad c_i=G^p(M_h)\to L.
$$

Use the **modified** diagram of [446](446-orbit.md) for $\mathcal B=\mathcal D\to\mathcal P$ as defined in 449. We need just two facts about it. Every normalizer mapping R to R is in $\mathcal D$, and $X'$ preserves $\mathcal B$.

**Transport theorem.** Assume $x\in R$ and $y^{[K]}:\mathcal B\to\mathcal B$. Then for all carriers s,t,

$$
 Y' x y\in E((J\to s)\to t).
$$

The result type is independent of x,y,N,v. One can change all four between applications at fixed height, subject to the same hypotheses.

## One more argument reverses the order

By the open equation of 443,

$$
 Y' x y z u = z(F u),\qquad
 F=(D^{m-2}x)^{[4]}\circ(D^{m-1}X')^{[4]}\circ(D^{m-1}(T'y))^{[2]}.
$$

Directly typing F on all possible inputs runs into the obstruction of 448. Instead supply one more argument. The box law $(D g)^{[j]}a\,b=a(g^{[2j]}b)$ gives

$$
 F u\,w=u(\widehat F w),\qquad
 \widehat F=(D^{m-2}(T'y))^{[4]}\circ(D^{m-2}X')^{[8]}\circ(D^{m-3}x)^{[8]} .
$$

It suffices to show $\widehat F$ preserves J. Then F preserves $J\to s$ for every s. The open equation gives the transport theorem.

## First cut, finding a type for the middle step

Define two families

$$
 P_i=G(M_i)\to H,\qquad
 \Lambda_i(s)=G((G^{p-2}(s)\to L)\to a_i),\qquad
 F_i=\Lambda_i(\mathcal B\to H)\to H .
$$

The stack $\Lambda_i$ has $2p$ arrows and is monotone. From the phase equation $G(M_i)=\Lambda_i(G^2(M_h))$. We claim

$$
 \mathcal B\subseteq F_i\subseteq P_i .
$$

Both $\Lambda_i(\mathcal B\to H)$ and $G(M_i)$ end in an arrow into R. Hence their elements send R into R and belong to $\mathcal D$. This shows $\mathcal B\subseteq F_i$ and $\mathcal B\subseteq P_i$. Now $G^2(M_h)=P_h\to R\subseteq\mathcal B\to H$. Apply monotonicity of $\Lambda_i$ and one last domain reversal to get $F_i\subseteq P_i$.

**$T'y$ preserves $F_i$.** Its equation is

$$
 T'y z u=z\big((D^{m-1}X')^{[4]}((D^{m-1}y)^{[2]}u)\big).
$$

The inner and outer operations preserve $\Lambda_i(\mathcal B\to H)$ by lifting precomposition with $y^{[K]}$ and $(X')^{[2K]}$ on $\mathcal B\to H$ through $\Lambda_i$. Each arrow reverses the domain and divides the repetition count by two. There are $2p+1=m-1$ arrows in total, so the two starting counts give 2 and 4.

## Second cut, returning to the same phase

Set
$$
 \mathcal L_i(s)=((G^{p-2}(s)\to L)\to a_i)\to M_i .
$$

This stack has $2p-1=m-3$ arrows. The phase equation now reads $E(M_i)=\mathcal L_i(P_h\to R)$. In the order of application inside $\widehat F$ the proof is

| Operation | Underlying action | Output carrier |
|---|---|---|
| Start | | $\mathcal L_i(P_h\to R)$ |
| $(D^{m-3}x)^{[8]}$ | $x^{[K]}:(R\to R)\to(P_h\to R)$ | $\mathcal L_i(R\to R)$ |
| $(D^{m-2}X')^{[8]}$ | $(X')^{[2K]}:R\to F_h$ | $\mathcal L_i(F_h\to R)$ |
| $(D^{m-2}(T'y))^{[4]}$ | $(T'y)^{[K]}:F_h\to P_h$ | $\mathcal L_i(P_h\to R)$ |

The first line of action uses rigidity of x, so its positive power even sends H to R. The odd stack reverses that action. The next two lines use the inclusions at the first cut, and the even stack $s\mapsto\mathcal L_i(s\to R)$. We have preserved both $E(M_i)$, as required.

## Feeding the output back to X

Take k as in 449, with $k b\in E(V)$ for every term b. Define

$$
 s_k=\{f\in H\mid f k\in H\},\qquad C_k=(J\to s_k)\to R .
$$

The reader $z=\lambda u.r(u\,r\,k)$ lies in $C_k$ since $r\in R\subseteq J$. Every direct probe $W a$ of 449 belongs to $J\to s_k$.

* For $w\in J$, normalization of $W a\,w\,k$ is the main probe calculation of 449.
* For $W a\,w$ alone the rigid case is immediate. For $a=D^m t$ with $t\in U\subseteq V$, test on a fresh q. The last argument $(D^{m-1}t)^{[2]}q$ preserves $V\to L$ by the following calculation. On $b\in V\to L$ it returns $q((D^{m-2}t)^{[4]}b)$. Test the operand on a fresh r. This gives $b((D^{m-3}t)^{[8]}r)$. Since $t\in V$, $D^{m-4}t$ preserves some carrier e. On any $z\in e$, the argument of b gives $r((D^{m-4}t)^{[16]}z)$, a rigid, hence in e. Thus that argument lies in V and the operand normalizes. This proves the claimed preservation. The final-argument theorem of 443 now applies at the last Y with seed $Y^{[2K-1]}w$.

Consequently any member of $C_k$ sends the direct probes to R and repeats there. Thus $C_k\subseteq\mathcal E_v$. Transport preserves $C_k$ and the entrance theorem of 449 then permits every finite run of $X'$. This proves the mixed statement.

## What the search found

The [symbolic calculation](../polar49.py) starts with two unrolled phase equations and unknown arrow results $r_1,\ldots,r_{2p}$ ordered from the inside. Removing $2p$ arrows from $E(M_i)$ leaves the first three results over $M_h$. Open the domain of that arrow, expand $M_h$ and remove another $2p$ arrows. This leaves the first **four** results over $M_i$. The two residues give the two cuts above.

In this template the second result must be R for the rigid reset, and the third H so that the intermediate function can return any normalizer. The fourth can weaken to H. The outermost result is R for phase exchange. In the orbit constraints of [447](447-synthesis.md) the second result must be H and the third at most L. Thus a shared assignment fails at positions **2 and 3**. The nearest separate assignments to the ordinary schedule are HHLO followed by $p-2$ HR pairs for the orbit, and $p$ HR pairs for transport. The solver infers the slots from two supplied templates. It does not derive the decomposition or exclude all single-diagram proofs. Lean verifies the selected pair for every $p\ge3$.

## Next obstruction and replay

The proof exposes a precise next target. The odd step only needs $x^{[K]}:(R\to R)\to(P_h\to R)$ for each h. When $x=Y'r$, its positive powers applied to a test and then one more argument still expose a leading lambda by the open Y equation. They cannot return R. A promising change is to allow a larger result at this cut and track the *joint* action of the next two powers. A successful alternative still has to return to the original phase. There is no verdict on $A_2$ here.

~~~sh
lake build Church.ForestReach
printf '%s\n' 'import Church.ForestReach' 'open Church.ForestReset.Algebra' \
  '#check backLevel' '#print axioms reach' '#print axioms mixedReader' | lake env lean --stdin
python3 -BO -m unittest test_polar49
~~~

[ForestReach](../Church/ForestReach.lean) checks the transport, reader inclusion and mixed runs in the abstract term algebra. The translation from the source and the limits of the template search are handwritten.
