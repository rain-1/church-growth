# 448. Outside the orbit, a counterexample and an unreachable input

The [arbitrary-iteration theorem](446-orbit.md) supplies a common type for the inner operator of $A_2$ in wrapper 136. How far does it travel? We prove a rule for each of the next two blocks. A five-contraction counterexample separates the result we obtain from the one we would like. Its bad input also illustrates why a general semantic type can hide the particular structure of a program.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We ask for existence of full β-normal forms without η. The full answer for this source and $A_2$ are both open. All counterexamples below concern proof rules.

## What travels through the next two applications

Work with open terms modulo β-conversion, R for rigid normalizers and H for all normalizers. Let $G(s)=(s\to H)\to R$, $L=\mu G$, $A=L\to H$, $E(s)=s\to s$ and $O=E(L)$. Put $m=2p+2\ge8$, $K=2^m$, $D(g)=B g$ and $C(v)x=v(D^m x)$. Use

$$
 \begin{aligned}
 X(v)&=C(D(C(v))),\quad T(v)=C(D^{m+1}(X(v))),\quad Y(v)=C(D(T(v))),\\
 P v&=D^{m+1}(Y(v)),\qquad A_N(v)=P v\circ(D^{m-1}(N\circ P))^{[2]} .
 \end{aligned}
$$

Bracketed powers count repeated applications. Take N rigid and $C(v)$ sending every endomorphism of a carrier into R. Write $X',T',Y'$ for X, T and Y with parameter $A_N(v)$. The actual source uses $p=11$ and v rigid.

Recall the two phase operators $M_i=c_i\to a_i$ of 446, with $a_i\subseteq O$, $J=E(M_0)\cap E(M_1)$ and $Q_i=M_i\to H$. Put

$$
 \mathcal D=\{y\in H\mid y^{[K]}:R\to J\},\quad
 \mathcal P=E(J)\cap E(Q_0)\cap E(Q_1),\quad
 \mathcal B=\mathcal D\to\mathcal P .
$$

The main result we use is that $X'$ preserves $\mathcal B$. For arbitrary carriers b,c set

$$
 F(b,c)=G^p(\mathcal B\to b)\to c,\qquad
 F_b=F(b,\mathcal P).
$$

Then $\mathcal B\subseteq F_b$. Indeed an element of $G^p(\mathcal B\to b)$ maps R to R because $p>0$. It is a normalizer, so it belongs to $\mathcal D$.

**T rule.** If $y^{[K]}$ preserves $\mathcal B$, then $T' y$ preserves every $F(b,c)$. In particular $(T' y)^{[j]}r$ normalizes for every rigid r and every finite j. Here y remains fixed. This is a theorem about the partially applied operator $T' y$.

Use the open equation
$$
 T' y z u=z\big((D^{m-1}X')^{[4]}((D^{m-1}y)^{[2]}u)\big).
$$
For $u\in G^p(\mathcal B\to b)$, precomposition by $y^{[K]}$ and by $(X')^{[2K]}$ each preserve $\mathcal B\to b$. Lifting those actions through p pairs of arrows preserves the type of u. Applying $z\in F(b,c)$ gives c, as required.

**Y rule.** Suppose in addition $x^{[K]}:(\mathcal B\to s)\to t$. Then for every b,c,

$$
 Y' x y:(G^p(t)\to c)\longrightarrow (G^p(F_b\to s)\to c).
$$

In the open equation below start u in $G^p(F_b\to s)$.

$$
 Y' x y z u=z\big((D^{m-2}x)^{[4]}((D^{m-1}X')^{[4]}((D^{m-1}(T' y))^{[2]}u))\big).
$$

The lift of $T' y$ preserves the starting type by the T rule. The lift of $X'$ reaches $G^p(\mathcal B\to s)$, since $(X')^{[2K]}$ sends $\mathcal B$ into $F_b$. The lift of x reaches $G^p(t)$ by hypothesis. This proves the claimed arrow. In particular **$Y(A_1)r$ normalizes on every rigid r** by taking y fresh rigid and testing the resulting arrow. The [Lean proof](../Church/ForestOuter.lean) checks both rules.

## A tempting inclusion is false

If $F_b\subseteq\mathcal B$, the last rule with $t=\mathcal B\to s$ would immediately return to the same arrow type. In fact **$\mathcal B$ is strictly smaller than every $F_b$**.

Let r be a free variable, $\Delta=\lambda x.x x$, $\Omega=\Delta\Delta$ and put

~~~text
k = λb c. Δ
z = λu. r (u r k)
y = λa w. a (w r r Δ)
~~~

For $u\in G^p(\mathcal B\to b)$, $u r$ is rigid, so $z u$ is rigid too. Hence $z\in F_b$ for every b.

We claim $y\in\mathcal D$. For $w\in M_i$ we have $w r\in a_i\subseteq E(L)$, hence $w r r\in L$. Also $\Delta\in A$ since $t\in L\subseteq A$ implies $t t\in R$. Therefore $w r r\Delta$ is rigid. For any rigid q and $j>0$, $y^{[j]}q$ sends each $M_i$ into R. The first step follows from rigidity of q. Each further step supplies the previous function with $w r r\Delta\in R\subseteq M_i$. Thus $y^{[K]}q\in J$. The term y itself is in normal form.

Yet

$$
 z y\to^*r(r(k r r\Delta))\to^*r(r(\Omega)).
$$

The last term has no full normal form because its only redex reproduces it. Confluence rules out a normal form of $z y$. So $z\notin\mathcal B$. This is a concrete obstruction even with a normal input and normal function.

## Is the bad input real?

The induction in 446 only inserts two families of probes,

$$
 W a=(D(Y(v)))^{[K]}a,\qquad
 a\in R\quad\text{or}\quad a=D^m t,\quad t\in U .
$$

**The displayed y is β-inequivalent to every direct probe.** This is a handwritten fact about lambda syntax and holds even if the second family's restriction on t is removed.

* For rigid a, $W a\,r=a(Y(v)^{[2K]}r)$ has free head and no lambda. In contrast $y r$ starts with a lambda.
* For $a=D^m t$, apply to r and a fresh variable h. The result is $Y(v)^{[2K]}r((D^{m-1}t)^{[2]}h)$. This is an application $Y(v)x b$ and reduces to a term with two leading lambdas, by the open Y equation. But $y r h$ reduces to $r(h r r\Delta)$ with free head.

In each case the two exposed head shapes persist under further reductions, so there is no common reduct. This reasoning uses β alone. It does **not** exclude y from every later transformed argument. It does show exactly where the present abstraction admits a spurious initial test.

## What I would investigate next

**1. Keep the arguments that reach the next call.** The proof of 446 only needs $x^{[K]}(W a)$ to pass two observations. Its carrier $\mathcal B$ allows every member of $\mathcal D$ at the start. A sharper experiment would generate the smallest family containing the actual probes, closed under the possible prefixes of x and under the three transformations in the Y equation. Track head shape for the first two arguments and retain the correlated type of the continuation. A successful invariant must admit both real probe families, prove transfer through the whole equation, and justify the last application. Excluding this y alone is a negative control.

**2. Search for inclusions in both directions separately.** The Y proof only needs $(X')^{[2K]}$ to carry one domain into another. Equality of those domains is a strong simplification. Allow a cycle of two or more different domains, recording the input and output of each complete power. Start with the small heights 8 and 10, then require a common proof at symbolic p before trusting a numerical pattern. A failed variance check rules out a particular construction, and a separating term rules out a particular inclusion. Neither supplies a divergence proof.

**3. Evaluate the prover on fresh problems.** The experiments in [447](447-synthesis.md) varied the height of the same proof problem. They leave transfer to other programs unmeasured. Freeze the decomposition and search templates. Give the recognizer the other [open wrappers](../results/semantic-open49.tsv) without their row labels, and include previously solved controls. Record separately the numbers recognized, given a replayable local lemma, and assigned a new full verdict. Keep one entire family of operator words out of template development. The most useful outcome would be a reusable lemma discovered on one family that closes another.

**4. Measure proof discovery and checking separately.** Changing one letter in a known type schedule was enough for the final induction. That observation makes the *distance from an existing proof* interesting, alongside search time, checking time and script size. Preserve the failed proof obligations and small counterexamples as benchmark inputs. A prover that rediscovers the changed letter from those inputs demonstrates more independence than one given the finished schedule. A prover that infers the necessary extra observation from the operator equations alone would go further still.

The near-term target is an invariant for the actual $Y(A_1)$ calls and their final application. The entrance in [431](431-combs.md) then requires this information at successively nested parameters. A full account of the 49-bit program, let alone its normal-form size relative to Melo, still needs that work.

## Replay

~~~sh
lake build Church.ForestOuter
printf '%s\n' 'import Church.ForestOuter' 'open Church.ForestReset.Algebra' \
  '#check outerT' '#check outerY' '#print axioms runsT' \
  '#print axioms outerY24' | lake env lean --stdin
python3 -BO phase_search49.py
python3 -BO -m unittest test_phase_search49
~~~

[The replay](../phase_search49.py) checks the syntax and the exact reduction to $r(r(\Omega))$ in five contractions. The type nonmembership and head-shape arguments are handwritten. The Lean results use the same abstract term algebra as 446.
