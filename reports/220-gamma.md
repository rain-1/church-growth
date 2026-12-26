# 198 bits to feed a Veblen value back into its own index

The [171-bit program](219-rows.md) let the input choose a finite Veblen row. Here the **output of one ordinal operation chooses the row of the next**. Input three already gives an index bound involving row $\varepsilon_1$.

Apply the following closed operator to the literal Church numeral $C_n=\lambda f x.f^{[n]}x$, starting at zero. Use full β-normalization without η. Only the operator counts.

~~~text
J = λg l z.l (λi.g i l z)
U = λl z.l (λi.z)
W = λb l.b (λg z.l (λi.i (g i) z)) (λz.l (λi.z))
H = λg b.b ((λj t.j (λi.i (g i) (j t))) J) b
A = λa.a H W a
D = λg x.x (g x) x

Gamma = λn.n A U D n n

000101010101100001010110000001011001000001110000101100111111010011110110000000011100001010111110101110110100000010111000000111100001011001111010110000111000110100000011100011000000101100111010101010
~~~

Expand the named abbreviations in place. Keep the local binder j. **Theorem.** The result is a literal numeral $C_{h(n)}$ for every input, with $h(0)=0$, $h(1)=1$ and

$$
\boxed{h(n)>F_{\Gamma_0}(n)\qquad(n\ge2).}
$$

The unshared answer size is $5h(n)+6$. This is a lower bound. We have no matching upper bound, global minimum length or direct output comparison against the 171-bit term.

## Which diagonal?

Use $\varphi_0(b)=\omega^b$. For $a>0$, $\varphi_a$ enumerates the common fixed points of the earlier rows, indexed from zero. The first fixed point of $a\mapsto\varphi_a(0)$ is the Feferman–Schütte ordinal $\Gamma_0$. This is also the first ordinal closed under finite sums and binary Veblen expressions starting from zero. For background see [Ranzi and Strahm, Definitions 5.3–5.4 and Remark 5.6](https://home.inf.unibe.ch/thomas.strahm/download/pdf/FIT.pdf#page=16).

Use $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$, $F_\lambda(x)=F_{\lambda[x]}(x)$. Our choice of fundamental sequences extends [note 217](217-descent.md). Write

$$
 \gamma_0=0,\quad\gamma_{j+1}=\varphi_{\gamma_j}(0),\qquad \Gamma_0[x]=\gamma_x.
$$

Below $\Gamma_0$ split off one last atom in a Cantor sum, retaining the prefix. Write an atom as $\varphi_a(b)$ with both arguments strictly smaller than the value. Such a spelling is unique. In particular evaluate fixed points before stepping. Write $\alpha\langle x\rangle$ for predecessor or fundamental-sequence step. At a limit argument b take $\varphi_a(b[x])$. For row zero take $(\omega^{c+1})[x]=\omega^c x$ and use the predecessor for 1.

For positive row a and argument zero or $c+1$, the rule is

| Row | Argument zero | Argument $c+1$, with $\mu=\varphi_a(c)$ |
|---|---|---|
| $d+1$ | $\varphi_d^{[x]}(1)$ | $\varphi_d^{[x]}(\mu+1)$ |
| limit | $\varphi_{a[x]}(0)$ | $\varphi_{a[x]}(\mu+1)$ |

Here $x\ge2$. The successor row iterates towards the next fixed point. At a limit row the approximants eventually belong to the fixed-point class of every earlier row, with the seed forcing them above the previous value when there is one. [Note 221](221-arity.md) gives the general justification. The choice $\gamma_0=0$ matters at equal numerical inputs.

## One constructor can do both jobs

Use well-founded, countably branching trees. There is a leaf Z and a node $J(t)$ with one child $t_i$ for every natural i. A tree is represented by its fold with a node handler l and leaf value z. Z is $\lambda l z.z$. The term J above implements exactly

$$ J(t)\,l\,z = l\,(\lambda i.t_i\,l\,z). $$

U has every child equal to Z. Call a tree positive if it is a node. Read out a tree on a fixed program input $n\ge2$ by passing D and $C_n$. The resulting numerical function on $y\ge2$ satisfies

$$
 R_Z(y)=y^n,\qquad
 R_{J(t)}(y)=R_{t_y}^{[y]}(y).
$$

Indeed $C_n C_y$ gives index $y^n$, and D obtains the branch at y and calls it y times. Tree induction with ordinary finite iteration gives totality and $R_T(y)>y$ for every T.

Here is the useful ambiguity. A node can perform the x calls required for a **successor**. It can also select the x-th branch for a **limit**. In the latter case the first call suffices for a lower bound.

### A comparison that tolerates delay

Give each tree two sets of ordinal labels, called **ordinary** and **padded** covers. Define both by recursion on the tree.

* Every tree covers 0 ordinarily. Only positive trees cover 0 with padding.
* In either mode, a positive label $\alpha$ requires a node. For each actual branch $i\ge2$ and every $2\le x\le i$, its child must cover in the same mode **either** $\alpha$ **or** $\alpha\langle x\rangle$.

The choice may depend on both i and x. A delay keeps the label but moves to a strict subtree. A padded cover implies an ordinary one. In either mode a cover of $\alpha+1$ implies a cover of $\alpha$. Indeed a child either already covers $\alpha$ or covers $\alpha+1$ and we apply induction to that child. Thus every padded cover also gives padded zero.

**Readout lemma.** If T covers $\alpha$ ordinarily and $y\ge x\ge2$, then $R_T(y)>F_\alpha(x)$. Induct on T. At zero label the leaf gives $y^n>x+1$ and nodes also beat successor by iteration. At a delay, the first call suffices by induction. At a limit use the first call with label $\alpha[x]$. At a successor the child covers the predecessor, so compare x calls one by one, keeping the actual argument at least the reference argument. Any extra calls increase the value. This proves strictness without assuming pointwise monotonicity in ordinal indices.

The padding lets a *single* term serve as both an ordinal code and an argument to the operation being constructed. At zero it buys a node whose children can be replaced during the fold.

## Exponentiation at the bottom

Write $s+t$ for replacing the leaves of t by s. In a fold with l fixed, this is composition of the two functions of z, with s applied first. The term W computes

$$
 W(Z)=U,\qquad W(J(t))=J(i\mapsto W(t_i)\cdot i),
$$

where the product denotes i copies by tree addition, starting with Z. This follows by folding b at the carrier of functions of z. The variable g in W supplies the already folded child functions. It is the one-constructor counterpart of the [Goodstein fold](163-goodstein.md).

We need the following properties for padded covers.

1. Replacing leaves by arbitrary trees preserves a cover. If s and t cover $\alpha,\beta$ and the ordinal sum is aligned (the prefix is retained in Cantor form), $s+t$ covers $\alpha+\beta$. For $\beta=0$ the inserted copies of s give its label everywhere by delays. For positive $\beta$, follow a branch in t and apply induction. Every step in the suffix retains the prefix. The same proof works for ordinary covers.
2. W preserves every padded label of its operand. At a node each positive number of copies preserves the last copy's labels. Apply induction to the child and use the cover rule.
3. If b has padded label $\beta$, then $W(b)$ has padded label $\omega^\beta$. At zero b is positive, so each relevant branch contains at least one positive copy. That gives the padded label 1. At a fixed point use property 2. At a limit exponent apply induction to the child's delayed or stepped label. At exponent $c+1$ a stepped child gives i copies of $\omega^c$, enough for x copies by retaining just the last x. A delayed child already gives the full label.

The construction therefore handles fixed-point absorption without having to commute an arbitrary fundamental sequence with exponentiation.

## The binary Veblen operation

Write $P(a,b)=a\,H\,W\,b$. At a leaf row this is W. At $a=J(t)$ the fold supplies $g_i=P(t_i,-)$. For any positive argument b, H folds b again, keeping **the original b as the leaf value**. With this value held fixed at $k=b$, the inner recursion is

$$
 \begin{aligned}
 V_k(Z)&=k,\\
 V_k(J(u))&=J\big(i\mapsto g_i^{[i]}(C)\big),\\
 C&=J\big(j\mapsto V_k(u_j)\big).
 \end{aligned}
$$

Then $P(J(t),b)=V_b(b)$. The two occurrences of j in the lambda program construct the outer node and C. In these equations j as a subscript is just a branch number. Well-foundedness follows by outer induction on a, inner induction on the operand with k fixed, and a finite number of calls on the smaller rows. All the inner results are positive when k is positive.

**Claim.** If a covers $\alpha$ ordinarily and b covers $\beta$ with padding, then $P(a,b)$ covers $\varphi_\alpha(\beta)$ with padding. It also retains every padded label of b and covers $\alpha$ with padding.

Induct on a. At Z use the W facts. In the node case prove the claims for $V_k(v)$ on all positive v, by induction on v with any fixed positive k.

* C retains every padded label of v. For label zero it is positive. For a positive label, apply the inner induction to the child covers. All relevant children carrying a padded label are positive. Each $g_i$ retains those labels by outer induction. The outer node can therefore delay, proving retention for $V_k(v)$.
* For a positive row label $\alpha$, each $t_i$ covers $\alpha$ or $\alpha\langle x\rangle$ for the comparison at x. The first $g_i$ call transfers that label with padding by outer induction and further calls retain it. Hence $V_k(v)$ covers $\alpha$. Zero is immediate.
* For row label zero the first call on C already supplies $\omega^\beta$ by outer induction, as every row tree covers zero ordinarily. Later calls retain it. If the desired Veblen value equals either argument, the preceding retention or transfer argument suffices.

It remains to consider a **normal** value $\lambda=\varphi_\alpha(\beta)$ with $\alpha>0$. If $\beta$ is a limit, C covers $\lambda$ by inner induction on each child's delayed or stepped argument label. The $g_i$ calls retain it. For the other cases fix $2\le x\le i$.

If the row child delays at $\alpha$, the first call already gives $\lambda$ from C with label $\beta$. Otherwise its label is $\alpha\langle x\rangle$. When $\beta=c+1$, every relevant argument child covers c by the predecessor observation. By inner induction the children of C cover $\varphi_\alpha(c)$, so C covers $\varphi_\alpha(c)+1$. When $\beta=0$, C covers both 0 and 1 because all its children are positive, including the leaf replacement k.

These are precisely the available seeds in the table. At a successor row, x calls of $g_i$ from that seed give the indicated approximant by outer induction. At a limit row one call suffices. Further calls retain the result. Thus the i-th branch covers $\lambda$ or $\lambda[x]$ for **every** $x\le i$ in range, which proves the claim.

The fold interpretation used here can be made relational. A realizer of a tree must work at each carrier relation closed under β-conversion, for related leaf values and handlers taking any branch family related on all literal numerals to a related result. The constructor equation proves that rule for J. W uses the induced function relation on the carrier. H uses the relation between operators taking tree realizers to tree realizers, then the tree relation for its inner fold. Equivalently, prove the ordinary substitution equations for folds at these specific carriers by tree induction. No extensional substitution on arbitrary untyped functions, evaluation under infinite binders or η rule is required.

## Feeding the answer back twice

Let $T_0=U$ and $T_{j+1}=P(T_j,T_j)$. U covers zero with padding. At each step the claim gives $T_{j+1}$ both of the following labels with padding.

$$
 \gamma_{j+1}=\varphi_{\gamma_j}(0)
 \quad\text{and}\quad
 \delta_{j+1}=\varphi_{\delta_j}(\delta_j),\qquad\delta_0=0
$$

For the first induction use the second copy just as a positive tree. For the second use its entire previous label.

| j | $\gamma_j$ | $\delta_j$ |
|---:|---|---|
| 0 | 0 | 0 |
| 1 | 1 | 1 |
| 2 | $\varepsilon_0$ | $\varepsilon_1$ |
| 3 | $\varphi_{\varepsilon_0}(0)$ | $\varphi_{\varepsilon_1}(\varepsilon_1)$ |

All stages stay below $\Gamma_0$ by closure. The readout lemma on the first label at $j=n$ gives the theorem. The second label gives an additional independent lower bound. We did not infer the first inequality from the ordinal ordering of the two labels.

At zero the positive root feeds $C_0$ to D as its final input, giving $C_0$ without inspecting the child. At one the leaf action $C_1 C_1$ reduces to literal $C_1$. Each node makes one call at one, so tree induction gives the same answer. This finishes strict numericality.

Run `python3 gamma.py` and `python3 -m unittest test_gamma`. [Note 221](221-arity.md) generalizes the very same handler to variable arity. [Note 222](222-replay.md) records the computational checks. The universal claims are handwritten proofs.
