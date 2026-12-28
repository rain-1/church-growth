# 415. Seven launches and two recurrences that restore their own hypotheses

**All seven programs below lack full β-normal forms.** Four even diverge at weak head. In the first family a difference of two indices must be large enough for two cancellations. In the second the indices simply add, and a whole subtree of the program can be changed without affecting this addition.

Use ordinary β-reduction without η. A normal form means a full β-normal form, including under lambdas. Weak head evaluation stops as soon as the head is an exposed lambda or variable. Write $K_x=\lambda z.x$ with a fresh binder and take application left associatively. The [runtime probe](406-feedback.md) found two operators

$$
F\,a\,b=a\,b\,(\lambda c.a\,K_c\,b),\qquad
G\,a\,b=a\,b\,(a\,K_a\,K_b).
$$

For a rigid g and a positive Church numeral $C_n$, the first gives $F\,C_n\,g\to^* g^{[n]}I$ and the second $G\,C_n\,g\to^* g^{[n]}C_n$, where $I=\lambda z.z$. Indeed any positive iteration of a constant function returns its payload. The launches below supply the operator itself.

| [Probe row](../results/probe49.tsv) | Set X to | Source | Weak head |
|---:|:---:|---|---|
| 4 | F | $\lambda u v.(\lambda x.x\,x\,x)\,X$ | Returns |
| 109, 110 | F, G respectively | $(\lambda x.x\,x\,x\,x)\,X$ | Diverges |
| 125, 126 | F, G respectively | $(\lambda x.x\,(x\,x)\,x)\,X$ | Diverges |
| 196, 197 | F, G respectively | $(\lambda x.x\,(x\,x\,x))\,X$ | Returns |

We will prove weak-head divergence for both $X\,X\,X$, even with arbitrary further arguments. This suffices for the first two lines. On the third, $X\,(X\,X)\,X$ takes two head steps to $(X\,X)\,X$ with another argument. On the fourth, $X\,(X\,X\,X)$ immediately returns a lambda after one contraction. Under the binder its body starts with $X\,X\,X$ applied to the bound variable and one more argument. The body itself therefore has no full normal form. All these uses of head divergence concern the demanded head, even though constant functions elsewhere can erase arguments.

## The decrease behind both proofs

We use the [head-length lemma](407-relay.md). On a term with finite weak-head length, any β-contraction leaves finite length no larger. A forced head contraction strictly decreases that length. For an internal contraction, commute it past the first head step by contracting its residuals afterward, then use induction on the shorter length. At length zero an exposed head stays exposed. Thus an infinite succession of returns starting with a forced head step is impossible for a weak-head normalizing term. The rest of each return can use internal reductions freely.

## F. Subtraction makes a new gap

Put

$$
B_u=\lambda z.z\,u,\qquad J_u=\lambda z.z\,K_{z\,u},\qquad
T=J_F,\qquad P_0=J_T,\qquad P_{i+1}=B_{P_i}.
$$

Write $L(a,b)=\lambda c.a\,K_c\,b$, the operand that F appends. Its elementary reductions are

$$
L(F,b)\to^*J_b,\quad
L(J_u,b)\to^*B_b,\quad L(B_u,b)\to^*B_b,\quad
L(K_x,b)\to^*K_{x\,b}.
$$

The last follows by dropping the first argument of $K_x$. It gives $F\,K_x\,b\to^*x\,K_{x\,b}$ and hence the first identity. For the middle two use $J_u K_c\to^*c$ and $B_u K_c\to^*c$.

**Theorem.** For $j\ge i+2$ the prefix $F\,P_i\,P_j$ diverges at weak head.

First $B_u B_v\to^* u v$. Thus $P_i P_j$ reduces to $P_0 P_{j-i}$. At the base use $J_u B_v\to^* u v$, since $B_v K_{B_v u}$ reduces to $B_v u$. Two such cancellations give $P_0 B_{B_y}\to^* F y$. Applying the relay rules,

$$
 F\,P_i\,P_j
 \to^* P_i\,P_j\,P_{j+1}
 \to^* F\,P_{j-i-2}\,P_{j+1}.
$$

The new difference is $i+3$. It always pays for both cancellations on the next round. The return begins with two forced head steps and preserves any suffix, proving the theorem.

**Entrance.** Let $V=K_{F\,T\,P_1}$. In the following calculation all arrows are directed β-reductions. In addition to the rules above we use $J_u J_v\to^*J_v u$.

$$
\begin{aligned}
 F\,F\,F &\to^* F\,F\,T \to^* F\,T\,P_0
 \to^* T\,P_0\,P_1 \to^* P_0\,F\,P_1\\
 &\to^* F\,K_{F\,T}\,P_1 \to^* F\,T\,V
 \to^* T\,V\,B_V \to^* F\,T\,P_1\,B_V\\
 &\to^* T\,P_1\,P_2\,B_V \to^* F\,P_0\,P_2\,B_V .
\end{aligned}
$$

The final gap is exactly two. This explains why the third copy is already enough.

## G. An arbitrary choice disappears

In this section allow any $D(a,b)$ in the grammar

$$
D ::= a\mid b\mid D_1\,K_{D_2}.
$$

Fix the choice of D in the source, and use G for the resulting operator

$$
 G\,a\,b=a\,b\,(a\,K_{D(a,b)}\,K_b).
$$

The 49-bit examples take $D=a$. The choice $D=b$ saves one bit in each. Define $p(t)=G\,K_t$ and $W_i=p^{[i]}(G)$. Independently of D,

$$
p(t)\,z\to^*t\,(t\,K_z),\qquad p(K_t)\to^*K_t.
$$

Indeed $K_t$ simply discards the argument containing D. The second identity follows by reducing under the remaining binder.

**Lemma.** For all $i\ge0$ and all b,

$$
 W_i\,b\to^* G\,(p^{[i]}(b)),\qquad
 W_i\,K_b\to^*p(b).
$$

The second identity follows from the first using $p(K_b)\to^*K_b$. The first holds trivially at zero. Given both at i,

$$
 W_{i+1}\,b\to^*W_i\,(W_i\,K_b)
 \to^* W_i\,(p(b)) \to^*G\,(p^{[i+1]}(b)).
$$

**Theorem.** For any $i,j\ge0$ the prefix $G\,W_i\,W_j$ diverges at weak head.

By structural induction $D(W_i,W_j)$ reduces to some $W_\ell$. At a branch the lemma gives $W_r K_{W_s}\to^* p(W_s)=W_{s+1}$. The particular index $\ell$ will disappear.

$$
\begin{aligned}
G\,W_i\,W_j
 &\to^2 W_i\,W_j\,(W_i\,K_{D(W_i,W_j)}\,K_{W_j})\\
 &\to^* G\,W_{i+j}\,(W_{\ell+1}\,K_{W_j})\\
 &\to^* G\,W_{i+j}\,W_{j+1}.
\end{aligned}
$$

The two forced contractions again give a strict decrease if finite head length exists. In particular $G\,G\,G$ is already a seed, at $(0,0)$. Its successive pairs follow the triangular numbers $(i,j)=(m(m-1)/2,m)$, independently of the shape or size of D.

## Search and replay

[The recognizer](../delay49.py) operates on an arbitrary closed BLC source. At each step inspect its head and operands and match either recurrent family or the special entrance $F F F$. Otherwise take a forced head step, or descend into an exposed lambda body when checking full normalization. The action string records h for head contraction and l for descent. A variable head, a failed match at the budget, or a size cutoff gives no proof. The default budget allows 32 moves and inspects terms up to 2,000 bits.

The code checks the full finite F entrance by capture-avoiding β-substitution. It tests the elementary identities at fresh variables and checks recognition on four G templates with both indices from zero through six. The inductions are handwritten.

For a separate comparison the same procedure finds **20** full unknowns in [Lambweh's archived halting panels](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7/results/halting), including these seven. There is one at 47 bits, three at 48, eight at 49 and eight at 50. The 48-bit successes use $D=b$. The extra 49-bit input is

~~~text
0100000101110110110000001011101001011100011000110
~~~

This measures transfer against a named snapshot. Other provers may have found some of the same answers. No output-size improvement over Melo follows from these divergent cases.

~~~sh
python3 -BO delay49.py
python3 -BO delay49.py ../lambweh
~~~

The second command additionally prints the matching archived sources using the revision linked above.
