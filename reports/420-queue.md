# 420. How row 148 builds a queue of delayed operators

The [feedback probe](406-feedback.md) found an unusually productive 49-bit program at [row 148](../results/probe49.tsv).

~~~text
0100010110101000000101011100000011110011101010110
(λu.u u u) H
H = λa b.a (λc d.b (c d)) b a
~~~

We study weak-head β-reduction without η. Write $Bt=\lambda c d.t(c\,d)$ and $B^k t$ for k nested instances of this constructor. Thus $H\,a\,b\to^2 a\,(Bb)\,b\,a$. With $a=C_n$ and $b=g$ a fresh variable, the response is $g^{[n+1]}C_n$, since each B layer sends the final argument into the preceding application and wraps the result in g. The program itself computes $H\,H\,H$.

**Result of this note.** After a finite prefix we can follow the actual head reduction with two queue rules. Their shapes and the entry point are checked directly on the source by [queue49.py](../queue49.py). Any infinite run of this queue proves weak-head divergence. [421](421-cursor.md) takes up the infinite argument.

## Primitive machine

Keep a nonempty list $[t,a,b,\ldots]$ denoting a left-associated application with head t. The full machine has just three moves.

| Prefix | Replacement | Forced β-steps |
|---|---|---:|
| $[u\,v]$ | $[u,v]$ | 0 |
| $[H,a,b]$ | $[a,Bb,b,a]$ | 2 |
| $[Bt,a,b]$ | $[t,a\,b]$ | 2 |

A suffix always passes through unchanged. A rigid atom has no rule. A step requiring more arguments than the list contains also has no rule. The first move is only a change of parentheses between syntax and the list. The checker verifies the other two by substitution on the de Bruijn syntax with arbitrary free arguments. It then uses exact structural sharing to represent the trees.

Induction gives the useful identity

$$
(B^k t)\,a_1\cdots a_{k+1}
\to^{2k} t\,(a_1\cdots a_{k+1}).
$$

Repeated B's borrow a long segment of a queue, saving it as a single application. When this application reaches the head the whole segment reappears.

## Where the large operators come from

Let $C=B^2H$, $D=C\,C$, $U=(BC)\,C\,C$ and $V_i=B^i U$. First,

$$
C\,r\,s\,t\to^*H\,(r\,s\,t),\qquad
U\,r\,s\to^*H\,(D\,r\,s).
$$

Thus with $M=r\,s\,(B^2x)$,

$$
\begin{aligned}
U\,r\,s\,x
 &\to^* H\,(D\,r\,s)\,x\\
 &\to^* H\,(C\,r\,s)\,(Bx)\,x\,(D\,r\,s)\\
 &\to^* H\,M\,(Bx)\,(C\,r\,s)\,x\,(D\,r\,s)\\
 &\to^* r\,s\,(B^2x)\,(B^2x)\,(Bx)\,M\,(C\,r\,s)\,x\,(D\,r\,s).
\end{aligned}
$$

With $V_i$ as head, $r$ packages $i+1$ arguments and s is the next one. After the reduction all $i+2$ of these leading arguments are restored in order. The first changed position is the one occupied by x. This is the first hint of the queue structure.

The opening really reaches this family. Suppressing suffixes,

$$
H\,H\,H\to^* H\,((BH)\,H)\,(BH)\,\ldots
\to^* H\,(H\,C)\,(BH)\,\ldots
\to^* H\,C\,C\,(BH)\,\ldots
\to^* H\,U\,(BH)\,\ldots
\to^* U\,C\,(BH)\,U\,\ldots .
$$

Write $E=(BH)\,V_2\,V_2$. The U rule gives $C\,(BH)\,V_2\,V_2\,V_1\,\ldots$, hence $H\,E\,V_1\,\ldots$. By two more uses of H this exposes $V_2\,V_2\,V_3\,V_2\,(V_2\,V_2)\,V_1\,\ldots$.

Tracking the repeated segments under B led to the following names. They abbreviate literal trees, without any further reductions in their definitions.

~~~text
P   = V₅ V₅ V₁₀ V₁₂ V₁₂ V₁₃
Z   = V₁₀ V₁₂ V₁₂ V₁₃ V₁₃ V₁₂
R   = Z (B² P)
X   = C Z (B² P)
Xᵢ  = Bⁱ X
A   = R (X₄ X₇ X₁₂ X₁₂ X₁₁)
Q(t) = R (X₇ X₁₂ X₁₂ X₁₁ t)
~~~

The discovery process used guesses about repeating structures. The replay needs only the above definitions. It skips directly to the desired states using the three primitive moves.

## The exact prefix rules

Use $A_i=B^i A$. A star below stands for one argument whose contents we forget. Stars at different positions need not be equal. Let $L(z)$ be this list of sixteen entries, writing an integer i for $B^i z$.

~~~text
2 5 4 * 6 8 8 8 9 8 * 9 11 11 10 *
~~~

We record just a prefix of each result. In every case at least **three more arguments** follow the reported prefix. These are available even if no additional arguments were supplied beyond the displayed input.

| Initial list | Guaranteed prefix | H moves | B moves | Actual result length including head |
|---|---|---:|---:|---:|
| $H,H,H$ | $A_2,A_5,A_7,A_{15},A_{18},A_{20}$ | 2,170 | 12,993 | 4,299 |
| $A,x,y,z,d,e,f$ | $x,By,y,Q(x),L(z)$ | 221 | 1,346 | 448 |
| $Q(t),x,y,z,d,e,f$ | $t,x,y,z,L(d)$ | 184 | 1,125 | 375 |

The L in each line is spliced into the list. The input variables in the last two lines are distinct rigid symbols. In particular the last two lines require **six** arguments each. We rely on the extra three arguments in a stored prefix to pay for the uninspected final positions. No reasoning by η-extension is involved.

**Finite proof.** Run the primitive machine for 30,282, 3,133 and 2,618 moves respectively, counting the zero-cost application splits as moves. Compare the resulting prefixes structurally at every position except the three stars. Verify both column counts and the entire list length. These are the checks in the function `raw`. The first line occurs 30,327 forced β-steps after the original launch, including the first self-application. The latter two runs never evaluate a rigid head. Consequently the same paths are valid by substitution for arbitrary arguments, including open ones. In particular no expression occupying a star is assumed to terminate.

## A machine using the shorter rules

Each token carries a nonnegative delay k, meaning k B layers. Tokens can be A, a parameterized Q, an application, a rigid variable or a star. The state is an explicit prefix with at least three further arguments implicit. At the head, take the next $k+1$ explicit operands and call their left-associated application r.

* At $B^k A$, require two more explicit operands y and z. Replace by the prefix $r,By,y,Q(r),L(z)$.
* At $B^k Q(t)$, require three more explicit operands y, z and d. Replace by $t,r,y,z,L(d)$.
* At a delayed application, expose the application followed by r and retain all later operands. An undelayed application simply splits at no cost.

Afterward flatten undelayed applications at the head. All these moves preserve the prefix interpretation. For A and Q use the B identity followed by the corresponding line of the table. The unused final arguments in that line can always be supplied, and the output has its own new reserve. For a delayed application the B identity leaves all the remaining operands untouched. Flattening only exposes the already present syntax. There is no rule on a star or a rigid variable, and no conclusion on a failed demand check.

Every A or Q step uses forced β-contractions. A positive delay also uses forced β-contractions. A sequence of just undelayed splits terminates because the tree is finite. Thus an infinite queue execution certifies a genuine weak-head diverger, even though we systematically forget almost all of the generated arguments.

## A finite observation

After 294,549 queue updates from the first line of the table, the first 37 delays are

~~~text
8 16 20 39 43 50 54 57 80 84 91 95 98 109 113 120
136 140 147 151 154 177 181 188 192 207 211 218 222
225 236 240 247 251 254 261 260
~~~

The first 36 increase strictly and no adjacent increase exceeds 23. The final decrease by one is worth remembering. To prove divergence using these numbers one must still identify the operators beneath the delays, verify the rule that regenerates the list, and show that the supply of arguments never runs out. These are the questions of [421](421-cursor.md).

~~~sh
python3 -BO queue49.py
~~~

This runs the syntax checks, all three raw replays and the finite experiment. By itself it proves the indicated finite reduction facts. No timeout or length of trace is used to classify a program.
