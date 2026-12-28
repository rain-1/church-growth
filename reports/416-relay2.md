# 416. A computation that hides its successor under more and more lambdas

**Six full divergences.** The 49-bit sources at rows 16, 18, 48, 60, 150 and 274 of [the feedback probe](../results/probe49.tsv) all return a lambda. None has a full β-normal form. We use ordinary call-by-name for weak head, full β-reduction under lambdas for normalization, and no η. In particular a λ discovered by the launch can hide an infinite supply of additional λs.

| Row | Original source in BLC | Head β-steps to the first λ |
|---:|:---|---:|
| 16 | `0001000001011101011000000110010110110000111000110` | 0 |
| 18 | `0001000001110110000001011101001011100111000111010` | 0 |
| 48 | `0001000110011010000001011101001011100111000111010` | 0 |
| 60 | `0001000110100001011000000110000001011011011111010` | 0 |
| 150 | `0100010110101000000101100101101100001110001100010` | 74 |
| 274 | `0100011010000110000001011101001011100111000111010` | 4 |

Application associates left. Write $K_x=\lambda z.x$ with a fresh binder, $I=\lambda z.z$, and $K^d x$ for d unused binders around x. A rigid head is a variable, possibly applied to arguments. By confluence a finite β-reduction preserves the full answer if it exists. Under an unapplied lambda and in any operand of a rigid head the full answer must have a strictly smaller subtree. We use this descent even when obtaining the smaller problem takes many internal β-contractions.

## The common relay of 18, 48 and 274

For $n\ge1$ put

$$
H_n\,a\,b=a\,b\,((a^{[n]}K_a)\,b),\qquad S(x)=\lambda z.x(x\,z).
$$

Brackets mean iteration. Write $H=H_2$. The three launches are

~~~text
 18  λ_.(λx y.x x) H     →  λ_.λy.H H
 48  λ_.(λx.x (x x)) H   →  λ_.H (H H)
274  (λx.x x) (λx.x H)   →* H H
~~~

For every n, $H_n K_x$ reduces to $S(x)$ under its remaining binder, because one or more applications of $K_x$ discard their seed.

Form words w from the operations $h_k(x)=H_k x$ and $s(x)=S(x)$, applied right to left. Use $t=w(H_j)$ with $j\ge1$. For any x and c we have
$$
t\,x\,c\ \longrightarrow^*\ x\,\ldots\,c\,\ldots
$$
with c intact as an operand of x. For a bare $H_j$ this follows immediately. An outer $h_k$ passes an extra argument to the shorter word, preserving the existing suffix. For $s(u)$ first use the induction on $u\,(u\,x)\,c$. This exposes $u\,x$ with at least c waiting. Apply induction once more to $u\,x$ on the first waiting argument. The application preserves that argument and the suffix.

**Relay theorem.** Write $H_n\,t=v(H_k(S^i(H_j)))$ by taking the innermost h in the entire word, including its initial $h_n$. If $k\,2^i\ge2$ then $H_n\,t$ has no full normal form. This conclusion also holds on a rigid y followed by any suffix. At rows 18, 48 and 274 we have $k=j=2$ and $i=0$.

First strip v. Put $T=H_k\,u$ with u a word on some $H_j$. Then $T\,x$ exposes x with at least one argument by the word property applied to $u\,x\,((u^{[k]}K_u)\,x)$. All words on T have this same property. Indeed $H_\ell\,p\,x$ exposes $p\,x$ with an extra operand. For a square, $S(p)\,x\to p(p\,x)$ exposes $p\,x$ with at least one operand because p has the property. This induction actually shows $v(T)\,x\to^*T\,x\,\ldots$ with any suffix preserved. For a term without a supplied y we can apply it to a fresh variable. A term with a normal form still has one after this operation, since substituting a variable into a normal form creates no β-redex.

Now consider $H_k\,u\,y$ with $u=S^i(H_j)$. We have
$$
H_k\,u\,y\to^2 u\,y\,((u^{[k]}K_u)\,y).
$$
By the word property we find $(u^{[k]}K_u)\,y$ as an intact argument under the rigid head y. Only **squares** remain in u, so applying u acts as $2^i$ iterations of $H_j$. Thus
$$
 u^{[k]}K_u\to^*H_j^{[k\,2^i]}K_u
   \to^*H_j^{[k\,2^i-1]}(S(u)).
$$
The second step is the $H_j K_u$ identity proved above. At least one $H_j$ remains. Applying this whole expression to y and peeling all but the innermost $H_j$ exposes
$$
 H_j\,(S^{i+1}(H_j))\,y\,\ldots .
$$
This is again admissible since $j\,2^{i+1}\ge2$. Each round passes through an operand of a rigid head and hence needs a strictly smaller normal form. The infinite descent is impossible. The distinction between h and s matters here. An application $(H_k\,p)\,x$ passes x to p with extra arguments. It cannot in general be rewritten as $H_k\,(p\,x)$.

## Row 16 and a syntactic test using two different paths

Put
$$
Q_b=\lambda z.b\,K_z,\qquad F\,a\,b=b\,(b\,a\,Q_b).
$$
Row 16 is $\lambda\_.(\lambda x y.x\,y\,x)\,F$, hence $\lambda\_.\lambda y.F\,y\,F$. In particular the middle operand y will be rigid. In fact **any** middle operand works.

Call a context demanding if we can trace a path to the bare hole using only unapplied lambdas and operands of rigid variables bound along the way. We allow the identity context. If a filled context has a normal form then so does the plugged term, with at most as many nodes. Other uses of the same hole elsewhere are harmless.

For $F=\lambda a b.B$ perform two tests on B.

1. With b treated as rigid, find a demanding occurrence of **a**. The permitted heads are b and variables bound farther inside.
2. With b treated as an operator, find **$b\,P\,Q$** at the end of a nonempty path. Descend under binders, into operands of variables bound below b, and into the sole operand of any unary call $b\,u$. Here P is arbitrary. Require $Q=b$ or $Q=\lambda z.b\,J[z]$ with a demanding occurrence of z in J.

These paths need not agree. For row 16 the first steps through two applications with rigid head b to a. The second takes just one unary step and stops at $b\,a\,Q_b$.

**Lift theorem.** If both tests succeed then $F\,x\,F$ has no full normal form for any x. More generally, the last F can be any lift, meaning an operator S such that $S\,z\to^* F\,D[z]$ on fresh z for a demanding context D. F itself is a lift. If S is a lift then so is $\lambda z.S\,J[z]$ for any demanding J, by composition.

By test 1, normalization of $F\,x$ requires x at a strictly smaller size. The unapplied binder over b pays at least one node. Thus normalization of $S\,x$ for any lift S requires x at strictly smaller size too. Suppose now $R\,x\,S$ normalizes with R and S lifts. It reduces to $F\,D[x]\,S$ for the context supplied by R. Test 2 gives a mandatory descendant $S\,P'\,Q'$ at strictly smaller size. Indeed every unary step is now an application of the lift S. Every other step descends through a lambda or a rigid operand. And $Q'$ is again a lift by the composition rule. This repeats the same problem on a strictly smaller normal form, a contradiction.

## Row 150. A finite stack cannot consume a quadratic supply of binders

Here F has an extra operand. For fixed $m,d\ge1$, use
$$
Q_b=\lambda z.b\,(K^d z),\qquad F\,a\,b=b\,(b\,a\,Q_b)\ \underbrace{I\cdots I}_{m}.
$$
Row 150 is $(\lambda x.x\,x\,x)\,F$ with $m=d=1$. The extra identity consumes a returned lambda, so the preceding unary test no longer applies.

Put $R_0=F$ and $R_i=\lambda z.F(K^{di}z)$ for $i>0$. Then $Q_{R_i}\to^* R_{i+1}$. The central family, with arbitrary x, is $U_i(x)=R_i\,x\,R_{i+1}$. The identity
$$
U_i(x)\to^* F\,(K^{d(i+1)} U_{i+1}(K^{di}x))\ I\cdots I
$$
uses m trailing identities. To see it, first reach $F\,(K^{di}x)\,R_{i+1}$ and expand F. The inner call is $R_{i+1}\,(K^{di}x)\,Q_{R_{i+1}}$, giving exactly the successor. The outer $R_{i+1}$ puts it under $d(i+1)$ unused binders.

For any u, $F\,u$ on m copies of I reduces to u on $Q_I$ and $2m-1$ copies of I. Thus the original $F\,x\,F$ starts with $U_0(x)$ and $2m$ waiting arguments. More generally consider $U_i(x)$ with an arbitrary finite suffix of length s. The next round adds $2m$ operands but **$d(i+1)$ binders**. Each binder consumes one waiting operand if available and otherwise remains as an unapplied lambda. Either way full normalization must continue into the successor, and the next stack length is
$$
s'=\max(0,s+2m-d(i+1)).
$$
The stack eventually empties and thereafter the number of unconsumed lambdas grows without bound. A finite full normal form is impossible. In row 150 the lengths at entry to successive rounds start $2,3,3,2,0,0$. The source reaches weak head in 74 β-steps.

## Row 60. Every trip adds a layer to an argument

Use
$$
A_b\,e\,f=f\,e\,b,\qquad T_b\,c\,d=d\,A_b,\qquad X\,b=b\,T_b\,b.
$$
Row 60 is $\lambda\_.(\lambda x.x\,x)\,X$. The body diverges at weak head. Let a be i iterations of the operation $b\mapsto A_b$ on X. Then
$$
X\,a\to a\,T_a\,a\to^* X\,T_a\,X
\to T_a\,T_{T_a}\,T_a\,X
\to^* T_a\,A_a\,X\to^* X\,A_a.
$$
For each layer $A_b$, the first peeling step exposes $A_b\,T_a\,b$ and the next exposes $b\,T_a\,b$. Thus the entire round costs $6+4i$ forced head contractions. Any suffix survives forever. In this example the stack can return to the same shape while the carried argument grows.

## Replay and transfer

[The recognizer](../relay2_49.py) operates on syntax. There is no list of exceptions indexed by source. From a closed term it searches up to 32 nodes in a breadth-first traversal, cutting off terms longer than 1,500 bits. Its permitted steps are a forced head contraction (h), entering a binder with no waiting arguments (b), or entering an operand of a rigid head (zero-based integer). Every decision includes a path and a final rule. The replay verifies the path, the rule and selected local identities, and computes all six weak-head lengths separately. The universal arguments are handwritten.

With [Lambweh at 02892ad](https://github.com/rain-1/lambweh/tree/02892adf2bd04c4620a14285cc6d58a410018ec7) beside this project, run

~~~sh
python3 -BO relay2_49.py
python3 -BO relay2_49.py ../lambweh/results/halting/remaining{45,46,47,48,49,50}.csv
~~~

| Bits | Full unknowns in archive | Detected full divergences | From lift theorem |
|---:|---:|---:|---:|
| 45 | 23 | 0 | 0 |
| 46 | 101 | 0 | 0 |
| 47 | 557 | 10 | 7 |
| 48 | 1,169 | 5 | 4 |
| 49 | 2,341 | 31 | 26 |
| 50 | 5,013 | 44 | 39 |

All 31 at 49 are disjoint by bit string from [the first transfer](../results/transfer49.tsv) and [the second](../results/roots49.tsv). They include the six discovery programs. Of the 173 questions in [the combined roster](../results/open49.tsv), these rules recognize exactly those six. A missed pattern or cutoff is inconclusive. The counts measure coverage of those archives and do not exclude independent proofs elsewhere.
