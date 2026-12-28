# 407. The relay deletes one letter and squares the rest

**Runtime row 14 diverges at weak head.** Case A of [392](392-latent.md) is the program

~~~text
0100010110101000000101110100101110000111100011010
(λu.u u u) H
H = λa b.a b (a (λc.a (λz.c)) b)
~~~

Use β-reduction with no η rule. Weak head evaluation contracts on the left spine until a lambda or a variable head appears. All our source terms are closed. The result also excludes a full β-normal form.

[405](405-demand.md) followed the ordinary head execution for 52,790,772 steps. Its stack can shrink, and a relay can raise the future demand of an argument. Instead we simplify selected arguments **before** they are forced. Just 341 β-contractions suffice to enter a family whose future we can read from a word in two letters.

## Why these shortcuts prove divergence

Write $K_x=\lambda z.x$, $R_a=\lambda c.a(K_c)$ and $S(x)=\lambda z.x(x z)$, always using fresh binders. Let $M=\lambda x.S(x)$ be Church two. H has the rule

$$
H\,a\,b \longrightarrow^2 a\,b\,(a\,R_a\,b).
$$

All arrows below allow contraction inside terms. A suffix of arguments can be carried along unchanged. A displayed ellipsis on a reduction means additional arguments after the indicated prefix.

Recall the [head-length lemma](115-spine.md). If a term has finite head length, any one β-contraction leaves finite head length no larger. Induct on the length. At zero the weak head form persists. A head contraction lowers the length. An internal contraction commutes past the first head step by contracting its zero, one or several residual copies after the head step. Apply the induction hypothesis successively there. The term obtained after the internal contraction first can therefore finish within the original length, counting its own head step.

Consequently any path starting with one actual head contraction strictly lowers finite head length, even when followed by arbitrary internal simplifications. We will exhibit such a path back to our family at each round.

## Two letters and one relay

A word w acts on syntax from right to left, using $h(x)=H\,x$ and $s(x)=S(x)$. For example $hhs(x)=H(H(S(x)))$. Write $[w]=\lambda x.w(x)$. The square is spelled with a lambda so the following are **directed** β-reductions.

$$
s(K_x)\to^*K_x,\qquad h(K_x)\to^*s(x).
$$

Indeed $S(K_x)$ discards the inner application. Under its remaining binder, $H(K_x)$ has body $K_x\,y\,(K_x R_{K_x}\,y)$, which reduces to $x(x y)$.

For $w=v h s^j$ with $j\ge1$ put $P=[w]$. Applying P to $K_x$ lets each trailing square disappear. The last h becomes one square. Hence

$$
R_P=\lambda x.P(K_x)\to^*[vs].
$$

Also $S([u])\to^*[uu]$ by substituting twice inside the binder. Thus $s^j([u])\to^*[u^{2^j}]$, where the exponent on a word denotes concatenation.

## Forcing and recovery

Say that t forces if, for every x, $t\,x\to^*x\,\vec a$ for some **nonempty** argument list. The reduction must leave that occurrence of x intact. Three observations give all the control over the stack that we need.

1. For any word w, $w(x)\,y$ reaches x with at least one argument. At the empty word this is already $x\,y$. For the outer h use $H\,t\,y\to^2 t\,y\,(\cdots)$ and for s use $S(t)\,y\to t\,(t\,y)$. Apply induction to the remaining word in each case. In particular $H\,[w]$ forces, since $H\,[w]\,x$ passes a fresh argument to $[w]\,x$.
2. If t forces, so do $h(t)$ and $s(t)$. For the square, $t(t\,x)$ reaches $(t\,x)\,\vec a$, then x with arguments. In fact for **every** word v we have
   $$
   v(t)\,x\to^*t\,x\,\ldots
   $$
   with the pair $t\,x$ still intact. Induct on v. An outer h strips off immediately. For an outer s, write $p=u(t)$ for the remaining word. Use that p forces to send $p(p\,x)$ to $(p\,x)\,\vec a$, then apply induction to $p\,x$.
3. Put $F=[hhhh]$, $U=R_F$ and $Q=R_{H\,U}$. This particular Q forces. Indeed
   $$
   Q\,x\to H\,U\,K_x\to^2 U\,K_x\,(U\,R_U\,K_x).
   $$
   The function $U\,K_x$ reduces to $F\,K_{K_x}$ and then to $hhs(x)$ by the two letter identities. Observation 1 applies with $U\,R_U\,K_x$ waiting.

## The infinite family

**Theorem.** For any forcing q, any word w with at least two h's and ending in s, and any suffix of arguments, $H\,[w]\,q$ with that suffix diverges at weak head.

Write $w=v h s^j$ as above. Put $P=[w]$ and $D=[(vs)^{2^j}]$. Suppressing the original suffix, start with the actual two head contractions

$$
H\,P\,q\to^2 P\,q\,(P\,R_P\,q).
$$

Here $P\,q$ reduces to $w(q)$, which forces by observation 2. Thus we reach $P\,R_P\,q\,\ldots$ with this entire prefix intact. Simplify the relay inside that prefix. The square identity gives

$$
P\,R_P\,q\to^* v\bigl(H\,(s^j([vs]))\bigr)\,q
\to^*v(H\,D)\,q.
$$

By observation 1 the term $H\,D$ forces. By observation 2 we recover **$H\,D\,q$** with a possibly longer suffix. The new word ends in s. If the old h count was c, its successor has

$$
c'=2^j(c-1)\ge 2.
$$

This closes the induction. A finite head length would strictly decrease at every round, a contradiction.

For the seed $hhhs$, the first h counts are $3,4,6,10,36,70,276,1100$. The jump from 10 to 36 occurs because two squares are waiting at the end of the word. The proof does not need these counts to grow. Even $c=2,\ j=1$ survives.

## How A enters the family

Here is a short derivation of the prefix. A literal β-certificate follows below. In addition to F, U and Q define

$$
L=[hh],\quad C=H(H F),\quad J=H M,\quad V=[hs],\quad B=K_{K_{K_{K_C}}}.
$$

C forces by observations 1 and 2, starting with $H F$. We have $R_H\to^*M$, $R_L\to^*V$ and $R_V\to^*M$ by the two letter identities. Also $R_M\to^*K$ where $K=\lambda x.K_x$, so

$$
J\,x\to^* x(x(K_{K_x})),\qquad J\,H\to^* L,\qquad J\,L\to^* C .
$$

Indeed $H(K_{K_x})\to^* K_x$, while $L(K_{K_L})\to^* S(L)\to^*F$. The first contraction of A gives $H\,H\,H$. Therefore

$$
H\,H\,H \to^* H\,H\,L \to^* H\,L\,C
\to^* L\,C\,(L\,V\,C).
$$

The function $L C$ reduces to $hh(C)$ and forces. We reach $L\,V\,C$ with extra arguments. Strip the outer H and then use the rule of H again.

$$
L\,V\,C\to^* H\,V\,C\,\ldots
\to^* V\,C\,(V\,R_V\,C)\,\ldots
\to^* H\,(S(C))\,(H\,(S(M))\,C)\,\ldots
$$

Since $H(S(C))$ forces, this exposes $H\,(S(M))\,C$. Write $N=S(M)$. We have $N\,x\,y\to^*x(x(x(x\,y)))$ and $R_N\to^*K$ by $M\,K_x\to^*K_x$. Consequently

$$
H\,N\,C \to^2 N\,C\,(N\,R_N\,C)
\to^* C(C(C(C\,B)))\to^* C\,B\,\ldots
$$

where C forces three times. Now

$$
C\,B\to^* H\,F\,B\,\ldots\to^* F\,B\,(F\,U\,B)\,\ldots .
$$

Each H peels one K when there are at least two. Thus $F\,B\to^* S(C)$, which forces. This exposes $F\,U\,B$. Strip two of the four H's, keeping B as the first external argument, and expand the third.

$$
F\,U\,B\to^* H\,(H\,U)\,B\,\ldots
\to^* H\,U\,B\,(H\,U\,Q\,B)\,\ldots .
$$

This time $U\,B\to^*F\,K_B\to^* K_C$. The next pair of head steps produces $U\,B\,(U\,R_U\,B)\,(H\,U\,Q\,B)\,\ldots$, reducing to $C\,(H\,U\,Q\,B)\,\ldots$. C forces once more. We have reached $H\,U\,Q\,B\,\ldots$. Reduce just the first U to $[hhhs]$, leaving Q unchanged. The theorem applies.

## Replay and scope

Run `python3 -BO relay49.py`. The [checker](../relay49.py) starts from the original 49 bits. It interprets an embedded list of redex paths by capture-avoiding substitution. A bare integer requests that many head steps. An instruction of the form `a.b` contracts a single redex at path $0^a1b$, with b a possibly empty binary string. Zero enters a function or lambda body and one enters an argument. No algebraic shortcut is trusted by this replay.

The certificate takes 196 head steps interspersed with 145 internal contractions. Its final syntax has 108,533 bits and is literally $H\,[hhhs]\,Q\,B$ followed by 61 more arguments. This count measures a chosen path through the reduction graph. The much longer ordinary head trace of [405](405-demand.md) is consistent with it.

The code also checks the two letter identities at a fresh variable and prints the first eight symbolic rounds. The universal divergence argument is handwritten. The proof requires the word and forcing hypotheses only after the prefix, so it applies to any other program that can reach the same family. It gives no classification for all 49-bit programs.
