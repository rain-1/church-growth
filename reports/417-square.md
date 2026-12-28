# 417. Two copies of a clock hidden in a word

**Rows 73, 87, 92, 114, 177 and 261 of [the feedback probe](406-feedback.md) all lack a full β-normal form.** The same automatic word test works for one, two and three copies in the [archived frontier](414-roots.md). The surprise is that a higher duplication factor does not make the proof longer. Every positive number of copies preserves the last two clocks.

We use β alone, including reduction under binders. Write $a\succ b$ if a reduct of a contains b as a subterm, possibly as the entire reduct. Each return below pays at least one contraction. These returns supply an infinite reduction. Our cores are relevant, meaning every binder is used, so the [non-erasing lemma](398-lower.md) rules out a full normal form. Strip an unused outer binder first, or contract a finite prefix to reach the core. Rows 73, 87 and 92 actually return a lambda at weak head.

Use $I=\lambda z.z$ and $K(x)=\lambda z.z\,x$. Square brackets enclose a composition word, leftmost letter outermost, with $[u\,v]\,z\to^*u(v\,z)$ for letters u and v. Outside brackets application associates left. Concatenation flattens nested words. Write a singleton as its letter. The words here denote lambdas.

## Rows 114 and 261. The copy invariant

Fix any positive integer m. Put

$$
 D(x)=\lambda y z.x(y^{[m]}z),\qquad U=\lambda x.x(D(x)).
$$

For word arguments, $D(x)\,y$ reduces to the composition word consisting of x followed by m copies of y. This is just substitution underneath the remaining binder. At $m=2$, giving $C_n=\lambda f z.f^{[n]}z$ as y and a rigid g as z produces $x(g^{[n^2]})$, where the square counts calls when the iterator is applied.

**Theorem.** Suppose a word w has the suffix

$$
 U\,D(a_1)\cdots D(a_r)\ U\,D(b_1)\cdots D(b_s)
$$

where each $b_i$ is itself a word of D letters, with arbitrary payloads. Both r and s can be zero. Then $U\,w$ has no full normal form, provided the terms are relevant.

**Proof.** Contract $U\,w\to w(D(w))$. Feed $D(w)$ through the final s letters from right to left. At each step prepend $b_i$ and copy the current word m times. The result z consists entirely of D letters and ends in $D(w)$. We have exposed $U\,z$ as a subterm.

Now $U\,z\to z(D(z))$. The rightmost letter of z gives w followed by m copies of $D(z)$. Each remaining letter prepends some word and copies everything accumulated so far. The suffix therefore has the form w followed by one or more copies of $D(z)$. Passing this result through the r intervening letters preserves a suffix of that form. We have reached the earlier U applied to a new word satisfying exactly the same hypothesis, since z consists solely of D letters. Repeat. ∎

Here are the original sources. Subscripts specify m.

~~~text
114 0100010110000110110100001100000011110011100111010
    (λa.a (λb.b a) a) U₂

261 0100011010000101100001100001100000011110011101010
    (λa.a a) T
    T x = x (K(U₁)) x
~~~

After the first β-step the launches are $U_2\,K(U_2)\,U_2$ and $T\,T$. The [word evaluator](../square49.py) discovers the sufficient suffix in a word of 103 letters with $(r,s)=(0,0)$ and in a word of eight letters with $(r,s)=(1,1)$, respectively. Neither verdict uses growth of the total word length.

## Row 92. Composition on the other side

~~~text
0100000101110110110000110000110000001111100111010
(λa b.a a a) W
W x = x (R(x))
R(x) y = y (B(x))
B(x) y z = x (y z)
~~~

This time a new block is supplied **to** the argument. Write $A=[R(W)\,W]$. The core $W\,W\,W$ reduces to $W\,A$. Indeed $W\,W\to^*B(W)(B(R(W)))$, then apply to W.

The following three-stage return keeps two earlier words in the calculation. Set

$$
 X_{-2}=W,\quad X_{-1}=A,\quad
 Y_0=[R(A)\,B(W)],\quad X_0=[A\,B(Y_0)] .
$$

First $W\,A$ reduces to $W(R(A))(B(W))$. Since $W(R(A))\to^*[A\,B(R(A))]$, this exposes $A\,Y_0$ and hence $W\,Y_0$. Then $W\,Y_0$ reduces to $W\,X_0$.

At stage i, $Y_i$ ends in $R(X_{i-1})\,B(X_{i-2})$, and $X_i$ ends in $A\,B(Y_0)\cdots B(Y_i)$. For the concatenation $E_i=Y_0\cdots Y_i$ define

$$
 Z_i=[E_i\,R(X_i)],\qquad
 Y_{i+1}=[E_i\,Z_i\,B(X_{i-1})],\qquad
 X_{i+1}=[E_{i-1}\,X_i\,B(Y_{i+1})],
$$

where $E_{-1}$ contributes no letters. These definitions preserve both suffixes.

1. $W\,X_i\succ W\,Z_i$. Expand $X_i(R(X_i))$ from its right end. Each B prepends its payload. The last W in A receives the result.
2. $W\,Z_i\succ W\,Y_{i+1}$. The final R sends $R(Z_i)$ to $B(X_i)$, so $Y_i$ receives $[X_i\,B(Z_i)]$. By the two-letter suffix of $Y_i$, an exposed subterm is $[X_i\,B(Z_i)](B(X_{i-1}))$. Expanding $X_i$ now exposes $W\,Y_{i+1}$.
3. $W\,Y_{i+1}\succ W\,X_{i+1}$. Its two-letter suffix exposes $X_{i-1}$ applied to $[X_i\,B(Y_{i+1})]$. The last W in the A of $X_{i-1}$ receives $X_{i+1}$, also when $i=0$.

Every stage pays for all three W contractions. The potentially enormous prefixes of the words never need inspection.

## Row 73. One more application to I

~~~text
0001000110100001100110010110001000000111100110110
λ_.(λx.x x) A
A x = x (x (x I (Q(x))))
Q(x) y z = x (z y)
~~~

Here A is local to this section. Put $J=K(I)$, $P_0=Q(A)$ and $P_{n+1}=\lambda z.P_n(z I)$. Since $J I\to^*I$, every $P_n I$ reduces to $\lambda z.A(z I)$. Hence

$$
 A P_n\succ P_n I (Q(P_n))\to^* A(Q(P_n) I)\to^* A P_{n+1}.
$$

The evaluator finds $A P_0$ in the computation of $A A$. A short symbolic return replaces a rather long prefix.

## Row 177. A reserve that evaluates to I

~~~text
0100010110101000011000000101111001110100111100010
(λx.x x x) H
H x = x (P(x))
P(x) y z = x (y z) (x I)
~~~

Write $R_x=P(x) I$, $D=P(I)$, $X_0=P(P(H)) H$, and $X_{n+1}=\lambda z.X_n z (X_n I) I$. The word evaluator enters $H X_1$ from $H H H$ and checks $X_1 I$ reduces to I up to the finite word identities. For every $n\ge1$ this gives $X_n I\to^*I$ by induction and confluence.

Fix $X=X_n$ with $n\ge1$. For any z, $X z\succ X_0 z\to^*H((H z) R_H)(H I)$. In particular $X z\succ H z$. Define $Y=P(P(X)) R_H$. Then

$$
 H X\succ (H(P(X)))R_H\to^* X Y (X I)\succ H Y.
$$

We need the identity reserve one level deeper. For any b,

$$
 Y b\to^*X(R_H b\,R_X)(X I),\qquad
 R_H I\to^* D D,\qquad R_X I\to^* I.
$$

Thus $R_H I\,R_X\to^*D D R_X\to^*R_X I I\to^*I$, proving $Y I\to^*I$.

Put $V=P(P(Y)) D$. We have $V z\to^*Y(z R_Y I) I$ and $R_Y I\to^* I$, hence $V I\to^*I$. Consequently

$$
 H V\to^* Y(P(V) R_Y I) I\to^* I
$$

because $P(V) R_Y I\to^*V(R_Y I)(V I)\to^*I$.

Finally $H Y\succ R_H(P(Y))\to^*Y V (Y I)$. This contains $X(R_H V\,R_X)$ after expansion. Now $R_H V\to^*H V (H I)\to^*D$, and $D R_X\to^* X_{n+1}$ by reducing under the binder. Thus $H Y\succ X X_{n+1}\succ H X_{n+1}$. This closes the return.

## Row 87. Equal powers cancel in pairs

~~~text
0100000101110101100000011100101011010110000110110
(λa b.a b a) F
F a b = a (b b a (K(b)))
~~~

Write $G(b,a)=b\,b\,a\,K(b)$. The body after exposing the first binder contains $F F x K(F)$ with x the bound variable. For $b=K^{[n]}F$, $b b\to^* F F$ since $K(t) K(t)\to K(t)t\to t t$. For any y put $z=G(y,F)$. Then

$$
 F F y b\to^*z\,G(b,z)\to^* z(F F z\,K(b)).
$$

This regenerates the same subterm with n increased by one. The variable head of the surrounding body does nothing to prevent the infinite reduction.

## What the search checks

Run `python3 -BO square49.py` from the repository root. The checker reads the [original bit strings](../results/open49.tsv), tries at most twelve successive forms and only applies its subterm test to a relevant core. A prefix move contracts a forced head redex or drops a binder whose body is closed. The code recognizes the literal operators above and evaluates applications of words from right to left, caching previous results. It looks for the displayed hypotheses at **every** call. The printed final count on a word proof is the number of letter operations on cache misses, with a cutoff at 4,000. The finite search does not guess divergence on exhaustion.

For example, the extra letter $L(x)$ acts as $L(x)y=y(x I)$. The rules include $P(x)y=[L(x)\,x\,y]$ for row 177 and $Q(x)y=[x\,K(y)]$ for row 73. Each identity is β-conversion by substitution under the remaining binder. The evaluator may delete identity letters and flatten nested word representations. Even a trailing identity is harmless since a word represents a lambda, so $\lambda z.f z$ reduces to f up to renaming when f is a lambda. No general η rule is used.

Each successful subcall on words is a finite β-conversion. A partially executed call can therefore expose a recurrent subterm inside a β-equivalent relevant expression. Relevance still holds since the representations and their expansions only introduce used binders. Nonexistence of a full β-normal form transfers back by confluence. The infinite returns themselves use directed reductions. Their proofs are handwritten. This analysis gives no size comparison for a normalizing source and no general conclusion on weak-head divergence.
