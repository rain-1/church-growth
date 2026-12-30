# 564. Five neighbouring leaves can spell either S or K

[Parenthesis compiler and checks](../synthesis564.py) · [The direct-push obstruction](559-budget.md) · [The 76-bit basis producer](560-supply.md)

**A 79-bit fold produces an ordered list of arguments with an unexpected property.** Keep every leaf, keep their order and vary only the parentheses. Every closed lambda term occurs in this way for every sufficiently large input. There is even a five-leaf stretch admitting both S and K. A finite check proves five is optimal for this tape.

The parentheses currently come from **outside** the program. In ordinary lambda calculus the fold produces a specific left-associated application. [The direct fold](567-direct.md) has a 131,081-bit normal form at input four and diverges from six. Reversing the two letters gives the same library in reverse order and forces an infinite weak-head computation from input four. We prove the reversed result below.

## A 79-bit source with no literal S

Use untyped lambda calculus, full normal-order β reduction and no η. Write $C_n=\lambda f x.f^{[n]}x$, $I=\lambda x.x$ and $K=\lambda a b.a$. Here Y denotes the combinator displayed below, unrelated to the fixed point combinator.

~~~text
Y = λa b c.b c (a c)
U = λn.n (λg t x.g (g t Y) (x K)) I n n

0001010101100000000101111001011110110000000010111010011110100110000011000101010
~~~

The two letters $L(x)=Y$ and $R(x)=x\,K$ cost 23 and 11 bits. For each n form the ordered list $x_0,\dots,x_{2^n-1}$ by reading all n-digit binary words, including leading zeroes, starting from $C_n$ and applying L for zero or R for one. The actual program satisfies

$$
U\,C_n =_\beta C_n\,x_0\,x_1\cdots x_{2^n-1}.
$$

Indeed iterating the step d times on I gives an operation on t and x that appends the depth-d descendants of x to t. At depth zero $I\,t\,x=t\,x$ and the step appends the two sublists in order.

Every word containing a zero forgets its initial value. Count how many ones follow the last zero. For zero through four trailing ones the values are

$$
Y,\quad G=Y\,K,\quad I,\quad K,\quad K\,K.
$$

Thereafter K and $K\,K$ alternate. The only other word consists entirely of ones, giving $C_n$ applied to n copies of K. For $n\ge2$ the first two copies give $K^{[n]}K$ and the rest leave $K^{[2]}K$.

In particular, at every depth $n\ge4$ each aligned block of sixteen consecutive leaves has the form

~~~text
Y G Y I Y G Y K Y G Y I Y G Y X
~~~

Here X may vary. Every identity below works for a completely free X, even if it is later replaced by a divergent term.

## Why these two letters?

A first search combined normalized application trees over Y and G, merging duplicates by their β-normal forms. The selector $G\,(Y\,G)$ sends Y to S and G to K. In the actual tape we cannot simply choose the fourth letter after three fixed ones. Instead an ordered search found **the same five consecutive leaves** have two readings.

~~~text
Y (G Y K) Y   = K
Y G Y (K Y)   = S
~~~

The leaves are $x_4,\ldots,x_8$ in the first block. To verify both readings write $S=\lambda f g x.f\,x\,(g\,x)$. The essential facts are

$$
G\,u\,v=u\,v\,(K\,v),\qquad G\,Y=C_2.
$$

For the first identity $Y\,(G\,Y\,K)\,Y\,z=Y\,z\,(K\,(K\,z))$, which on argument t gives z. For the second, $Y\,G\,Y\,(K\,Y)\,z=Y\,(K\,z)\,Y$. Applying that to u and v gives $z\,v\,(u\,v)$ as desired.

**Why five is the minimum on this tape.** Count positions from one. Except for multiples of four, the pattern is Y, G, Y, repeated in each quartet. A multiple of four is I, K, $K\,K$ or $K\,(K\,K)$, where the last possibility occurs at the very end. Every window of at most four leaves therefore occurs in a cyclic repetition of one of these four possible quartets. The checker enumerates their 45 distinct symbolic windows of lengths one through four and normalizes all 122 full parenthesizations. None gives both answers in the same window. No search cutoff is used for this finite exclusion. The quartet description applies for $n\ge2$. At zero and one there are too few leaves to have two readings.

## Making every block programmable

A second substring gives K too. In the following line the brackets merely mark the two substrings.

~~~text
Y G Y I [Y G Y K Y] [G Y I Y G] Y X
~~~

Read the first as $Y\,(G\,Y\,K)\,Y$ and the second as $G\,(Y\,I\,Y)\,G$. For the latter put $W=Y\,I$, so $W\,x\,y=x\,y\,y$. We have

$$
G\,(W\,Y)\,G=Y\,G\,G\,(K\,G)=G\,(K\,G)\,(G\,(K\,G)).
$$

On an additional x this reduces to $G\,(K\,(K\,x))$ and on y to x. Hence the second substring also gives K.

We are left with the eight symbols `Y G Y I K K Y X`. Read them in one of these three ways, and then expand the two K abbreviations in order.

| Result | Reading |
|---|---|
| K | $Y\,(G\,Y\,(I\,K))\,(K\,(Y\,X))$ |
| S | $Y\,G\,Y\,((I\,K)\,(K\,Y)\,X)$ |
| I | $Y\,G\,(Y\,I)\,(K\,K\,(Y\,X))$ |

For K the result on z is $Y\,X\,(K\,(K\,z))$. For S the final operand reduces to $K\,Y$, giving the five-leaf identity above. For I the whole expression becomes $Y\,G\,W\,K=W\,K\,(G\,K)=G\,K=I$.

**Theorem.** Suppose P is a closed lambda term with a prefix SK translation having m leaves. Whenever $2^{n-4}\ge m+1$, an ordered parenthesization of the entire sequence $C_n,x_0,\ldots,x_{2^n-1}$ is β-convertible to P.

Use the first block for I. Read the last m blocks as the m letters of the SK tree and parenthesize them according to the tree. Place every spare block as an identity on the left of the resulting term. Finally apply $C_n$ to the first I and that result. Since $C_n\,I\,p=_\beta p$, the whole tree gives P. The argument works just as well when P has no normal form. It uses no permutation, deletion or duplication of leaves in assembling the application tree.

The [compiler](../synthesis564.py) uses a dynamic program for searching local readings. For each contiguous interval, try every split into two intervals, apply each normalized left result to each normalized right result and retain one witness for each resulting normal form. The discovery search drops expensive reductions. The displayed identities have independent direct checks and proofs. `compile_tree("AASKK", 6)` gives an ordered parse for the identity using all 64 leaves and the initial numeral.

## Why ordinary evaluation can still fail

Reverse the two letters. The source now is

~~~text
V = λn.n (λg t x.g (g t (x K)) Y) I n n

0001010101100000000101111001011110110011000001100000000101110100111101000101010
~~~

**Theorem.** For every $n\ge4$, $V\,C_n$ has no weak head normal form. This threshold is exact. Full normalization at zero, one, two and three gives respectively $I$, $K\,Y$, $K\,Y$ and $\lambda a b.a\,b\,(Y\,b)\,(Y\,b)$ up to β. The checker performs these four finite normalizations directly.

The new list is the old list in reverse order, by bitwise complement. Its first five entries are $K\,(K\,K),Y,G,Y,I$. Applying $C_n$ to the first two gives $K\,K$, since the first operator returns $K\,K$ on any argument. The next three entries leave Y. The following ten entries therefore give the left-associated prefix

~~~text
Y Y G Y K Y G Y I Y G
~~~

Keep every further argument untouched. Put $T=Y\,Y\,Y$ and $P=T\,I$. Repeatedly replace a leading $Y\,a\,b\,c$ by $b\,c\,(a\,c)$ or a leading $K\,a\,b$ by a. Expanding G as $Y\,K$ when needed, the following are checkpoints after 4, 7, 11 and 14 replacements.

~~~text
Y Y (Y Y K) Y G Y I Y G
Y (Y Y) G Y I Y G
T P Y G
Y (P Y) (P (P Y)) G
~~~

Now $P=_\beta\lambda z.z\,z\,z$, because $T\,I=Y\,I\,(Y\,I)=W\,W$. Thus $P\,Y$ reduces to T and $P\,(P\,Y)$ to $T\,T\,T$. The final line becomes

$$
Y\,T\,(T\,T\,T)\,G\ \longrightarrow^*\ (T\,T\,T)\,G\,(T\,G).
$$

**An infinite computation in three copies.** Every application tree made solely of T with at least two head arguments keeps that property. Indeed

$$
T\,a\,b \longrightarrow^* Y\,a\,(Y\,a)\,b
\longrightarrow^* Y\,a\,b\,(a\,b)
\longrightarrow^* b\,(a\,b)\,(a\,(a\,b)).
$$

This is a nonempty sequence of head contractions. The new head b is itself a tree of T, supplied with at least two more trees. No trailing arguments are needed. Hence $T\,T\,T$ diverges at weak head, and so does the displayed reduct. By confluence and head standardization the original expression cannot have had a weak head normal form either.

## Reproduce and interpret

Run `python3 -B synthesis564.py` with Python 3.10 or later. It checks both sources, rediscovers the small readings, tests the supplied templates on a free variable, replays whole ordered parses through depth eight and checks the reversed prefix and divergence identities. The inductions are handwritten.

The [subsequent analysis of U](567-direct.md) settles its full domain. The freedom to supply parentheses carries the program description in the theorem above. A genuine Church-input enumerator would have to recover that information from the numeral. The [direct-push bound](559-budget.md) leaves that route open.
