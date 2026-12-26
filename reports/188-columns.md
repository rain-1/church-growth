# Two descending stacks and two Boolean squares

Take $M=C_n=\lambda f x.f^n x$, starting at zero. Require a full β-normal form literally equal to a Church numeral, without η. Write $I x=x$, $Z=C_0$, $K x y=x$, $R x y=y x$ and $D x=x x$. The case numbers below are 39-bit entries of [the original overlay](../results/ordinal40.csv). The [checker](../strict39.py) checks zero and one independently for the positive results of this note. Unless otherwise specified take $n\ge2$.

## Count the arguments remaining

Cases 276 and 295 return literal Church numerals for every input. Both start with $X_0=K M$ and return $X_n M$. Their respective updates are

$$
X_{i+1}b=b(X_i(R b)),\qquad X_{i+1}b=X_i(R b)b.
$$

More generally take any positive iteration count t and start at $K P$ with P numerical. Supply a final numeral Y, with P and Y both of index at least two. Set $B_j=R^{[j]}Y$ in composition notation. For 295 unroll directly to get

$$X_t Y=P\,B_{t-1}\,B_{t-2}\cdots B_0.$$

For 276, supplying $B_j$ with $j>0$ turns the update into $X_i(B_{j+1}) B_{j-1}$. The first step therefore gives

$$X_t Y=Y(P\,B_{t-2}\cdots B_0)$$

with the list empty at $t=1$.

Use [the reversal depth theorem](51-depth.md), whose proof allows arbitrary numerical blocks at depth zero. Assign every positive power of $B_j$ depth j. A numeral on the left preserves the depth on the right. A positive-depth operator strictly lowers the maximum of the two depths. Thus if the current depth is at most h and the next argument has depth at most $h-1$, the new depth is at most $h-1$. There are exactly enough arguments to finish at zero. This also explains why the upper Y in the second formula is safe. The recognizer allows products of input application trees for the clock and separate trees for P and Y.

## Two Boolean squares

Both 360 and 371 are $D F$ with the respective bodies

$$
F a b=a(a(b a)Z),\qquad F a b=a(a b a)Z.
$$

**Both are identically zero.** The intermediate Boolean set $\mathcal B=\{I,Z\}$ is closed under application. The two forms use different seeds. In each proof simultaneously fill the single-argument observations at height h, then fill $X_i X_j$ for $i,j\ge1$ with maximum h in order of increasing sum. This allows a swapped pair when one index has dropped.

For **360** put $X_0=I,\ X_{i+1}=F X_i$. All $X_i$ at positive height send both Booleans to Z, and each $X_i X_j$ is Boolean.

* At one $X_1 b=b I Z$, verifying both Boolean columns and reducing $X_1 X_j$ to the I column at j followed by Z.
* For $i>1$ the action is $X_{i-1}(X_{i-1}(b X_{i-1})Z)$. When $b=I$, the inner $X_{i-1} X_{i-1}$ is Boolean by smaller maximum. When $b=Z$, use $Z X_{i-1}=I$. Thus $X_{i-1}(b X_{i-1})Z$ is Boolean and the last call returns Z.
* For $b=X_j$ use the earlier pair $X_j X_{i-1}$, so the two Boolean columns finish the expression.

Now $F F M=F(F(M F) Z)$. The inner value is $(M F)((M F)I Z)=(M F)Z$ since $X_n Z=Z$. But $F Z=Z$, giving the result.

For **371** instead put $X_0=M,\ X_{i+1}=F X_i$. Each positive row maps $I,Z,M$ to Booleans and all $X_i X_j$ with positive i,j are Boolean.

* Here $X_1 b=M(M b M)Z$ gives Z in the three fixed columns. For $b=X_j$, the expression $M X_j M$ performs n iterations of $X_j$ on M. The three columns at j keep the result Boolean and hence $M(M X_j M)Z$ is Boolean.
* At $i>1$ evaluate $X_i b=X_{i-1}(X_{i-1} b X_{i-1})Z$. The earlier entry $X_{i-1} b$ is Boolean. If Z it leaves I on the next operand. If I it leaves $X_{i-1}$ itself. The I column or the smaller self-pair gives a Boolean before the last Z.

Finally $F F M=F(F M F) Z$ where $F M F=M(M F M)Z=X_n^{[n]}Z$ is Boolean. Both $F I Z$ and $F Z Z$ are Z, as required.

## Why case 281 fails at three

Now $X_0=K M,\ X_{i+1}b=b X_i(R b)$ with answer $X_n M$. We give a nonnumerical normal form argument at $n=3$. Use N for any odd numeral of index at least three. Build a class of objects T starting with all N and adjoining every odd positive power of $R T$. For every object Y,

$$Y Y,\qquad Y^{[2]}N,\qquad N Y Y$$

are all odd numerals of index at least three. At a numeral this is arithmetic. For $A=R T$, the two basic identities are $A A=T T$ and $A^{[2]}N=N T T$. By induction both are numerical. For an odd power $Y=A^{[k]}$, first $A Y=Y T=A^{[k]}T$ is numerical since $A T=T T$ and an even number of copies remain. A further even number gives $Y Y$. The second assertion follows by pairing copies. For the third, $N Y Y$ starts with $Y Y$ and again an even number remains.

For $Y=(R T)^{[k]}$ with odd k, $Y(K M)$ yields M followed by an even number of copies of T as arguments. The third identity therefore makes it an odd numeral. Hence $X_1 Y=Y(K M)(R Y)$ is another odd power of a reversal, with **one extra level**. This applies arbitrarily often.

To locate the orbit put $B_j=R^{[j]}M$. Then $X_3 M=X_2^{[3]} B_1$.

1. $X_2 B_1=X_1 M B_2=M B_2=B_2^{[3]}$. Also $X_1 B_1=M B_2$.
2. Write $Y=B_2^{[3]}$. Then $X_2 Y=Y X_1(R Y)$. The first of the three $B_2$ calls on $X_1$ gives $X_1 B_1=Y$, the second gives the numerical $B_2 Y$ by the preceding proof for $A Y$, and the third gives an odd power of $B_1$ of exponent at least three. On $R Y$ this power gives first $M Y=B_2^{[9]}$, then an odd power of $B_1$ by pairing the first eight $B_2$ calls on M, then a numeral. Every further $B_1$ preserves numerals.
3. For this numerical value $N=C_p$ the final result is $X_2 N=X_1^{[p]}(R N)$. Every step adds a reversal level as just shown.

Every positive power of a reversal normalizes to one lambda with the bound variable at the head and a nonempty argument list. All payloads normalize by construction. Thus the result is a full normal form of the wrong shape, regardless of the enormous number of levels. This sharpens the [earlier size bound](169-words.md).

## Replay and earlier proofs

The checker also invokes the right-duplicate and commuting calculations of [note 170](170-blocks.md) on 258 and 347, and the zero-orbit, six-column and triple calculations of [note 171](171-races.md) on 361, 372 and 380. Each proves numericality on the tail, and the direct prefix checks finish these five decisions. Together with [the two-clock theorem](190-clocks.md), this gives ten positive 39-bit results. The equations above are mathematical proofs. The finite tests verify the rank-to-source dispatch, prefix checks, sample columns and controls. A refusal by the recognizer has no semantic force.

```sh
python3 -m unittest test_strict39
```
