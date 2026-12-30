# 519. A tower of 28 threes, on exactly one input

Three 38-bit self-applications need a rule for reversing the order of application. The same small multiplication table proves an unexpectedly sharp result for the third. **It normalizes on every input. Its entire numerical domain is the singleton $\{3\}$. The one score is $3\uparrow\uparrow28$.**

Use full normal-order β reduction, no η, and score only literal Church numerals $C_k=\lambda f x.f^{[k]}x$. Supply $M=C_n$ freely. Write $D x=x x$ and $R a b=b a$. Brackets denote repeated unary action. Write $[T]_p=\lambda z.T^{[p]}z$ for a composition power. In particular $C_p T=[T]_p$.

| Rank | BLC | Result after supplying M |
|---:|---|---|
| 24663930 | `00010001101000010101101100000011011010` | $D(\lambda a.a\,M\,R\,a)$ |
| 24668044 | `00010001101001100001011011000000110110` | $D(M\,(\lambda a.a\,M\,R))$ |
| 24668870 | `00010001101001100001011000000110110110` | $D(M\,(\lambda a.a\,R\,M))$ |

[The prover](../maps519.py) establishes a computable bound on the running record for every acceptance. All three of these particular results have direct normalizing descriptions. The exact tower and the complete domain of the last are a hand refinement.

## Reversals cancel in pairs

Let $Y_i=R^{[i]}R$, so $Y_0=R$ and $Y_{i+1}b=b Y_i$. These are single operators. Distinguish $Y_i$ from $[R]_i$. The elementary law $(R a)(R b)=a b$ cancels two reversals. Also $Y_i R=Y_i$ for $i>0$ and $R Y_j=Y_{j+1}$. Hence

$$
 Y_i Y_j=Y_{L_i(j)},\qquad
 L_i(j)=\begin{cases}i-j&i>j,\\ j-i+1&i\le j.\end{cases}
$$

The extra one when the left side runs out matters. Now set $T a=a R M$ and $Q=M T$. For positive n the third answer is

$$
 Q Q=T^{[n-1]}\big((T^{[n]} R)M\big).
$$

Write $W_i=[Y_i]_n$. The first step $T R$ gives $W_0$. For $j>0$, $T Y_j=M Y_{j-1}=W_{j-1}$. For a power, apply the multiplication table n times to R and then supply M. For $n\ge2$ this gives $T W_i=W_{g(i)}$ with

$$
 g(i)=L_i^{[n]}(0)-1=
 \begin{cases}
 n-1&i=0,\\
 0&i>0,\ n\text{ even},\\
 \max(i-2,0)&i>0,\ n\text{ odd}.
 \end{cases}
$$

Indeed $L_0$ increments, while for positive i the orbit starts $0,i,1,\max(1,i-1),1,\ldots$.

### Why large inputs miss

For $n\ge9$ we can read all three phases of the computation.

| Expression | Even n | Odd n |
|---|---|---|
| $T^{[n]}R$ | $W_{n-1}$ | $W_4$ |
| $(T^{[n]}R) M$ | $Y_{n-3}$ | $Y_3$ |
| $Q Q$ | $W_{n-1}$ | $W_8$ |

In the first phase take $n-1$ steps of g from zero. On even inputs g alternates between 0 and $n-1$. On odd inputs the orbit is $0,n-1,n-3,\ldots,2,0$ of period $(n+1)/2$. The step count is two short of twice that period.

For the middle phase, applying $Y_i$ once to M gives $W_{i-1}$ for $i>0$. The next application gives $W_{i-1}Y_{i-1}$. Thus the index after all n applications is

$$
 L_i^{[n-2]}\big(L_{i-1}^{[n]}(i-1)\big).
$$

For even n and $i=n-1$ the inner index is $i-2$, and the outer iteration alternates it with 2. For odd n and $i=4$ the inner index is 1 and the outer iteration alternates it with 3. This proves the second row.

One more T on the bare result gives $W_{n-4}$ or $W_2$. There are $n-2$ steps of g left. In the odd case the first goes to zero and the remaining $n-3$ are four short of twice the period, giving 8. This proves the final row.

Every $W_i$ misses. For $i>0$ its normal form is one lambda whose body is headed by its variable with n copies of $Y_{i-1}$ appended. For $i=0$ the two leading lambdas are followed by the second variable applied to one operand, impossible for any numeral.

### Why three scores

The answers at zero and one are I and $R M$. At inputs $2,4,5,6,7,8$ the answers are $W_i$ with respective indices $1,0,2,5,0,7$, by the same table or direct reduction. All miss.

At three, $T^{[3]}R=W_0$. This is precisely where the middle phase above would need a negative index. Instead put $V=R(R M)$. Then

$$
 W_0 M=R V,\qquad T(R V)=M V,\qquad
 Q Q=T(M V)=(V^{[3]}R)M.
$$

The three calls are $V R=V$, $V V=M M=C_{27}$, and $V C_{27}=C_{27}(R M)$. But $R M$ appends one M. The result is **28 left-associated copies of M**. Since $C_p M=C_{3^p}$, the index starts at 3 and undergoes 27 updates $p\mapsto3^p$. Thus the running maximum is $-1$ before three and $3\uparrow\uparrow28$ forever after. No expansion of this numeral is needed.

## A normalization grammar for the other programs

Use the pure trees H of [511](511-clearing.md), up to β equivalence. A pure tree is a positive numeral, a constant $\lambda a.h$ for pure h, or a frame $\lambda a.a\,h_1\ldots h_s$ with pure children, including the empty frame I. All normalize. In a word of pure trees a frame gives its children to the next entry and a constant returns its payload. A numeral acts by exponentiation on numerals, fixes constants and repeats the child list of a frame. Counts of entries by decreasing tree height decrease lexicographically, so $H H\subseteq H$. Positive composition powers also stay pure.

Define $D_0=H$ and $D_{i+1}$ to contain $D_i$ and effective endomorphisms of $D_i$. By an effective map we mean one with a procedure constructing a result representative from any supplied representative, up to β equivalence. We claim

$$
 H D_i\subseteq D_i,\qquad D_i H\subseteq D_{\max(i-1,0)},\qquad
 [D_i]_p\subseteq D_i\quad(p>0).
$$

Induct on i. An endomorphism applied to H lowers the level by definition. Its powers are endomorphisms by composition. The corresponding facts for inherited members follow at the previous level. In the first product a numeral takes a power, a constant returns H, and a frame gives the other term its children. Each child lowers the level until H is reached. The empty frame forwards the term. We never assume unrestricted $D_i D_i$ closure.

R belongs to $D_1$ because $R h$ is a frame. Keep the more precise class $B=\{R h:h\in H\}$, so $B R\subseteq B$ and $C_p R h\in B$ for every $p>0$. For the first source put $A a=a M R a$, $q=n^n$ and $Z_i=R^{[i]}M$. For positive n,

$$
 A A=(R^{[q]}M)R A= Z_q A=A Z_{q-1}=Z_{q-1}M R Z_{q-1}.
$$

Now $Z_{q-1}M$ is pure, application to R stays in $D_1$, and the last pure argument brings us back to H. This is the proof discovered by the label `map0-0`.

For the two remaining sources, use the class Z consisting of H and **all** $[Y_i]_p$ for $i\ge0$, $p>0$, including the bare operators up to β. This class normalizes, is closed under positive composition powers, and satisfies

$$
 H R\subseteq Z,\qquad Z R\subseteq Z,\qquad Z C_v\subseteq Z\quad(v>0).
$$

For $H R$ a numeral constructs a power of R, a constant returns H, and a nonempty frame supplies a pure first argument to R, then continues in H. An empty frame gives R. For a power acting on R use the multiplication table. For a power acting on $C_v$, the case $i=0$ builds pure frames around the numeral. For $i>0$ one step gives $[Y_{i-1}]_v$, the second gives $[Y_{i-1}]_v Y_{i-1}$, and all later steps stay bare by the table. These proofs need no general $Z Z$ rule.

Thus both $F a=a M R$ and $T a=a R M$ preserve Z. Put $V=M F$. Then $F V=(V M) R$ is in Z since $V M$ iterates F on M. The other $n-1$ steps give $V V\in Z$. The analogous first T step starts with $Q R$ instead. This proves both positive tails, without knowing any wheel indices. At zero the two self-applications give I. The first source at zero gives $R M$, since $A M=R M$ and $(R M)R A=A M$.

## Automatic search and limits

[The implementation](../maps519.py) uses a numerical marker N for indices at least four, levels through two, exact closure application, and symbolic powers. To show that a closure acts on a level it tests it on the **whole** preceding level. Reversal of a pure term has the special B tag. A stack of reversals around R gives a bare $Y_i$. A numerical application to a pending power multiplies its count. For an unsolved iteration try zero to four steps and check that some class contains the seed at that point and is preserved by the operator on an arbitrary member. The lower bound four makes every such prefix available. The `first-` variant prefers Z before higher levels. Budgets restrict the search and exhaustion gives no evidence.

The search can probe the result with up to three copies of M. If it finds $D_i$, supply i more to get H. Z already normalizes. A hypothetical positive score k would become $n^k\ge k$ after each probe. The probed normal form therefore gives a computable upper bound, using zero if it is nonnumerical. Absorb the finite prefix in a constant. The proof for a higher level alone need not settle normalization of the original term.

The method accepts **8, 28, 75 and 67** rows at sizes 38–41, including **54** rows missed by all four other methods in [514](514-operators.md). Run `python3 -B round514.py -j 5` and `python3 -B -m unittest test_maps519`. [The tests](../test_maps519.py) check finite β identities up to the 27-argument appender, directly normalize the other small inputs, and independently iterate the bare multiplication law through input 200. The all-input calculation is mathematical, separate from these finite checks.
