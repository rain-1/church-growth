# 664. A 30-bit program that changes its base on even inputs

**Update.** [The comparison with Tromp’s Ackerlike](671-tromp.md) sharpens the odd-input bound to row n/2 up to an additive constant.

[Transition checker](../knots664.py) · [Tests](../test_knots664.py) · [Whole census](666-champions.md) · [Word cost lemma](665-words.md)

The last three entries in [the 30-bit queue](../results/size652/race32.csv) are applications, with no initial lambda. Two loop at the head. The third is the first source to disrupt the sequence of **unique** pointwise champions from [660](660-champions.md).

~~~text
60   010001101000000101100111010110    (λx.x x)     (λt a.a (t a) t)
61   010001101000000101110011010110    (λx.x x)     (λt a.t (a a) t)
62   010001100110100000010111010110    (λx.x (x x)) (λt a.t a t)
~~~

Write P for 62. Give each program $C_n=\lambda f z.f^{[n]}z$ for free. Count all unshared BLC bits in the full normal-order β-normal form, without η. Write $A(x)=F_x(x)$, $F_0(x)=x+1$, $F_{r+1}(x)=F_r^{[x]}(x)$. For a fixed c and sufficiently large n,

| n | Shape of P's answer | Size |
|---|---|---|
| odd | Church numeral | $s_P(n)<A(n+c)$ |
| even, $h=n/2$ | one binder | $A^{[h-1]}(n)<s_P(n)<A^{[h+2]}(n)$ |

Thus P loses on odd inputs to the [29-bit I](653-exchange.md) and wins on even inputs even against [32-bit J](655-witnesses.md). Its largest outputs are precisely the ones a numeral-only study would discard. Both tails are below $F_{\omega+1}(n)=A^{[n]}(n)$.

## The two failures

These sharpen the interpretation of [284, cases 18–20](284-small.md). Here a demand means an unavoidable head evaluation, even with arbitrary trailing arguments. Work at $n\ge2$ and set $M=C_n$.

For 60 write $T t a=a(t a)t$, $X_i=T^{[i]} M$, $L_r=\lambda b.T^{[r]} b$. Each positive $X_i$ demands its input. The answer $T T M=X_1^{[n]} T$ demands $X_1 T=T L_n M=X_n^{[n]}L_n$, hence $X_n L_n$. For $i>1$,
$$X_i L_r=(T^{[r]}(X_{i-1} L_r))X_{i-1}.$$
Each layer $T Z X_{i-1}=X_{i-1}(Z X_{i-1}) Z$ demands $Z X_{i-1}$, so descend to $X_1 L_r=(T^{[r]} L_{nr}) M$. Now $T Z M=(Z M)^{[n]}Z$ demands $Z M$. At the last layer $T L_{nr} M=X_{nr}^{[n]}L_{nr}$ demands $X_{nr}L_{nr}$. The descent restarts infinitely often.

For 61 put $V t a=t(a a)t$, $B=V V$. Then $B x=x x B(x x)$ demands x. On $C_z$ we get $B^{[z^z]}C_{z^z}$, forcing the same call with the larger index. These are failures even of weak-head normalization.

## A machine hidden in 62

Now put $T t a=t a t$, $F=T T$, so $F y=y T y$. Freeze a base $u\ge9$ and write $X_0=C_u$, $X_{i+1}=T X_i$. Directly,

$$
X_i b=C_u b\,X_0\cdots X_{i-1},\qquad
F C_u=X_u,\qquad
X_u T=X_u X_1\cdots X_{u-1}.
$$

With base n the actual answer is
$$
P C_n=T F C_n=X_n F=(F^{[n]}C_n)\,X_1\cdots X_{n-1}.
$$

The final operands **always use the original base n**. In the middle, each return to a numeral permits changing the base.

### A closed grammar

A state $(i,a)$ denotes the a-fold unary composition of $X_i$, with $a=u^r$ for some $r\ge0$. At one copy the abstraction is β-equivalent to $X_i$. At tag zero this is $C_{u^a}$. At a positive tag, applying once to a fresh z gives a neutral with u copies of z in the iterated head and an argument $X_0$ already supplied. Each subsequent copy repeats a neutral command u times, so the readout has one binder and at least $u^a$ variable occurrences. It normalizes because each stored argument is at a lower level. In particular it retains at least a bits.

Application is determined by one-copy actions and iteration. One $X_0$ multiplies the right count by u. One $X_i$ for $i>0$ on $(j,b)$ runs

$$
X_j^{[bu]} X_0\quad\text{then supplies}\quad X_1,\ldots,X_{i-1}.
\tag{1}
$$

Every count produced is again a power of u. Here is a well-founded justification which also proves the output tag is at most the maximum input tag, strictly below it for a positive operator at that maximum. Induct on the maximum m. First compute one $X_m$ on a lower argument using only lower operations in (1). Its repetitions on lower arguments are now available. Hence in (1) with $j=m$ the first loop on $X_0$ also stays lower, and all later operands are lower. Tag zero is immediate. This gives every one-copy action and therefore every power. The construction also preserves a literal list representation of the power by concatenation and application of [words](665-words.md).

### Why parity controls the machine

Write $d_i(j)$ for the tag after **one** $X_i$ on $(j,b)$ and $D_i(j)$ for the tag after **any large power** $u^r$ copies, $r\ge1$. Neither depends on b. The recurrence to verify is

$$
d_0(j)=j,\qquad d_1(j)=D_j(0),\qquad
d_{i+1}(j)=D_{d_i(j)}(i)\quad(i\ge1).
\tag{2}
$$

Indeed (1) starts with a large power. Each one-copy action on count b gives count at least ub. For the zero operator this is equality. For positive i the first loop makes at least ub steps each multiplying by at least u, by the same well-founded induction. Supplying the next operand uses a power whose count a is already large and produces at least $u^a$, preserving the bound. So the continuation always uses D.

Let E mean **positive even** j and O mean zero or odd. For $d_1(j)$ use

* on O, zero except for $j=5$ at odd u, when it is 2,
* on E, $j-1$ if $4\mid j$ or if u is odd and $j\ge8$, otherwise 1.

The rest of the table is small.

| i | O | E |
|---|---:|---:|
| 2 | 1 | 0 |
| 3 | 0 | 2 |
| 4 | 3 | 1 |
| 5 | 2 | 0 |
| 6 | 1 | 5 |
| odd u, $i\ge7$ | 0 for odd i, $i-1$ for even i | same |
| even u, $i\ge7$, $i\bmod4=3$ | 0 | 2 |
| even u, $i\ge7$, $i\bmod4=0$ | $i-1$ | 1 |
| even u, $i\ge7$, $i\bmod4=1$ | 2 | 0 |
| even u, $i\ge7$, $i\bmod4=2$ | 1 | $i-1$ |

**Verification.** Iterate each displayed row as a function of its column argument. Row 1 reaches zero within three calls, including $5\to2\to1\to0$ when u is odd. Rows 2, 4 and 6 settle to 1, 3 and 1 respectively. Row 3 preserves the column. Row 5 interchanges columns, sending O to 2 and E to 0. Higher rows are constants at odd u. At even u the last four rows behave under repetition exactly like 3, 4, 5 and 6 with the stable tag of row $4k$ now $4k-1$. Thus large powers are independent of their exponent except for the parity of u. Reading each repeated row on zero gives precisely the formula for $d_1$.

For the other equation in (2), after $d_1$ the O case has 0 or the exceptional 2, both sending 1 to 1 under repetition. The E case has an odd tag other than 5 sending 1 to 0. Then the pairs $(1,0),(0,2),(3,1),(2,0),(1,5)$ follow successively by (2). The next pair is $(0,2)$ at even u and $(0,0)$ at odd u because row 5 flips columns. For even u the four pairs repeat with each new $4k-1$ in the second row of the cycle and $4k+1$ in the fourth. For odd u the equal columns alternate between 0 and the previous odd index. These substitutions verify (2) everywhere. The well-founded order for (1) proves uniqueness, so this finite table really computes the tags.

### When the base changes

Compute $F^2 C_u=X_u X_1\cdots X_u$ where $F^2$ means two successive calls. The first operand uses $d_u(1)$ and the rest use $D_t(i)$ at the current tag t.

* For $4\mid u$ the tags through the first four operands are $u-1,2,1,0$. After that each block starting at $i=4k+1$ gives $i,2,1,0$.
* For $u\equiv2\bmod4$ the start is $1,0,3,2,1,0$, then blocks starting at $i=4k+3\ge7$ give $i,2,1,0$.

Thus **two calls on an even numeral return an even numeral** $C_{g(u)}$, with $g(u)=u^a$ for the final count a. They can start over at base $g(u)$.

For odd u the tags start $0,2,1,0,5,0$ and continue $7,0,9,0,\ldots$. In particular $X_u T$ has tag zero. Now let Y be any count b of $X_u$. Then $Y T$ acts on this tag-zero result by $b-1$ further copies of $X_u$, which keep it zero. Thus $F Y=(Y T)Y$ has tag u again. **Every positive number of calls on an odd base stays at that base.**

Finally process the original $n-1$ operands. At odd n start from a large power of $X_n$ and obtain the same odd-base trace up to the penultimate tag zero. At even n start from a numeral $C_z$, possibly from a much higher base. The first operand gives z copies of the original $X_1$. Here z is even but need not be a power of n. Row 1 settles to zero on $X_2$ irrespective of this exponent, and the resulting count is again a power of n. The trace is $1,0,3,2,1,0,7,2,1,0,\ldots$, ending at $n-1$ for $4\mid n$ and 1 otherwise. The count never drops below z. This proves the claimed shapes.

## Growth survives the return

**Lower bound for even u.** Every single $X_i$ with $i\ge 5r+1$ sends any count b to at least $F_r(b)$. At $r=0$ use the factor u. For the step, $i\ge 5r+6$. In the four positions
$$i-5\le k\le i-2$$
there is always a k with $d_k(j)=0$, by the even table including the first six rows. In (1), just before supplying $X_k$ the current state is therefore numerical with count $a\ge ub$. Supplying $X_k$ gives $u^a$ copies of $X_k$. The next operand $X_{k+1}$ now runs **that many calls at level $k\ge5r+1$**. Spend b calls getting from count one to at least b, then b more simulating $F_r^{[b]}(b)$. No later operand decreases the count. This proves the induction. In fact the same argument gives at least $F_{r+1}(u)$ even from b equal to one, since $u^a\ge2u$.

Apply this to the first $X_u X_1$ in the two-call return. Consequently $g(u)\ge A(\lfloor u/6\rfloor)$ on a tail. This weak-looking coefficient costs only **one iteration**. For large n, $g(n)>6(n+1)$, and $g(u)>6(A(v)+1)$ once $u\ge6(v+1)$ and v is large, since $A(v+1)>6(A(v)+1)$. Induction gives $g^{[h]}(n)>A^{[h-1]}(n)$. The final operands retain this much size.

**Upper bounds.** The word for $X_i$ consists of $C_u$ and appends of $X_0,\ldots,X_{i-1}$. Its height is i and constructing these words through u takes only primitive recursive initial space. The two-call return consists of u word applications at height at most u. Thus $g(u)<A(u+c)$ by [665](665-words.md), including numeral readout. For odd u, compute $X_u T$ once. Each further F on b copies of $X_u$ applies the remaining $b-1$ copies as **one word** to that saved value and then applies the result to the original power. Deleting the first copy from the list is elementary. All heights stay at most u, so n calls at base n plus the final arguments give $s_P(n)<A(n+c)$.

For even n the final tail on $C_z$ with $z=g^{[h]}(n)$ costs less than $A(z+c)$ by the same lemma, using $n\le z$. Enlarge c to cover both estimates. Since $A(x+c)+c<A(x+c+1)$ on a tail, one initial call of A on n gives enough slack to maintain a margin of $c+1$ at every subsequent call. This gives the stated $A^{[h+2]}(n)$ upper bound. In particular even the larger tail is well below $F_{\omega^2}(n)$.

## Checks and scope

Run `python3 -B knots664.py` and `python3 -B -m unittest test_knots664`. The checker exercises (2), the reset windows, both return laws and final tags up to 96. This is a finite falsification test. The uniform proof is the induction above. The bounds locate the number of Ackermann iterations to within an additive constant on even inputs. They do not determine exact sizes or a sharp odd-input lower bound. No numerical evaluation of a huge diagonal or formal proof assistant is required.
