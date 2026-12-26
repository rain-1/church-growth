# How two swapped calls buy an entire hierarchy level

[Rank 157839678](../results/strict41-finish.csv) was the last 41-bit program to acquire a proof of strict numericality without already having a growth bound. Its behavior depends dramatically on parity. This note treats even inputs. See [the odd calculation](215-odd.md) and [the race with both champions](216-race.md).

```text
00010001101000010110110000101110100110110
S = λm.(λx.x x) (λa.a m (λb.a b (b a)))
```

Write $C_j=\lambda f x.f^{[j]}x$, with brackets denoting composition powers. Normalize $S C_m$ fully by β without η. Its normal form is $C_{s(m)}$ by [note 209](209-swapped.md). Here is a bound within **one input** on every positive even m.

$$
\boxed{F_{\omega+1}(m+1)<s(m)<F_{\omega+1}(m+2)}
$$

Use [the project's hierarchy](167-landmarks.md), with $F_0(x)=x+1$ and $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$. Write $A(x)=F_\omega(x)=F_x(x)$ and $K(x)=F_{\omega+1}(x)=A^{[x]}(x)$. Finite rows are strictly increasing in both arguments on $x\ge2$ by induction.

## Extract the two loops

Fix $M=C_m$. Rename the local function G to avoid confusion with the hierarchy.

$$
T a b=a b(b a),\qquad G b=b M(T b),\qquad Y=T G.
$$

For a numeral $N=C_u$, write $Y N=C_{y_m(u)}$ when u has the input parity and $u\ge m\ge2$. The numerical action of $T C_z$ is

$$
(T C_z)b=b^{[z+1]}C_z,\qquad
g_z(v)=z^{\,v^{z+1}}.
$$

Indeed $C_z b$ iterates b and the next argument is $b C_z$. The two expansions that matter are

$$
G G=(T M)^{[m^m]}Y,\qquad
Y N=(T N)^{[m^u]}(G^{[u]}).
$$

The first follows from $G M=M M(T M)$, the second from $G N=N M(T N)$. Peel the first copy in the first expansion. This gives an exact recurrence, also valid on odd inputs from three.

$$
s(m)=D_m\big(y_m^{[m+1]}(m)\big),\qquad
D_m(v)=g_m^{[m^m-1]}(v).
$$

Peel the first two copies in the second expansion. The first builds $B_H=G^{[H]}N$ at height $H=u(u+1)$. The second computes $B_H^{[u+1]}N$. On even inputs this gives a numeral. The remaining $m^u-2$ copies use $g_u$.

**Local bound.** For even $u\ge m\ge2$, put $x=\max(6,u)$ and $P(v)=v^3$. We will show

$$
F_{H+1}(u)< y_m(u)\le D_m(y_m(u))< P(D_m(y_m(u)))<F_{H+5}(x).
$$

Even the optional final readout and a cube fit in the stated gap. Thus the relevant finite hierarchy index within a single Y call is $u^2+u$ up to a bounded additive error.

## What survives every application?

Use the even blocks of [note 209](209-swapped.md). Height zero consists of even numerals of index at least two. At positive height i the block is $(T a)^{[p]}$, where a has height $i-1$, with $a=N$ at height one. The count p is positive even and at least H from height two on. All heights here are at most H. The table in that note shows closure and gives the heights $E(i,j)$ for an application and $W_i(j)$ for only one copy of the operator. In particular every positive-height block maps numerals to numerals. In the actual construction $B_1=(T N)^{[m^u]}$ and $B_{i+1}=(T B_i)^{[v]}$ where $B_i M=C_v$ and $v\ge H$.

Give a block weight equal to its **outer** count p, or the numeral index at height zero. No sum of hidden parameters is needed. The key inequality is

$$ |b\,c|\ \ge\ |b|+|c|. $$

At height zero on the left this follows from exponentiation or multiplication, with both numbers at least two. For a single copy at height one, $c^{[u+1]}N$ uses the smaller pair of heights $(j,0)$ when c has positive height j. The result is a numeral and the first call already pays for $|c|+1$. For a single copy at higher height, $(a c)(c a)$ uses two smaller sorted pairs followed by a product below the original maximum, as in note 209. Thus one copy adds at least one to the operand weight. Repeating p times gives the inequality. Formally, at maximum height h first establish the single-copy and powered claims for a top operator on lower inputs, then for a top input in increasing operator height. This is the same induction that justified the table. Weight refers to the displayed representation chosen by the calculation.

## A short entrance to the numeric orbit

Two small facts about W unlock the lower bound.

1. $W_i^{[2]}(0)=0$ for every $i>0$.
2. Starting at i, one or two steps of $W_i$ reach zero.

The first follows from the application table, including the special countdown at two. For the second, even i have $W_i^{[2]}(i)=0$. At $i=1,3$ the first step suffices, and at five the path is $5,2,0$. For odd $i\ge7$ we get $W_i(i)=E(i-2,i-1)=0$. The checker also tests both paths directly.

**Claim.** Two copies of a height-i operator on any even index $v\ge2$ give a numeral of index strictly above $F_{i+1}(v)$.

At height one, even one copy gives $u^{v^{u+1}}>v2^v=F_2(v)$. For the step, take a height-i block $a=(T d)^{[p]}$, and write $a C_v=C_w$. The first copy of the next operator gives

$$
b=(T a) C_v=a^{[v w]},\qquad w\ge v+p.
$$

The second gives $(a b)(b a)$, a numeral by the first path above. Its weight is at least that of $b a$. Now

$$
b a=(T d)^{[p v w]} a.
$$

This is where swapping the arguments matters. The large power comes back as the **operator**. Within two single copies we are on a numeral by the second path. We have at least $2v(v+2)$ copies in total. Spend v pairs to reach index at least v by the weight inequality. Spend another v pairs using the inductive claim, each pair beating $F_{i+1}$ on its current index. This beats $F_{i+2}(v)$. Any remaining single copies preserve the weight lower bound, even if the last state in this subcalculation has positive height. There are enough copies because $2v(v+2)\ge 2+4v$.

Apply the claim at height H. The actual block has at least two copies, all further pairs on numerals increase the index, and so do the remaining numerical updates. This proves the lower half of the local bound.

## Paying once per height

The upper bound must account for the large intermediate numbers themselves. Keep **all** stored indices and exponents, including the inner ones, below a running bound z initially at least x. We bound values, without charging for the time to print them.

Here is a useful accounting fact. If $p=F_r$ with $r\ge3$, two calls of $F_{r+1}$ from z buy $z+F_{r+1}(z)$ calls of p. This exceeds $(z+1)^6$ for $z\ge6$. Indeed $F_3(z)\ge F_2^{[2]}(z)> (z+1)^6$ using $F_2(z)=z2^z$. Also one $F_3$ step covers a product, a power, a cube, or $g_a(b)$ for parameters at most z. Two $F_2$ steps cover one power, so five cover an increment and two powers.

**Height budget.** An application with maximum height h fits below $F_{h+3}^{[2]}(z)$. At zero use the power bound. Assume the assertion below h, so each lower application costs at most two calls of $F_{h+2}$. The following counts are in units of lower applications, with one elementary arithmetic update allowed for the same price. Put $c=z(z+1)$.

* One copy on lower inputs costs at most $z+1$ lower calls. At height one it iterates the operand on N, and above one it needs two cross applications and their product. A whole height-h block acting on lower inputs therefore costs at most c.
* For **a right operand of height h**, follow only the first single copy. In $(a b)(b a)$ the call $b a$ is a top operator acting on lower data. The product is lower too. Only $a b$ can continue in the same column, and it decreases the left height by one. The remaining single copies in this row have lower inputs and cost at most c more. So each move down the column costs at most $2c+1$ besides the one continuing call.
* At left height one the first copy uses at most $z+1$ top-on-lower calls, followed by at most c lower operations for the remaining copies. A numerical left operand only needs one arithmetic update.

Every count determining the length of these same-height loops belongs to an original block, its original parameters or the fixed u. In particular the right operand stays unchanged along the continuing column. Intermediate counts can be much larger, but their use inside lower calls has already been paid for by induction.

The total is at most $1+(z+1)c+c+c(2c+1)$ lower units since $h\le H\le c$. Twice this expression is below $(z+1)^6$ for $z\ge6$. Thus two calls of $F_{h+3}$ suffice. This avoids charging an entire hierarchy level at every cell of a square of heights.

For the local bound, construct the H blocks in order. Each new exponent uses one application or one power. Then make the $u+1$ applications at height H, the remaining $g_u$ calls, the optional $D_m$ and the cube. Using $F_{H+3}$ as a common budget costs at most $2H+2(u+1)+2x^x+5$ calls from x. This is less than $F_3(x)$ already by the formula for $F_2^{[2]}(x)$. Two calls of $F_{H+4}$ cover it and are strictly below $F_{H+5}(x)$.

## Fitting between adjacent inputs

The local lower bound beats $A(u+1)$ since $H+1\ge u+2$ and $F_{u+2}(u)$ applies $F_{u+1}$ at least twice. For $u\ge6$ the upper bound gives

$$P(D_m(y_m(u)))<A(P(u))$$

because $H+5<u^3$. This pays for padding the argument of the **next** comparison. It also bounds $P(y_m(u))$ since $D_m$ increases its input.

There are exactly $m+1$ Y calls. For the lower bound compare with $m+1$ A calls starting at $m+1$. Each strict integer inequality leaves the unit of headroom needed at the next call. For the upper bound even at $m=2,4$, $A(m+2)$ exceeds both $m(m+1)+5$ and $\max(6,m)$. Hence the first padded Y result is below $A^{[2]}(m+2)$. It already exceeds six. The next m calls use the padded inequality, including $D_m$ at the last one. This proves the displayed theorem for all even $m\ge2$.

## Checks and limitations

```sh
python3 -m unittest test_swapped_growth
python3 swapped_growth.py
```

[The code](../swapped_growth.py) checks the source, the earlier finite table, the two diagonal paths and polynomial margins. The tests also reduce the clock equations with the expensive operator held rigid. The ranking and inequalities are mathematical proofs. This argument estimates the numeral index and hence unshared normal-form size $5s(m)+6$. It gives no β-step count.
