# 289. Three diagonals hiding inside a self-application

The 33-bit source is

```text
010001101000000101011011000110110
P = (λm.m m) T
T = λt a.a t (λx.a) t
```

Write $M=C_n=\lambda f x.f^{[n]}x$, $K=\lambda a b.a$, $Z=K M$,
$Y_0=Z$ and $Y_{i+1}=T Y_i$. Exponents in square brackets denote iteration.
We use full β-normalization without η and score only literal Church numerals.

**Theorem.** Every input normalizes, but the only numerical answers are 0 and 1, each on its own input. More precisely

$$
P M =_\beta
\begin{cases}
M & n=0,1,\\
K T & n=2 \text{ or } (n\ge4 \text{ and } n\equiv1\bmod3),\\
M Y_{n-1} & \text{otherwise}.
\end{cases}
$$

The last branch looks like a Church numeral applied to a very large argument. It yields an abstraction with only **one** leading binder. At input 5 this branch gives 23,272 normal-form bits, followed two inputs later by another 25-bit answer. The program's running maximum of numerical answers stays at 1 for every positive input.

## The local algebra

First $P M=T T M=M T Z T=Y_n T$. At zero this is $Z T=M$. At one it is
$T Z(K T)Z=T(K^2 T) Z Z=Z(K^2 T)(K Z)(K^2 T) Z=M$, where $K^2 b=K(K b)$.

Fix $n\ge2$ for the rest of the proof. A useful feature of the constant-function constructor is that applying it twice cancels an entire level of the tower. For $r\ge1$,

$$
Y_r a = a\,Y_{r-1}\,(K a)\,Y_{r-1},\quad
Y_r(K b)=b(K^2 b)Y_{r-1},\quad
Y_r(K^2 b)=b\,Y_{r-1}.
$$

In particular $Y_r Z=M(K Z)Y_{r-1}=Z$ and $Y_r M=M$ for $r\ge2$.
The latter follows by writing $Y_r M=Y_{r-1}^{[n]}Z\,Y_{r-1}$.
Also $Y_0 M=M$. We will never need $Y_1 M=M$, which would be false.

For $i\ge1$ define the three diagonals

$$
D_i=Y_i Y_{i-1},\qquad B_i=Y_i Y_i,\qquad C_i=Y_i Y_{i+1}.
$$

Here $C_i$ in the proof table refers to the upper diagonal, not a Church input. Extend $B_0=C_0=M$. Two rules do most of the work,

$$
Y_r(K Y_j)=D_j Y_{r-1}\quad(r,j\ge1),
\qquad
D_i=B_{i-1}(K Y_{i-1})Y_{i-1}\quad(i\ge1).
$$

The first follows by cancellation of $K^2$ inside $Y_j$. For the second, expand the leftmost $Y_i$ once. Thus a diagonal entry $B_{i-1}=M$ makes $D_i=Y_{i-1}$, whereas $B_{i-1}=Z$ makes $D_i=M Y_{i-1}$. These two possibilities differ only in the number of copies of $Y_{i-1}$ to apply.

## The fixed point that makes the table finite

We claim the following table for **every** $i\ge1$, together with the auxiliary identity $Y_i D_i=D_i$.

| $i\bmod 3$ | $D_i$ | $B_i$ | $C_i$ |
|---|---|---|---|
| 1 | $M Y_{i-1}$ | $Z$ | $Z$ |
| 2 | $M Y_{i-1}$ | $M$ | $Z$ |
| 0 | $Y_{i-1}$ | $Z$ | $M$ |

At $i=1$ the two possibilities for $D_i$ coincide since $M Z=Z$.
Indeed $D_1=Z$, $Y_1 Z=Z$, and both $Y_1 Y_1$ and $Y_1 Y_2$ reduce to $Z(K a)Z=M Z=Z$ with $a$ the respective second argument.

Now let $i\ge2$ and assume the table and fixed-point identity through $i-1$.
The second rule above gives the $D_i$ column. Put $H_i=D_i Y_{i-1}$. If $3\mid i$ then $H_i=B_{i-1}=M$. Otherwise
$H_i=Y_{i-1}^{[n-1]}B_{i-1}=Z$ because $B_{i-1}=Z$ and $Y_{i-1}$ fixes $Z$. In this latter case

$$Y_i D_i=H_i(K D_i)Y_{i-1}=M Y_{i-1}=D_i.$$

When $3\mid i$ the same fixed-point identity follows directly from $D_i=Y_{i-1}$. This establishes the auxiliary identity at level $i$.

For the middle column,

$$
B_i=D_i(K Y_i)Y_{i-1}
    =D_{i-1}Y_{i-1}.
$$

To see the last equality, the first $Y_{i-1}$ acting on $K Y_i$ produces
$D_i Y_{i-2}=D_{i-1}$. Indeed $D_i$ applies either one or $n$ copies of $Y_{i-1}$ and $D_{i-1}$ is fixed after the first copy. Any remaining copies in $D_i(K Y_i)$ also fix this value. Consequently $B_i$ is $C_{i-2}$ with either zero or $n-1$ further applications of $Y_{i-2}$, according to the entry for $D_{i-1}$. The value $C_{i-2}$ is $M$ if $i\equiv2\bmod3$ and $Z$ otherwise. In the $M$ case $i-2$ is zero or at least three, so $Y_{i-2} M=M$. In the $Z$ case $i-2\ge1$ and $Y_{i-2} Z=Z$. This proves the middle column.

For the upper column we need only one extra offset

$$
E_s=Y_{s+2}Y_s=C_s(K Y_s)Y_{s+1}
=\begin{cases}
Y_s & C_s=M,\\
M Y_{s+1} & C_s=Z.
\end{cases}
$$

Direct expansion gives $C_i=E_{i-1}(K Y_{i+1})Y_{i-1}$. We can already compute $D_{i+1}$ from the just-proved $B_i$.

* If $C_{i-1}=Z$, then $E_{i-1}=M Y_i$. The first $Y_i$ acting on $K Y_{i+1}$ produces $D_{i+1} Y_{i-1}=D_i$, fixed by all further copies.
* If $C_{i-1}=M$, then $i\equiv1\bmod3$ and $i\ge4$. Hence $E_{i-1}=Y_{i-1}$, which acting on $K Y_{i+1}$ produces $D_{i+1}Y_{i-2}=Y_i^{[n]}Y_{i-2}$. Its first application gives $E_{i-2}=M Y_{i-1}=D_i$, again fixed.

Thus $C_i=H_i$ in both cases. This completes the simultaneous induction. The point of the auxiliary identity is that a variable number of steps becomes a single transition as soon as the first step lands on a diagonal.

## Reading out the result

Set $i=n-1\ge1$ and $U=K^2 T$. Then

$$
\begin{aligned}
Y_{i+1}T&=Y_{i+1}(K T)Y_i=T U Y_i Y_i\\
&=Y_i U(K Y_i)U Y_i=Y_i(K Y_i)U Y_i\\
&=D_i Y_{i-1}U Y_i.
\end{aligned}
$$

Here $Y_i U=T Y_{i-1}=Y_i$. For $i=1$ the first two factors $D_1 Y_0$ give $M$. For $i\ge2$ they give $H_i$, already calculated. The two returns are $M U Y_i=K T$ and $Z U Y_i=M Y_i$, as claimed.

All the $Y_j$ have finite normal forms by induction on $j$. For a fresh variable $a$, successive applications of $Y_i$ start with $R_0=a$ and give

$$
R_{k+1}=R_k\,Y_{i-1}\,(\lambda x.R_k)\,Y_{i-1},
$$

where $x$ is fresh. Each $R_k$ is neutral with head $a$ after normalizing the displayed $Y$ terms. Thus $M Y_i$ normalizes to $\lambda a.R_n$ with a variable-headed body. The other nonnumerical branch $K T$ has three leading binders. Neither can be a literal Church numeral.

## Independent finite check

There is even a closed size formula. The BLC length $y_j$ of normalized $Y_j$ starts at $8+5n$ and satisfies $y_{j+1}=15+2y_j$. Inside $R_n$ the $2^n$ copies of $a$ are distributed among extra binder depths by the binomial coefficients. Each such occurrence at depth $d$ costs $2+d$ bits, while the other $2^n-1$ internal nodes cost $8+2y_{n-2}$ each. The following checks the source, the resulting size and the numerical status on the first six inputs.

```python
from atlas import point
from blc import parse
from blocks_bound import named
from numerals import concrete

P = parse("010001101000000101011011000110110")
assert P == named(r"(\m.m m) (\t\a.a t (\x.a) t)")

def bitsize(n):
    if n < 2:
        return 6 + 5*n
    if n == 2 or n % 3 == 1:
        return 25
    y = (23 + 5*n) * 2**(n - 2) - 15
    return 2 + (4 + n)*2**(n - 1) + (2**n - 1)*(8 + 2*y)

for n in range(6):
    assert point(P, n, 1_000_000) == bitsize(n)
    assert concrete(P, n, fuel=1_000_000) is (n < 2)
```

The measured sizes were 6, 11, 25, 940, 25 and 23,272. These checks do not replace the induction. In particular a finite fuel cutoff gives no evidence that the program diverges.
