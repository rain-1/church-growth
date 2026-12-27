# 291. A weighted word hidden in a swap

The 33-bit program `000101100001100000010111101011010` is

$$
F=\lambda m.m\,(\lambda a.a\,(\lambda b c.a\,c\,b))\,m.
$$

Put $C_n=\lambda f x.f^{[n]}x$, with brackets denoting iterated application. Then **$F C_n$ has no full β-normal form at any $n\ge4$**. In particular its running maximum over successful numerical answers is bounded. The proof makes no claim about reaching a first lambda.

The combinator $T a=a\,(\operatorname{flip}a)$ takes a function and supplies it with itself with its arguments reversed, where $\operatorname{flip}a=\lambda b c.a\,c\,b$. At input four this innocent swap leads to two strings of lengths 1 and 2,053. The actual letters can be discarded. All we need is a lower bound on the weight of each prefix.

## Why a single infinite subcalculation suffices

For positive $n$ every binder in $F C_n$ uses its argument. Thus these terms belong to $\lambda I$. By the [non-erasing argument in note 224](224-relay.md), existence of a β-normal form here would imply strong normalization. In brief, induct on the length of a leftmost normalizing reduction, breaking ties by term size. Under a lambda or at a variable head, apply induction to the subterms. At a head redex its contractum is strongly normalizing by induction. The argument survives in that contractum, so it too is strongly normalizing. Infinite reduction inside the body would also survive substitution. A postponed head contraction can only produce a reduct of the original contractum. Thus an infinite reduction is impossible.

Write $u\leadsto v$ when finitely many forward β steps from $u$ produce a term containing $v$ as a subterm. We may continue inside this occurrence under any surrounding context. An infinite chain spending infinitely many actual steps refutes normalization. This would be unsafe in the presence of erasing binders.

## Four iterations expose a pair of words

Fix $n\ge4$. Put $h=n-1$, $M=C_n$, and use $s$ for the unary operation

$$s z=\lambda y.y^{[n]}z.$$

It is $\operatorname{flip}M$. The first two iterations of $T$ are

$$
A=T M=\lambda z.s^{[n]} z,\qquad
R=\operatorname{flip}A,\qquad
B=T A=s^{[n]}R.
$$

Let $U_i=s^{[i]}R$ and $D=U_h$, so $B=sD$. For the next two iterations put $Q=\operatorname{flip}B$, $q=Q^{[h]}D$. Direct substitution gives

$$
Q z y=y^{[n]}D\,z,\quad
C=T B=Q^{[n]}D=Q q,\quad
V=\operatorname{flip}C,\quad V z y=y^{[n]}D\,q\,z.
$$

Consequently

$$
T C=V^{[n]}D\,q\leadsto q D\leadsto D D.
$$

Indeed the outer $V$ yields $q^{[n]}D$ with more operands, and $q D$ yields $D^{[n]}D$ with an extra operand. Since $F M=T^{[n]}M$, the fourth iteration occurs even when $n>4$.

The same formulas through the available iterations settle the small inputs. At zero $F M=M$. At one $A=\lambda z y.y z$. At two $B=\lambda y.y^{[2]}(s R)$ and at three $C=\lambda y.y^{[3]}D\,q$. The last two have only one leading lambda followed by a variable head. The exact numerical domain is therefore $\{0\}$, with running maximum zero.

## The gap that regenerates itself

Introduce a second letter $r z=R z$. Words act by nesting, so $rsz=r(s z)$. We have two rules

$$
(s z)y=y^{[n]}z,\qquad (r z)y=z^{[n]}(s^{[h]}y).
$$

For $i,j>0$, $U_i U_j\leadsto U_j U_{i-1}\leadsto U_{i-1}U_{j-1}$. In particular $D D\leadsto U_1 U_1$. If we can introduce **any positive gap** $d$ between the two lengths, we win. Indeed

$$
U_i U_{i+d}\leadsto U_1 U_{d+1}
\leadsto U_{d+1}(r^{[n]}U_d)
\leadsto (r^{[n]}U_d)U_d
\leadsto U_d U_{d+nh}.
$$

The second arrow uses $U_1 U_{d+1}=U_{d+1}^{[n]}R$. Its innermost application $U_{d+1}R$ gives $R^{[n]}U_d=r^{[n]}U_d$, and there is another copy of $U_{d+1}$ waiting. For the last arrow repeatedly take the innermost application in the $r$ rule. The new gap is $nh>0$ independently of the old one. Repeating the chain contracts infinitely many redexes.

## Creating the first gap

For a bare word $P$ let $P^k$ denote concatenation of $k$ copies. Define

$$P_0=r,\qquad P_{k+1}=P_k^n s^h.$$

By induction $(r^{[k]}R)x$ reduces to $P_k x$. Now $U_1 U_1=U_1^{[n]}R$. Its first inner application gives $r^{[n]} R$. The second gives $(r^{[n]}R)^{[n]}R=P_n^n R$. A third copy of $U_1$ therefore exposes $(P_n^n R)R$ as a subterm. Write $W=P_n^n$.

Give $r$ weight $h$ and $s$ weight $-1$. The weight of $P_k$ satisfies $w_0=h$, $w_{k+1}=n w_k-h$, hence

$$w_k=1+(n-2)n^k.$$

Every prefix of $P_k$ has nonnegative weight. This follows by induction through the $n$ copies, then the final decreasing run of $s$ letters ends at the positive weight $w_{k+1}$. The same property holds for $W$.

Starting from $(W R)U_0$, strip the letters from the left. The current right operand is $U_j$ where $j$ is the weight consumed. For $r$ use $(r z)U_j\leadsto z U_{j+h}$. For $s$ use $(s z)U_j\leadsto U_j z\leadsto z U_{j-1}$. The prefix condition guarantees $j\ge1$ whenever this subtraction is needed. Stop **before** the last letter, which is $s$. We have reached

$$
U_1 U_{1+n w_n}.
$$

This is exactly the positive gap needed above. At four the gap is 2,052. Every subsequent trip around the loop restores the gap to twelve.

## Small check

The proof is handwritten. This check replays just the word arithmetic at four, without expanding a lambda term or relying on a timeout.

```python
n = 4
p = "r"
for _ in range(n):
    p = p * n + "s" * (n - 1)
word = p * n
j = 0
for letter in word[:-1]:
    j += n - 1 if letter == "r" else -1
    assert j >= 0
assert word[-1] == "s" and j == 2053
assert j - 1 == n * (1 + (n - 2) * n**n)
```
