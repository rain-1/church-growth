# Three failures with finite normal forms

[Cases 324, 869 and 898](../results/ordinal40.csv) at 40 bits have ordinal upper bounds. None meets the strict requirement that on each literal Church input the full β-normal form is a literal numeral. Here are explicit failing inputs under β alone. Write $M=C_n$, $K a b=a$ and $S_j=K^j M$.

## 324 at two

Put $A_b c d=c\,b\,d$, $X_0=K M$ and $X_{i+1}=X_i A_{X_i}$. The answer is $X_{n^n}$. At $n=2$ we have $X_1=M$, then $X_2=M A_M$. On any positive numeral N the term $X_2 N$ reduces to $\lambda d.N M M d$, itself β-convertible to the positive numeral $N M M$ because the latter already reduces to a lambda.

Next $X_3=X_2 A_{X_2}=\lambda d.M X_2 M d$ is a positive numeral too, by applying $X_2$ twice to M. Thus $X_4$ is the positive iteration of $A_{X_3}$ with count the index of $X_3$. Its normal form has two binders c and d and body c applied to one or more copies of $X_3$ followed by d. A Church numeral with head c would have exactly one argument there. The additional binder that made η contraction useful for the size proof cannot save the shape.

## 869 at seven

The update is $X_{i+1}b=b X_i(K b)$, starting from $X_0=M$. The answer is $X_{n^n} M M$. On $S_0,S_1,S_2$ the new values are

$$X_i^{[n]} S_1,\qquad S_2,\qquad S_0.$$

At seven the initial table of depths is $(0,1,2)$, followed by $(1,2,0)$. The latter rotates by one. Seven rotations from 1 reach 2, giving $(2,2,0)$. This row is fixed since seven steps from 1 again reach 2. Thus the output is $S_2 M=S_1$, with an extra binder.

## 898 at three

Let $F a b=b(b b)a b(K b)$ and $X_i=F^{[i]} M$. The answer $F F M$ is $X_q S_1$ with $q=3^9$ because $M(M M)=C_q$ at three. The new row on $S_0,S_1,S_2$ is

$$
(X_i^{[q]} S_0)S_1,\qquad
(X_i^{[3]} S_1)S_2,\qquad S_1.
$$

All three arguments and answers stay in this set. For the last applications $S_j S_1$ has depth $1,0,1$ as j increases from 0 to 2, while $S_j S_2$ has depth $2,0,1$. For any map on three states the transient is at most two and the period divides six. Hence q and 3 have identical effects.

| i | Depths in the three columns |
|---:|:---|
| 0 | 0,1,2 |
| 1 | 1,0,1 |
| 2 | 0,2,1 |
| 3 | 1,1,1 |
| 4 | 0,0,1 |
| 5 | 1,2,1 |
| 6 | 0,1,1 |
| 7 | 1,0,1 |

Since $q\equiv3\pmod6$ the result is $S_1$, again with an extra binder.

Run `python3 -m unittest test_strict40special.Special.test_archive` to check the source hypotheses and the failure labels of [the dispatcher](../strict40special.py). These are explicit structural proofs. No minimality of the witness inputs is required or claimed.
