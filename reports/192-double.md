# Two applications return to a numeral

We require full β-normalization without η to a literal Church numeral on each Church input, starting at zero. Write $M=C_n$, $K a b=a$ and $N=C_v$ for a variable numeral. Brackets mean iteration. The cases refer to [the original 40-bit ledger](../results/ordinal40.csv). The three programs below are strictly numerical.

## 721 and the missing half of an induction

Take $X_0=M$, $X_{i+1}b=b(b X_i)$, and compute $X_n M (K M) M$. The heights in this computation evade a direct finite tag calculation, since a power may act on its own base. On the tail $n\ge2$ work with numerals of index at least two of the same parity as n. Ordinary numeral application preserves this class via exponentiation.

Prove simultaneously that $X_i^{[2]}N$ and $X_i^{[2]}X_i$ are numerical in this class. At zero this is immediate. Write $X=X_i$ and $Y=X_{i+1}$. Then

$$Y N=X^{[v^2]},\qquad Y X=X^{[2]}X,\qquad Y Y=Y(Y X).$$

By the second hypothesis $Y X$ is numerical, so both $Y N$ and $Y Y$ are positive powers of X. But $Y(X^{[r]})=X^{[2r]}X$ is numerical for **every** $r\ge1$. The first two calls use the diagonal hypothesis and the remaining pairs use the numerical one. This proves both next hypotheses.

Since $X_{n-1}(K M)=M$, the answer reduces to $X_{n-1}^{[n^2-1]} M M$. For odd n the number of copies is even. For even n one last copy acts on some N with even index v. The result after supplying M is then $X_{n-2}^{[v^2]}M$, again an even number of copies.

## 108 and alternation between functions and numerals

Set $T a b=b a M$, $G b=b(b T)$, $X=T T$ and $Y_i=T^{[i]} M$. The program is $G G$. Since $G T=T X$, we obtain

$$G G=(G T)((G T)T)=(M X M)X M.$$

Each $Y_i$ sends numerals of the input parity to numerals of that parity. Indeed $Y_{i+1}N=Y_i^{[v]}M$. On a numeral N, X gives $Y_v$. On $Y_i$ for $i>0$, X gives $Y_i T M=Y_i M M$, numerical again.

For even n the initial $M X M$ is thus a numeral of even index, so repeating the same alternation that many times from M ends numerically. For odd n the initial result is some $Y_j$ with $j\ge2$. Then $Y_j X M=X Y_{j-1} M M$, numerical by the same calculation.

## 925 and a family of shrinking stacks

Set $F a b=a(K b)a(K b)b$. We have $F(K M)F=M F$, and hence

$$F F M=M F(K M)M=X_n M,\qquad X_0=K M,\quad X_{i+1}=F X_i.$$

For $n\ge2$, $X_1=M$ by β conversion. Prove for all $i\ge1$ that $X_i$ sends any stack $K^j N$ to a stack of depth at most j. This holds for M because positive iteration preserves every constant. In the step put $b=K^j N$ and $X=X_i$. Then $X(K b)=K^r V$ with V numerical and $r\le j+1$. The new result is $(K^r V)X(K b)b$.

* For $r\ge3$ discard the three arguments.
* At $r=2$ the result is $V b$ and at $r=1$ it is $V(K b)b=b$.
* At $r=0$ the expression is $X^{[v]}(K b)b$ with v the index of V. The first call of X is known to return a numeral by this very branch. The other calls preserve numericality by induction at depth zero. The final application to b therefore has depth at most j.

Taking $j=0$ proves the claim without estimating the intermediate numerical indices.

## Replay of the older tail equations

The [dispatcher](../strict40special.py) uses a separate explicit list of the formulas from [note 171](171-races.md) that already prove literal numericality on $n\ge2$. They are 174, 393–394, 648, 676–677, 809, 812–813, 824–827, 857, 903, 909, 921 and 995. Each uses the indicated literal numerical recurrence or exact identity. In 676 the oracle can be instantiated by the input numeral, which maps numerals of index at least two to numerals of index at least two. In 909 and 921 the last argument has numerical right base. No upper-bound label alone is treated as evidence of output shape.

For these eighteen programs and the three above, `numerals.concrete` checks inputs zero and one on the whole operator. The two outputs have indices 0 and 1 except for 174, which gives 0 twice, and 393–394, which give 0 and 2. Run `python3 -m unittest test_strict40special`. The mathematical inductions are independent of any finite simulation on the tail.
