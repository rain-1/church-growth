# An odd tower gives a counterexample at three

The 41-bit rank **168226150**, `00010001011010011011001100000010111010110`, fails strict numericality at **3**. The output has only one leading binder. This concerns full β-normalization without η and does not claim divergence.

Write $T a b=a\,b\,a$. The source is $\lambda m.(\lambda b.b\,b\,(b\,m))(m\,T)$. At $M=C_3$, set $U=T^{[3]}$, $X_i=T^{[i]} M$, $Y_i=T^{[i]} U$. Brackets denote composition powers. Peeling three copies with $T a b=a\,b\,a$ gives

$$
U U (U M)=Y_3 X_3=(U X_3)Y_0 Y_1 Y_2=X_6\, U\, (T U)\,(T(T U)).
$$

## Interpreting an unknown number of copies

The following abstract evaluation is a finite certificate. Each class contains terms up to β-conversion.

- $N$ contains Church numerals of odd index at least 3. $U$ retains the exact builder above.
- $x(A)$ contains $T a$ for $a$ in $A$.
- $p(A)$ contains $a^{[q]}$ for $a$ in $A$ and odd $q\ge3$.
- $H$ contains $T^{[v]}a$ for $a$ in $N$ and odd $v\ge9$.

Compute the action of one class on another as follows.

1. $N N$ gives $N$. Applying $N$ to $p(A)$ gives $p(A)$ because multiplicities multiply. Otherwise applying $N$ to $A$ gives $p(A)$.
2. $U B$ gives $x^3(B)$ and $x(A) B$ computes $(A B) A$.
3. $p(U)N$ gives $H$, by multiplying the unknown count by 3. In all other calls of $p(A)$ on $B$, compute the first five abstract steps of iterating $A$ on $B$. Require steps 3 and 5 to agree, and return the class at step 3. This is sound for every odd count from 3 onward because each abstract step applies to **all** representatives of the current class.
4. Only use $H$ on $x^j(N)$, $j\ge0$. This always gives $N$. Apply [the verified odd matrix](195-clock-colours.md) at $n=3,r=1$. Every height in $H$ has colour 7, and all of row 7 is zero. Different odd base numerals are permitted.

The recursive calculation in [finish41.py](../finish41.py) checks every side condition. Each returning call has a finite tree of the four inferences. The three top-level applications give

| After consuming | Result class |
|---|---|
| $U$ | $p(x^5(N))$ |
| $T U$ | $p(x^2(N))$ |
| $T(T U)$ | $p(x(N))$ |

Now $T C_q$ acts by $b\mapsto b^{[q]} C_q$. On a fresh variable this is variable-headed with at least one argument. Applying further copies retains that head. All these terms have normal forms since the resulting finite trees use only the variable as an application head and normal numeral leaves. Hence the final composition has exactly one leading binder and cannot be a literal Church numeral.

Replay `python3 -m unittest -v test_finish41`. The special rule for $H$ has a restricted argument domain. The certificate does not classify the full domain of this program.
