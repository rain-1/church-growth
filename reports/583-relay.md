# 583. Every Church-input program occurs on an arithmetic progression

[Address compiler](../relay583.py) · [Symbolic tests](../test_relay583.py) · [The 90-bit enumerator](552-fold.md) · [A selector with linear β cost](581-binary.md) · [Replay](583-replay.txt)

There is a way to turn an unwanted list of arguments into a counter. It answers a stronger question than whether a short program can return a chosen value. **Can one fixed program reproduce another program's entire sequence of answers, including its failures, at equally spaced inputs?**

Yes. Here is a 98-bit source. The only change to our 90-bit enumerator is the two extra occurrences of n at the end. Count every bit of the source after expanding the definitions. The free input is $N=C_n=\lambda f x.f^{[n]}x$. Use untyped β conversion, without η. Full normalization refers to normal order.

~~~text
I x       = x
K x y     = x
S x y z   = x z (y z)
G g t x   = g (g t (x S K)) (λa.a x)

U n       = n G I n n         90 bits
V n       = n G I n n n n     98 bits

00010101010101100000000101111001011110110010110000000010111101001110100000110000110110001010101010
~~~

## Three choices of address compiler

For any closed lambda term P, the [compiler](../relay583.py) computes integers $0<a<b$ such that the following holds for **every** $j\ge0$. The pair depends on P and on the mode, never on j.

| Mode | With $n=a+bj$, the root $V\,C_n$ is β-convertible to |
|---|---|
| Constant | $P$ |
| Native | $P\,C_n$ |
| Indexed | $P\,C_j$ |

The input progression is part of the proof. No instruction needs to know whether P terminates. These equalities apply to unsolvable terms as well. Constant mode gives bounded gaps between occurrences of every closed term. Native mode lets a program compute with the actual address. Indexed mode gives an **affine simulation** of any Church-input program.

**A second theorem about the original 90 bits.** In indexed mode, at exactly the same addresses,

$$
U\,C_{a+bj}\text{ has a full normal form}
\quad\Longleftrightarrow\quad
P\,C_j\text{ has a full normal form}.
$$

In fact $U\,C_{a+bj}$ always has a weak head. The chosen computation sits in a fixed argument position beneath two binders. One can recover its result at the root by applying the two extra numerals, precisely what V does. In native mode the corresponding assertion holds with $P C_n$.

For example, take $P=\lambda j.j\,(\lambda p x y.p\,y\,x)\,K\,I\,\Omega$ with $\Omega=(\lambda x.x x)(\lambda x.x x)$. It returns I on even numbers and loops on odd numbers. The 90-bit root exposes two lambdas all along its progression, but has a normal form on alternate entries only. More generally **every computably enumerable subset of the naturals occurs as the full-normalization domain along some arithmetic progression**. Indeed use a lambda program that simulates a recognizer for that set on its Church input and returns I on success, staying in head recursion otherwise. The program can instead be chosen to realize any partial computable numerical function. V then realizes its values and undefined inputs directly.

## Where the extra information was hiding

Use the operations $L x=x S K$ and $D x=\lambda c.c x$. Write $x_i$ for the result of reading i in exactly n bits from N, using L on zero and D on one, left to right. The [fold identity](552-fold.md#the-fold-still-chooses-a-program) gives
$$
U N=N x_0 x_1\cdots x_{2^n-1}.
$$
Inductively $G^{[h]}I$ applied to t and x appends every depth-h descendant of x to t in order. So **each adjacent pair at an even position has the form**
$$
x_{2i},x_{2i+1}=L y,D y
$$
for the same parent y. No normalization of y is needed.

Take $n\equiv4\pmod{10}$, $n\ge14$, and put $m=n+2$. Then $x_0=K,x_1=D Z$ where $Z=C_0$. To recall the reason, $L^2 N=I$ from seven onwards by the S recurrence, and L cycles through $I,Z,K,S,\lambda x y.x y x,I$. The first two leaves make $N K(D Z)$, which discards n more arguments before applying the next one to Z. Thus
$$
U N=x_m\, Z\,x_{m+1}\,x_{m+2}\cdots x_{2^n-1}.
$$
The [old compiler](551-wire.md) rebuilt the address to tell the selected leaf exactly how many arguments to erase. Here we arrange
$$
x_m=K(K\,T)
$$
for a controller T. It discards Z and $x_{m+1}$. The first unexamined index is even and the remaining number of pairs is
$$
k=\frac{2^n-(m+2)}2=2^{n-1}-\frac{n+4}{2}.
$$
The input is hidden in this number. For $n\ge14$ we have $2^{n-2}\le k<2^{n-1}$. Consequently
$$
\boxed{n=1+\mathrm{bitlength}(k).}
$$

## The two-marker calculation

Put $E=K K$. For every y, even one that diverges,
$$
(D y) E=K,\qquad N E=K K.
$$
The second equality holds because E is the constant K function and n is positive. Thus the second item of each real pair acts differently from the second copy of N tacked onto the end. In fact for arbitrary f, v, r,
$$
(D y) E f v r=f r,\qquad N E f v r=v.
$$

**Constant mode** needs only $\Delta=\lambda x.x x$ and
$$
R_P=\lambda r a b.b\,E\,\Delta\,P\,r,\qquad T=\Delta R_P.
$$
On every real pair $T\,(L y)\,(D y)=T$. At the end $T N N=P$. This is an unbounded recurrence with a constant description and no arithmetic. The first member of the pair is never demanded.

**Counting mode** generalizes the same rule to a state transition. Use $\mathrm{succ}\ t=\lambda f x.f(t f x)$, and define
~~~text
R r u t a b = b E (λx.x x u (succ t)) (u I t) r
T(u,t)      = R R u t
~~~
The three parameters of R that survive a step are its own code, a suspended computation and the current count. Direct substitution gives
$$
\begin{aligned}
T(u,t)\,(L y)\,(D y)&=T(u,\mathrm{succ}\ t),\\
T(u,t)\,N\,N&=u I t .
\end{aligned}
$$
Start with $T(u,Z)$. The k ordinary pairs produce $T(u,C_k)$. This is already the entire **90-bit** result. The **98-bit** result is $u I C_k$. The controller makes exactly k of these pair transitions in the specified expansion. This is an exponential scan. The [127-bit selector](581-binary.md) gives a different tradeoff, choosing a program in linear β cost.

**Why two markers?** In a uniform interface for arbitrary lists of these pairs, even returning I may require both. Suppose a controller F works on the empty list with one marker M, so $F M=I$. Take $y=K(K M)$, giving $L y=M$, and let $\Omega=\Delta\Delta$. Then with two pairs the same controller would give
$$
F(L y)(D y)(L\Omega)(D\Omega)M
=I(D y)(L\Omega)(D\Omega)M,
$$
which demands $L\Omega$ and diverges. With zero markers the empty list forces $F=I$, already defeated by the single pair starting with $L\Omega$. The two-marker controller works even in this adversarial interface. This is a local lower bound. Real leaf sequences are correlated, and a different compiler may exploit those correlations.

## Recovering the argument without a self-description

The scanned count k is a Church numeral. Here is how the decoder gets back to n. Let
~~~text
rotate p a b = p b (succ a)
half z       = z rotate K Z Z
step g m     = m (K (succ (g (half m)))) C₁
decode z     = z step (K C₁) z
~~~
Starting with two zeroes, two rotations increment each register once. After an odd last rotation the first register still holds the floor of half the number of moves. The expression $C_m\,\mathrm{rotate}\,K\,Z\,Z$ performs these rotations and takes the first register. Similarly cycling five registers and incrementing the one moved to the back implements floor division by five.

A zero input to step returns $C_1$. A positive input does one recursive call at half the value and adds one. Supplying k layers from the constant-one base is sufficient because halving a positive integer decreases it. Thus **decode** computes one plus bit length, including at zero with bit length zero. Native mode now has the function $F=\lambda z.P\,(\mathrm{decode}\ z)$ we want to deliver.

For indexed mode we must obtain the progression index j from n. There seems to be a circular dependence. The decoder would need the start and period of the progression, yet the period depends on the code of the decoder. We use a suffix whose length can be read from its own padding.

### Compiling the leaf

For any desired closed expression $K(K T)$ use the [open instructions](552-fold.md#rediscovering-k) to obtain the following binary string w.

1. Begin with the reset 111010100, which takes any starting term to I.
2. Write $K(K T)$ in prefix SK using bracket abstraction without η. Substitute the words below for its symbols.

| Symbol | Word | Operation on the state x |
|---|---|---|
| A, application | 1110111101100110111011000011101100 | $\lambda a b.x(a b)$ |
| S | 1101100 | $x S$ |
| K | 1101111011001101110110000 | $x K$ |

Reading both children after the application symbol applies x to their application. Thus reading w as a suffix gives $K(K T)$ independent of the preceding path. Its final symbol is either S or K. Both words end in 00 and **neither ends in 11100**. Write $d=|w|$.

In constant and native modes use w unchanged. In indexed mode use
$$
s=w\ \Vert\ \underbrace{11100\ \Vert\ \cdots\ \Vert\ 11100}_{d\text{ blocks}}.
$$
This five-bit word is an open identity, so the leaf is unchanged. Set $\ell=|s|$, hence $6d$ in indexed mode. In the other two modes $s=w$ and $\ell=d$.

### Placing the suffix

Let $v=[s]_2$. Choose the unique $q\in\{0,1,2,3,4\}$ making $q\,2^\ell+v\equiv1\bmod5$. This exists since 2 is invertible modulo five. Set
$$
a=q\,2^\ell+v-2,\qquad b=5\cdot2^\ell.
$$
The reset begins with one so $a\ge14$, and $a<b$. For all $j\ge0$,
$$
n=a+bj,\qquad m=n+2=(5j+q)2^\ell+v.
$$
In particular $n\equiv4\bmod 10$, m fits in n bits, and the selected leaf is precisely the one just compiled. This already proves the address claim once T is given.

### Reading the progression index

Here is the whole additional algorithm inside the indexed decoder, independent of w and d.

~~~text
A = B = n + 2
repeat n + 2 times
    if A mod 32 equals 28
        A = floor(A / 32)
        B = floor(B / 64)
return floor(B / 5)
~~~

The low five digits 11100 mean 28. Exactly d test successes occur before the first counter reaches the end of w. It then stays fixed. The second counter has shifted by **six digits for every five digits read**, thus by exactly $6d$ digits. This leaves $5j+q$ and the final division gives j.

The [source](../relay583.py) implements the registers as $\lambda c.c A B$. The low-bit test is five parities at successive halvings. Iterating $\lambda p x y.p y x$ on K computes evenness. The two shifts use five and six halvings respectively. This is a fixed lambda expression **index**, built before the progression is known. Indexed mode uses $F=\lambda z.P\,(\mathrm{index}\,(\mathrm{decode}\ z))$. No table of hard-coded addresses or oracle is involved.

## Why the original root reflects full normalization

The remaining detail is how to delay F. Putting F itself in the state risks leaving a second copy of a divergent program inside the answer. We require a closed **normal** u with $u I=_\beta F$. A simple transformation works even for $\Omega$.

Under a new binder i, replace each syntactic redex $f x$ by $i\,f'\,x'$ where the primes denote recursive transformation. Retain all other applications, recursively transform abstraction bodies and avoid capture. The compiler also guards applications headed by the literal S and K atoms before their expansion. Induction shows no application of an abstraction remains. Applying this normal form to I undoes every inserted guard by β reduction. This is u.

Now choose $T=T(u,Z)$ for the compiled leaf. After the ordinary pairs the **unmarked** answer is
$$
\lambda a b.b\,E\,(\lambda x.x x u C_{k+1})\,(u I C_k)\,R.
$$
Here E, R and the successor have their finite normal forms as given above. The only operand whose normalizability remains in question is $u I C_k$. The head b is bound, so the operand cannot be discarded in a full normal form. It normalizes exactly when the chosen computation does. In the marked source the final two N's instead select this operand and leave **no extra arguments**, proving the two root equalities.

## Consequences and costs

* **Positive density.** For any total computable g choose a program returning $C_{g(n)+1}$ in native mode. The strict numerical answer of the fixed 98-bit program exceeds $g(n)$ on a progression of density $1/b$. The 90-bit source at these same inputs has a full normal form containing that literal numeral, so its normal form in BLC has more than $g(n)$ bits. Only V scores the numeral directly. For V this also gives eventual dominance by the running record by choosing, for example, $1+\max_{i\le2n}g(i)$ as the target function.
* **A linear change of address.** For any partial Church-input program P the running record of V through $a+bj$ is at least the running record of P through j. The same computation is returned on that subsequence. There is no claim of preserving its running time.
* **Bounded gaps.** In constant mode a prefix SK tree p has period $5\cdot2^\ell$ with $\ell=2040+34\,\#A(p)+7\,\#S(p)+25\,\#K(p)$. The target occurs once in the fixed controller code. The emitter computes the constant by counting its other symbols and the reset. In every mode the binary length of the period grows at most linearly in the target's SK size. The number of additional binders enclosing that tree is fixed.
* **Cost of the escape.** The 98-bit construction explicitly scans $2^{n-1}-(n+4)/2$ pairs. A small description buys no speed guarantee. Our 90-bit direct enumerator remains shorter. [581](581-binary.md) pays for a different internal representation and achieves much cheaper traversal.

For the SK spelling AASKK of the identity these are the actual compiler outputs. The identity itself illustrates the difference between the three readouts.

| Mode | V at $a+bj$ | $\ell$ in $b=5\cdot2^\ell$ | Binary digits of a |
|---|---|---:|---:|
| Constant | I | 2,165 | 2,167 |
| Native | $C_{a+bj}$ | 27,648 | 27,650 |
| Indexed | $C_j$ | 1,422,420 | 1,422,422 |

## Replay

~~~sh
python3 -B relay583.py --mode constant
python3 -B relay583.py --mode native
python3 -B relay583.py --mode indexed
python3 -B relay583.py --blc 0010 --mode indexed --index 7 --output address.bits
python3 -B -m unittest -v test_relay583 test_fold552
~~~

The last compiler command writes the input number in binary for a literal result of $C_7$. The 1,422,426 ASCII digits, without a trailing newline, have SHA-256 `a92b41e1093e116010b7ab94b3cd2774ae467b2b3196939ee06a7b6ea93527c8`. It does not construct the corresponding Church input. The [checks](../test_relay583.py) independently parse emitted SK expressions, normalize the closed components, run the pair scanner with divergent operands, verify the arithmetic primitives and compare the compiled progressions with integer arithmetic. The [transcript](583-replay.txt) includes checksums for the three first addresses. These tests are cuts through the construction. The all-input statements rely on the mathematical inductions above. There is no claim of a Lean certificate, of an end-to-end reduction at a million-digit input or of a minimum size for this stronger property.
