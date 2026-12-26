# A self-application that builds arbitrarily high towers of ω

[Tromp's 79-bit E](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/E0.lam) builds a fresh stack of higher-order operators for each input. A small change makes every operator in the stack run faster and saves two bits. A different placement of one extra input then beats the matching $\varepsilon_0$ row.

Use full β-normalization without η and require literal Church output on every $C_n=\lambda f x.f^n x$, starting at zero. Count the bits of the closed operator alone. Write $\tau_1=\omega,\ \tau_{m+1}=\omega^{\tau_m}$, $\Phi_m=F_{\tau_m}$ and $E_*(n)=F_{\varepsilon_0}(n)=\Phi_n(n)$ on positive inputs, with [the convention and ordinal identities of note 175](175-towers.md). This comparison only needs $n\ge6$.

~~~text
Z = λx y.y
d₀ = λs y.s y y
G = λc d.c (λs x.d (λh.s h x)) (d d)

P n = n G Z d₀ n
00010101011000000101110000001111000010111101011001101000001000000101110101010

Q n = n (n G) Z d₀ n
000101010110011000000101110000001111000010111101011001101000001000000101110101010
~~~

Both programs are strict. For their index functions p and q, the bounds are

$$
\begin{aligned}
\Phi_{n-2}(n)&<p(n)<\Phi_{n-1}(n) &&\text{(77 bits)},\\
\Phi_{n^2-2}(n)&<q(n)<\Phi_{n^2-1}(n) &&\text{(81 bits)}.
\end{aligned}
$$

In particular $E_*(n-2)<p(n)<E_*(n)<q(n)<E_*(n^2-1)$. The first program eventually beats each fixed $F_\alpha$ for $\alpha<\varepsilon_0$. The second beats the exact matching diagonal. The same first-line bounds hold for Tromp's original E. None of these are claims of global minimality.

## Why copy d?

In [the source](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/E0.lam), the final argument of G is $d\,I$, for $I=\lambda x.x$. The source credits 2014melo03 and Bertram Felgenhauer for the underlying design and optimization. We replace this argument by $d\,d$. The variable d under the innermost binder costs two bits. I costs four.

Write $d_{i+1}=\lambda s x.d_i(\lambda h.s\,h\,x)$. An induction with a fresh first argument gives

$$
d_i\,s\,x_i\cdots x_1\,y=s\,y\,x_i\cdots x_1\,y.
$$

For the step, applying $d_i$ to the new continuation substitutes y for h and inserts $x_{i+1}$ just after that y. Thus $d_i I$ is $L_i$, the operator of [note 175](175-towers.md) at positive i. But self-application gives

$$
W_i\,x_i\cdots x_1\,y
= d_i\,d_i\,x_i\cdots x_1\,y
= d_i\,y\,x_i\cdots x_1\,y
= y\,y\,x_i\cdots x_1\,y.
$$

In effect the stack builds the *same* new clock $y^y$ at every type at once. At the bottom $W_0\,y=y\,y\,y$, giving index $y^{y^y}$ at $y\ge2$.

Let t be n for P or $n^2$ for Q, since n repetitions of n copies give $n^2$ copies. Unrolling G t times puts $d_t$ in the position discarded by Z and puts all the W terms in reverse order. Thus on $n\ge1$ the result is

$$ W_{t-1}\,W_{t-2}\cdots W_0\,C_n. $$

At input zero both answers are $Z\,d_0\,Z=Z$. At one both give $W_0 C_1=C_1$ by β alone. With the original $d\,I$ the bottom action is $y\,y$, giving $C_1$ at one as well.

## Totality and the lower bound

Use the spaces $A_i$ from [note 175](175-towers.md) on $x\ge2$. At sort zero take strictly increasing functions at least successor s. Each higher sort consists of inflationary maps on the preceding sort preserving pointwise comparisons on every tail. A comparison at higher sort uses identical remaining arguments and compares the numerical results at all final inputs on that tail. Write $M_0=s$ and $M_i$ for the interpretation of $L_i$ at $i\ge1$.

At positive sort the interpretation of $W_i$ follows the rule for $M_i$ with $x^x$ in place of x **only as iteration count**. At sort one it sends f to $x\mapsto f^{[x^x]}(x)$. At higher sorts the operation is

$$ (W_i B)Y\cdots x=(B^{[x^x]}Y)\cdots x. $$

Every $W_i$ belongs to the corresponding space. This uses increasing clocks and the inflation of every operand, exactly as for $M_i$. The literal lambda terms realize these operations, since $C_x C_x$ has index $x^x$ and the remaining inputs are ordinary finite iterations at the indicated type. Realization means sending realized inputs to realizations of the result, terminating at β-convertibility with an actual Church numeral. This proves normalizability for all $n\ge2$. It does not require full normalization of any unused intermediate operator.

For $r=t-1$ the result strictly dominates $(M_r M_{r-1}\cdots M_0)(n)=\Phi_{r-1}(n)$ once $r\ge2$. Indeed each operation dominates its canonical counterpart, and after replacing all but the last argument we have $W_0>s$. For strictness, the canonical prefix $M_r M_{r-1}\cdots M_1$ is a $V_{1,\alpha}$ by the ordinal identity of note 175. Every such operator preserves strict pointwise comparison of numerical functions. At zero ordinal this is ordinary positive iteration by $M_1$. At a successor the comparison persists through x applications of the preceding operator. At a limit use the induction hypothesis at $\alpha[x]$ for the given x.

## Simulating all the large clocks

The upper bound must pay for a number of accelerated stages that grows with n. Paying separately by adding a constant number of tower levels per stage would lose the comparison we want.

Work now on the common tail $x\ge6$. Put $B_0=F_5$ and $B_i=M_{i+1}M_i$ for $i\ge1$. Call an upper argument large if it dominates $M_i$ at positive sort and $F_5$ at sort zero. In particular every $B_i$ is large.

Define a relation $X\,R_{i,u}\,Y$ on the tail from $u\ge6$. At sort zero it means $X\le_u Y$ and Y is large. At positive sort it means Y is large and for every $v\ge u$ and all $a\,R_{i-1,v}\,b$ we have

$$ X a\,R_{i-1,v}\,Y b. $$

The comparisons persist on smaller tails and are preserved by applying paired operators to paired inputs. In particular one may iterate paired operations equally many times. Equivalently, for a large Y check the final numerical inequality at each $x\ge u$ on complete lists of remaining arguments paired at x. This follows by unwinding the definition. Each upper intermediate is large since the upper operation is inflationary and its argument is large.

**Claim.** $W_i\,R_{i,6}\,B_i$ simultaneously for every i.

At zero $x^{x^x}<F_5(x)$, since two calls of $F_2(t)=t2^t$ beat $t^t$ and four beat $t^{t^t}$. At $i\ge1$ fix a list of paired arguments at x. Write h for $M_i$ on the upper list, leaving the last numerical argument free. By inflation down the list $z=h(x)\ge F_5(x)>x^x$. In $W_i$ the $x^x$ copies of the first lower operator can be replaced by equally many copies of its paired upper operator on the remaining upper arguments. At sort one these are ordinary calls on x. Increasing the count to z and the last input to z bounds the result by $h(z)$.

The upper operator $B_i$ on this same list already supplies at least $h(h(x))$. Indeed, if D is large at positive sort j and Y is large at the preceding sort, then

$$ (M_{j+1}D)Y\ge D(DY)\ge M_j(DY). $$

The first comparison uses at least two iterations, the second uses $D\ge M_j$. Now $DY$ is large, so repeat downwards until reaching $M_1 h$, whose x calls cover two. At $i=1$ the descent immediately gives $M_1h$. This proves the claim without any dependence on i in the tail threshold.

Consequently $p(n)$ or $q(n)$ is bounded by $(B_r B_{r-1}\cdots B_0)(n)$. It remains to supply all the improved arguments by a *single* extra high-level operation.

For $j\ge2$ and $D\ge M_j$,

$$
 (M_{j+1}D)M_{j-1}\ \ge\ M_j(D B_{j-1}).
$$

At least three iterations are available. The first sends $M_{j-1}$ above $M_j M_{j-1}=B_{j-1}$. Retain the second and bound the third from below by $M_j$. At $j=1$ the same conclusion needed at the bottom is $(M_2D)s\ge D B_0$. Indeed the first five copies of $D\ge M_1$ reach at least $F_5$ and the sixth pays for D itself.

Start with $D=B_r$ and apply these estimates down the list, retaining the updated D at each step. This gives

$$
 (B_r B_{r-1}\cdots B_0)(n)
 \le ((M_{r+1}^{[2]}M_r) M_{r-1}\cdots M_0)(n)
 < ((M_{r+1}^{[n]}M_r) M_{r-1}\cdots M_0)(n)
 =\Phi_r(n).
$$

The strict comparison holds by the same two-call descent on canonical arguments, where being at least s suffices at the bottom. Each further application of $M_{r+1}$ strictly improves the numerical result. Note 175 also gives the strict ordering in the finite tower height, on this common tail. Substituting $r=n-1$ and $r=n^2-1$ gives the stated intervals. For Tromp's original E all positive stages are $M_i$ and its bottom seed lies between s and $W_0$, so the same estimates apply. The 81-bit construction also beats $E_*$ for running maxima, since it does so pointwise. For the upper estimates every finite initial record is eventually absorbed by the increasing bounds. A numeral of index k has unshared BLC size $5k+6$.

## Why this beats every fixed row below ε₀

Fix any $\alpha<\varepsilon_0$, even with a complicated sum of powers. Let $c(\alpha)$ be the largest finite coefficient anywhere in its Cantor normal form, recursing into the exponents and using zero for the empty form. For $n>c(\alpha)$ and any limit $\lambda>\alpha$ below $\varepsilon_0$ we have $\lambda[n]>\alpha$.

To check the last assertion, write $\lambda=\gamma+\omega^\xi$ by splitting off one copy. If $\alpha\le\gamma$ there is nothing to check. Otherwise $\alpha=\gamma+\rho$ with $0<\rho<\omega^\xi$. For $\xi=\delta+1$, the coefficient of $\omega^\delta$ in $\rho$ is below n, so $\rho<\omega^\delta n$. For a limit $\xi$, let $\eta<\xi$ be the leading exponent of $\rho$. Induction on the limit ordinal gives $\eta<\xi[n]$ since $c(\eta)\le c(\alpha)$. Thus $\rho<\omega^{\xi[n]}$, proving the claim.

Now choose $n\ge6$ with $n>c(\alpha)$ and $\tau_{n-2}>\alpha$. Descend from $\tau_{n-2}$ by taking ordinary predecessors or the fundamental sequence at n. The descent cannot skip below $\alpha$, and reaches it by well-foundedness. Each step weakly decreases the value at n since a successor performs n iterations of an increasing function above the identity. Therefore $p(n)>\Phi_{n-2}(n)\ge F_\alpha(n)$. This uses the same coefficient idea as [Lemma 7.3 of A Walk with Goodstein](https://www.cambridge.org/core/journals/bulletin-of-symbolic-logic/article/walk-with-goodstein/FA21BEB7DF1B04340FBD0E962A7327B4), with our fundamental sequences. The argument works as well for the lower bound in [note 187](187-skip.md) with $\omega^{n-1}$ in place of $\tau_{n-2}$ and $\alpha<\omega^\omega$.

## Reproducible checks and scope

The following checks use the repository's full leftmost outermost reducer. They check the original and modified zero and one cases, print the BLC strings and compare the first eleven generated operators against their expected β-normal forms.

~~~python
import ait_import
import blc
from atlas import numeral
from last_loss import contract

def read(s):
    return ait_import.compile_term(ait_import.parse(s))

def nf(t):
    for k in range(1000):
        u = contract(t)
        if u is None:
            return t, k
        t = u
    raise AssertionError('too many steps')

z = numeral(0)
d = read(r'\s\y.s y y')
G = read(r'\c\d.c (\s\x.d (\h.s h x)) (d d)')
T = read(r'\c\d.c (\s\x.d (\h.s h x)) (d (\x.x))')
for q in [(0,T), (0,G), (0,(0,G))]:
    p = ((((q,z),d),0),)
    print(len(blc.encode(p)), blc.encode(p))
    for n in (0,1):
        output,k = nf((p,numeral(n)))
        assert output == numeral(n)
        print(n,k)

def arity(i):
    vs = ['x'+str(j) for j in range(i)]
    s = ''.join('\\'+v for v in vs)+r'\y.y y'
    return read(s + ' ' + ' '.join(vs) + ' y')

step = read(r'\d\s\x.d (\h.s h x)')
for i in range(11):
    assert nf((d,d))[0] == arity(i)
    d = step,d
~~~

The three programs take respectively 5, 5 and 5 steps at zero and 12, 15 and 17 at one. Those tests are separate from the mathematical growth proof. This argument applies to the displayed stack generator. It makes no claim about the different programs in [BBE0](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BBE0.lam) or [BO](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BO.lam).

## A one-input sandwich and a faster clock at the same price

Two more members are useful. Let $\Delta=\lambda d.d\,d$.

~~~text
R n = n G Δ d₀ n
0001010101100000010111000000111100001011110101100110100001101000000101110101010

S n = (n n) G Z d₀ n
000101010101101000000101110000001111000010111101011001101000001000000101110101010
~~~

R costs 79 bits. Replacing Z by $\Delta$ keeps one more operator $d_n d_n=W_n$ at the head. Thus $r=n$ in the bounds above. For $n\ge6$ its index u satisfies

$$ E_*(n-1)<\Phi_{n-1}(n)<u(n)<\Phi_n(n)=E_*(n). $$

S costs 81 bits, the same as Q. Its first application builds a new numeral, giving $t=n^n$ on the positive tail. Write v for its index. We have

$$ \Phi_{n^n-2}(n)<v(n)<\Phi_{n^n-1}(n). $$

Thus S eventually beats Q even for running maxima, by the separation of heights. These variants illustrate a second benefit of self-application. At zero, R gives $W_0 Z=Z\,Z\,Z=Z$. For S, $Z\,Z=I$ causes exactly one G step and hence the same answer $W_0 Z$. With the original update, S would have failed at zero. R makes no update there. At one both succeed since $W_1 W_0 C_1=W_0 C_1=C_1$.

The following lines can be added to the replay. They give 10 and 28 steps for R, then 13 and 17 for S.

~~~python
delta = read(r'\d.d d')
for clock, start in [((0, G), delta), (((0, 0), G), z)]:
    p = ((((clock, start), read(r'\s\y.s y y')), 0),)
    print(len(blc.encode(p)), blc.encode(p))
    for n in (0, 1):
        output, k = nf((p, numeral(n)))
        assert output == numeral(n)
        print(n, k)
~~~

## What the family recognizer checks

[The recognizer](../epsilon.py) allows arbitrary products of numeral trees around G, as in [note 173](173-quadratic.md). On positive inputs their indices multiply to the number t of updates. The proof uses only the resulting height, and every comparison has a common lower threshold six. With one input leaf we have $t=n$. With two or more, $t\ge n^2$, so both versions with the self-copy update and either terminal continuation eventually beat $E_*$. With a Z terminal the top layer is $t-1$, with the self-application terminal it is t.

At zero the factor bits are evaluated by Boolean implication as in [the exact construction](182-epsilon.md). When the bracket reduces to I, there are zero updates. When it reduces to G, there is one. For the self-copy update the former gives zero for both terminals. In the latter case the Z terminal gives $W_0 Z=Z$ and the self-application terminal gives $W_1 W_0 Z=Z Z W_0 Z=W_0 Z=Z$. At one the two calculations are the ones already checked above. For the original Tromp update with a Z terminal, zero steps work but one step gives $d_0 I Z=Z Z=I$, so that case is excluded. Its accepted positive comparisons use the same height bounds.

Run `python3 epsilon.py` for the examples and `python3 -m unittest test_epsilon.Epsilon` for both successful and failing clocks. The programs are also used as inner computations in [the weak-head cost construction](185-forcing.md).
