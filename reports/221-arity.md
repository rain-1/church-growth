# Forty more bits let the input choose the arity

The [198-bit construction](220-gamma.md) treats the previous tree as both arguments of a binary Veblen function. The next trick is to turn the **choice of handler** into a parameter. Each step creates one more place in which a tree can serve as an index.

Here is the 238-bit closed term. Expand J, H, W, U and D as in [note 220](220-gamma.md), binding H once as shown. Application associates leftwards.

~~~text
Arity = (λh n.n (λp g.h (λi a.a p (g i) a)) h (λi.W) U D n n) H

0100000101010101010110000001111100000010101101111001111011010110000000010111000000111100001011001111010110000111000110000001110001100000010110011101010101000000101100100000111000010110011111101001111011000000001110000101011111010111011010
~~~

**Theorem.** On every literal $C_n=\lambda f x.f^{[n]}x$, full β-normalization without η gives a literal Church numeral. Its index is zero and one at the first two inputs. At each $n\ge2$ its index exceeds $F_{\mathrm{SV}}(n)$, with SV the **small Veblen ordinal** and the sequences below. This gives a lower bound. It does not settle the program's exact growth or minimal size.

## The ordinal convention

We follow the finitary Veblen functions of [Ranzi and Strahm, `5, in particular Definition 5.3](https://home.inf.unibe.ch/thomas.strahm/download/pdf/FIT.pdf#page=16). A tuple is written highest slot first. Leading zeros can be discarded. Slot zero is the final argument. Write

$$ \theta_m=\varphi(1,\underbrace{0,\ldots,0}_{m}),\quad
 \theta_1=\varepsilon_0,\quad\theta_2=\Gamma_0,\quad
 \mathrm{SV}=\sup_{m\ge1}\theta_m,\quad\mathrm{SV}[x]=\theta_{x+1}. $$

The last equality specifies our fundamental sequence, including its offset. The supremum is the closure of zero under addition and the finitary functions. Indeed each $\theta_m$ is obtained by a finite expression. Any fixed finite tuple of arguments below the supremum is bounded by a sufficiently late $\theta_m$, with m also larger than its arity. Its value lies below that $\theta_m$ by the tuple comparison rule, and the same holds for sums by additive indecomposability.

Here is notation for working with a fixed higher prefix. For a normal function f with $f(0)>0$, define operators $E_m^a(f)$, each returning a normal function, and diagonals $d_m(f)$.

* $d_0(f)=f$.
* For $m\ge1$, put $E_m^0(f)=f$. At $a>0$, $E_m^a(f)$ enumerates the common fixed points of $d_{m-1}(E_m^c(f))$ for $c<a$, starting at index zero.
* Put $d_m(f)(z)=E_m^z(f)(0)$.

In the application f is $\omega^{(-)}$ or a previously fixed prefix with zeros in slots m through 1. Then $E_m^a(f)(b)$ sets slot m to a and slot zero to b. In particular $E_1^a(\omega^{(-)})(b)=\varphi_a(b)$. At slot two the fixed-point condition now varies the **row** of the binary function. For example $d_1(\omega^{(-)})(z)=\varphi_z(0)$.

We use the normal forms and comparison properties of [Corollaries 5.15–5.16 and Definition 5.17](https://home.inf.unibe.ch/thomas.strahm/download/pdf/FIT.pdf#page=19). Each argument is at most the value. Every argument strictly to the left of a nonzero argument is strictly smaller than the value. A tuple is normal when all its arguments are strictly smaller than its value. Otherwise its value equals the last nonzero argument, so we can use that argument's normal form directly. For $E_m^a(f)(b)$ with $a>0$, it therefore suffices to check equality with a or b before using the written tuple.

### Fundamental sequences below SV

Use predecessor and the Cantor prefix, exponent and limit-final-argument rules of [note 220](220-gamma.md). For a normal atom with least positive nonfinal slot m, entry $a>0$ and final argument b zero or successor, write $f_c=E_m^c(f)$. If $b=b'+1$ put $s=f_a(b')+1$. If $b=0$ put $s=0$, except that $s=1$ for $m=1$ with a successor. Then take

$$
 f_a(b)[x]=
 \begin{cases}
 (d_{m-1}(f_c))^{[x]}(s) & a=c+1,\\
 d_{m-1}(f_{a[x]})(s) & a\text{ a limit}.
 \end{cases}
$$

The single exceptional seed retains the project's earlier $\varepsilon_0$ convention. At $\theta_2$ this gives $\Gamma_0[x]$ of note 220 exactly.

For completeness, these sequences are cofinal. The following facts justify the use of the diagonal as a normal function. Induct on m, starting with $d_0$. Increasing the base f pointwise can only increase the diagonal. Indeed a fixed point of a larger normal function is a fixed point of a smaller one since both dominate the identity. Thus the comparison passes to the enumerators by induction on a. At fixed base the enumerators for increasing positive a have nested ranges. They also dominate f, since their values are fixed by $d_{m-1}(f)\ge f$. Hence the defining functions increase weakly with c. At a successor it suffices to be fixed by the last function. Its value at zero is $f_c(0)>0$, so its first fixed point is strictly larger than $f_c(0)$. At limit a the supremum of the earlier initial values is the first common fixed point by continuity. This proves normality of $d_m(f)$. It dominates f since at positive z its value is at least z and fixed by f, and at zero they agree.

At successor a, iteration from s converges to the desired next fixed point. At limit a each displayed approximant lies below the desired value by strict increase of the relevant function and the common fixed-point property. Each is at least $f_{a[x]}(s)$, itself fixed by every sufficiently early defining function. More explicitly, for any fixed $c<a$, once $a[x]>c$ the approximant lies above a fixed point of $d_{m-1}(f_c)$ at or above s. The supremum is a common fixed point because the intervening bounds $f_{a[x]}(s)$ are cofinal as well. To see the latter, $d_{m-1}(f_{a[x]})(s)$ is at most the least fixed point of that function at or above s, hence at most $f_{a[x]+1}(s)$. The indices $a[x]$ are cofinal in a. The supremum must be the first common fixed point at or above s, as required.

## A uniform lift of the tree operation

Use the ordinary and padded tree covers of [note 220](220-gamma.md), now with the steps just specified. All proofs there of readout, tree addition and W work unchanged. The only cases required of an exponent are zero, successor, limit and absorption at a fixed point.

Define

$$
 H_1=H,\qquad
 H_{m+1}\,g=H\,(\lambda i a.a\,H_m\,(g\,i)\,a),\qquad
 P_m(T,w)=T\,H_m\,w .
$$

Here w acts on trees. The fundamental identity is

$$
 P_m(J(t),w)=H\,(\lambda i.B_{m-1}(P_m(t_i,w))),
 \qquad
 B_0(v)=v,\quad B_j(v)(X)=P_j(X,v)(X)\quad(j>0).
$$

It follows immediately by folding the node. In particular the row argument and the final argument of $B_j$ are the **same tree**. There is no parsing of ordinal syntax in the lambda term.

### What survives one more lift?

Call a total tree operation w inflationary if it preserves every padded label of every positive operand. It then maps positive trees to positive trees. We take w to be defined also at the leaf so the tree operations are total there. In the statements below, saying w realizes f means that for any padded label b of its operand, the result covers $f(b)$ with padding.

For every inflationary w and every m the following hold.

1. $P_m(T,w)$ is total and inflationary. On a given positive operand it retains **any** padded label guaranteed by w on *all* positive inputs carrying a particular label of that operand.
2. If T covers a ordinarily, $P_m(T,w)$ on any positive operand covers a with padding.
3. Suppose w realizes a fixed higher prefix f as above. Whenever T covers a ordinarily, $P_m(T,w)$ realizes $E_k^a(f)$ for **every** $1\le k\le m$ with the lower slots free through k.

The range of k is important. It lets us use a longer clock without assuming numerical monotonicity in the ordinal index. All ordinal claims concern arguments and values below SV.

**Proof.** Induct first on m and then on T. At a leaf the output operation is w, with ordinary row label zero only. At a node write $v_i=P_m(t_i,w)$ and $g_i=B_{m-1}(v_i)$. By the two inductions $v_i$ and $g_i$ are inflationary. In particular, if $v_i$ guarantees a label on every positive operand with label b, then $g_i$ does so too. For $m>1$ this uses part 1 at the smaller m on the operand itself. For $m=1$ it is immediate.

Recall the fold by H with a fixed positive leaf replacement K. On a node $J(u)$ it first forms $C=J(j\mapsto V_K(u_j))$, then returns $J(i\mapsto g_i^{[i]}(C))$. As in note 220 use a third induction on the operand for this fold with K fixed. On the leaf it returns K, so C always covers 1 with padding. C retains every padded label b of $J(u)$ by the operand induction. The $g_i$ calls preserve those labels and their first call also supplies any guaranteed label from w by inheritance via $v_i$. The outer node may delay. This proves part 1. For part 2 use the ordinary label of $t_i$, which is a or its required step, and the induction for $v_i$. Its guarantee holds on **all** positive inputs, so $g_i$ supplies it too. Together these inductions justify totality even for ignored branches. At the top the replacement K is the original positive operand. For a leaf as top operand the literal fold returns that leaf when T is a node.

For part 3 fix $k\le m$. If a is zero part 1 gives f. If the desired value coincides with b or a, use part 1 or 2. At a normal limit-final-argument case C already covers the desired limit by the operand induction. It remains to realize the two lines of the sequence formula.

Fix $2\le x\le i$. If $t_i$ delays at a, then $v_i$ realizes $E_k^a(f)$ by the row induction, so the first $g_i$ call on C suffices by inheritance. Otherwise write c for the stepped row label. Then $v_i$ realizes $f_c=E_k^c(f)$. Now $g_i$ realizes $d_{k-1}(f_c)$.

* For $k=1$ use inheritance from $v_i$.
* For $k>1$ apply part 3 at the smaller arity $m-1$, selecting $k-1$. Given X of padded label z, use z as an ordinary row label of X and zero as a padded final label of X. The answer covers $E_{k-1}^z(f_c)(0)$ exactly as required.

For $b=0$ C supplies either needed seed. For $b=b'+1$ each relevant argument child covers $b'$ with padding, so the operand induction gives C the padded label $f_a(b')+1$. Thus x calls in the successor-row case or one call in the limit-row case supply the desired approximant. Further calls preserve it. This proves all three assertions. The same induction gives fold realizers as in note 220, with the smaller-arity operation used at a function carrier.

## Reading the program

For the displayed program $n$ repetitions produce $H_{n+1}$. On the constant family with value W its application to U is

$$ H_{n+1}(\lambda i.W)\,U=P_{n+1}(U,W)(U). $$

In this equation the first U has ordinary label 1, since its children are leaves of ordinary label zero. The second U has padded label zero. W realizes $\omega^{(-)}$. Taking $k=n+1$ proves the padded label $\theta_{n+1}$. The strict readout lemma now gives

$$
 \mathrm{index}(\mathrm{Arity}\ C_n)>F_{\theta_{n+1}}(n)=F_{\mathrm{SV}}(n)
 \qquad(n\ge2).
$$

At zero the result tree is positive so D immediately returns $C_0$. At one the finite branch at one ends with $C_1 C_1=C_1$. This proves strict numericality. In particular both the Γ₀ and the arity programs have complete boundary proofs without an assumption about the behavior of an untested branch.

[The replay](222-replay.md) separates finite evidence from these inductions. Run `python3 gamma_steps.py` to see the labels and `python3 gamma.py` for the two BLC programs.
