# One more argument for each tower of ω

The [45-bit quadratic](173-quadratic.md) and the [58-bit third tower](174-third.md) are the first two higher-order instances of a uniform construction. This gives a **compiler** from any finite tower height to a strict Church program, and a comparison algorithm on a larger family. Use full β-normalization without η, with a literal Church numeral $C_k=\lambda f x.f^k x$ required on every input $C_n$, starting at zero. Count the bits of the closed operator alone. The unshared answer size is $5k+6$.

Set $\tau_1=\omega$, $\tau_{m+1}=\omega^{\tau_m}$ and $\Phi_m=F_{\tau_m}$, with the fundamental sequences of [note 174](174-third.md). Define

$$
L_m=\lambda a_m\ldots a_1 y.\ y\,a_m\cdots a_1\,y.
$$

Put $m+1$ copies of the input after the following expression, associating to the left, and abstract the input.

| m | Starting expression | Reason |
|---|---|---|
| Odd | $(n\,n)\,L_m$ | $n^n$ copies, preserves $L_m$ at zero |
| Even | $n\,(n\,L_m)$ | $n^2$ copies, erases $L_m$ at zero |

**Theorem.** For each $m\ge1$ this gives a strict program of $(m^2+21m+44)/2$ bits. Its output index p satisfies

$$\Phi_m(n)<p(n)<\Phi_m(\Phi_m(n))$$

eventually. At successive heights the costs are 33, 45, 58, 72, 87 and 103 bits. These are **upper bounds** on global minima. The construction uses no ordinal notation inside the lambda term.

## More than a generator

Allow any product of numeral-tree clocks and replace the penultimate copy of n by an arbitrary numeral tree C. More precisely the body is

$$
[Q_1(\ldots (Q_k L_m)\ldots)]\
\underbrace{n\ \cdots\ n}_{m-1}\ C\ n.
$$

Each tree has only n leaves, and $k\ge1$. With a leaves across the factors and b in C the size is $(m^2+21m+20)/2+4(a+b)$. The operator itself costs $(m^2+13m+16)/2$ bits, counting its binders, applications and de Bruijn indices.

At zero evaluate each tree in the Boolean implication algebra $Z=C_0$ false, I true. Let d be the conjunction of the factor bits and e the seed bit. The bracket returns $L_m$ for d true, I otherwise. Before C and the last Z we therefore have m copies of Z applied leftwards if d is true, or $m-1$ copies otherwise, with the empty block denoting I. An odd block is Z and an even block I. The exact strictness test is

$$ e\ \lor\ (d=(m\bmod 2)). $$

At one the answer is always the literal $C_1$. Every use of $C_1$ on a lambda can be reduced by β to that lambda. No contraction of an arbitrary η expansion is needed.

At $n\ge2$ write q for the product of the factor indices and c for the seed index. A leaf has index n and an application with indices u,v has index $v^u$. Thus $q=n$ if $a=1$, and $q\ge n^2$ otherwise. On the tail $x\ge n$ both q and $x^c$ fit below $F_4(x)$ for sufficiently large n depending on the fixed trees, by [the elementary clock bound](173-quadratic.md).

Here is the complete comparison with the matching row, including programs that pass only on the tail.

| Case | Eventual interval for p |
|---|---|
| $m=1$ or $a\ge2$ | $\Phi_m(n)<p(n)<\Phi_m(\Phi_m(n))$ |
| $m\ge2$ and $a=1$ | $\Phi_m(n-1)<p(n)<\Phi_m(n)$ |

The winning construction is therefore shortest within this family. With $a=b=1$ the first height fails at zero and the higher ones miss the matching target. We prove the comparison below. The stronger last line is useful because changing the input by one reverses the inequality.

## Interpreting the programs

Work from any fixed base $b_0\ge2$ on the integers $x\ge b_0$. Let $A_0$ consist of strictly increasing numerical functions at least successor s. For $r\ge1$, let $A_r$ consist of inflationary maps $A_{r-1}\to A_{r-1}$ preserving comparisons on every tail. A comparison $\le_t$ at any type means that after supplying the same remaining arguments the numerical results compare at every $x\ge t$. Inflationary means $Bf\ge f$ and preservation means $f\le_t g$ implies $Bf\le_t Bg$. We use ordinary total operations in this mathematical interpretation.

Put $M_0=s$ and for $r\ge1$ let $M_r$ be the interpretation of $L_r$. In particular

$$
M_1 f(x)=f^{[x]}(x),\qquad
(M_r B) Y\cdots x=(B^{[x]}Y)\cdots x \quad(r\ge2).
$$

Each $M_r$ belongs to $A_r$. Iteration preserves tail comparisons, the number of copies increases with the last input, and one copy already recovers the operand's action. These arguments apply also to any increasing positive clock in place of x. Brackets mean ordinary repeated application at the indicated type.

Fix n and take $b_0=n$. At sort $A_0$ the Church numeral of index c denotes $g(x)=x^c$. At each sort $A_i$, $i\ge1$, the numeral of index n denotes $P_i$, the operation taking its argument to its n-fold composition. The answer for $m\ge2$ is

$$p(n)=(M_m^{[q]}P_{m-1})\,P_{m-2}\cdots P_1\,g\,n.$$

Here and below the final string of P arguments is empty at height two. At height one the answer is $(M_1^{[q]}g)(n)$. To justify the interpretation, let a term realize an integer when it is β-convertible to its numeral, and an operation when it maps every realized input to a realization of the indicated result. Numeral application gives the power law at the bottom, and finite iteration at every higher sort. Applying the literal $L_r$ to realizers gives exactly the iteration rule above. This induction ends at a numeral, proving existence of its full normal form by confluence. There is no need to normalize the higher-order intermediates by themselves.

## The ordinal identity at every type

Define operations $V_{r,\beta}$ at sort $A_r$ for ordinal indices below $\varepsilon_0$, the supremum of the finite towers. Put

$$
V_{r,0}=M_r,\qquad V_{r,\beta+1}=M_{r+1}V_{r,\beta},\qquad
V_{r,\lambda}\cdots x=V_{r,\lambda[x]}\cdots x .
$$

At type zero this is precisely $F_\beta$. Use the fundamental sequences obtained by splitting off one copy of the last power in Cantor normal form,

$$
(\gamma+\omega^{\delta+1})[x]=\gamma+\omega^\delta x,\qquad
(\gamma+\omega^\lambda)[x]=\gamma+\omega^{\lambda[x]}
$$

for a nonzero limit exponent $\lambda$. The following identity is the reason each new argument adds an exponential to the ordinal. Whenever $\alpha=0$ or the last exponent in $\alpha$ is at least $\beta$,

$$ V_{r+1,\beta} V_{r,\alpha}=V_{r,\alpha+\omega^\beta}. $$

For zero this is the successor definition. For a successor exponent, evaluating the left side at x performs x applications at the previous exponent, appending x copies of the previous power. For a limit exponent, evaluating at x replaces that exponent by its fundamental sequence. These are the two displayed rules. The identity can first be proved in the full function spaces without the monotonicity conditions.

To check the conditions, induct on the index simultaneously for every r. Successors use $M_{r+1}$. At a limit $\lambda$, the terms $V_{r,\lambda[t]}$ increase weakly with t. For a successor final exponent these terms are $V_{r+1,\delta}^{[t]} V_{r,\gamma}$ by the identity. For a limit final exponent use the already proved increase along the sequence of that smaller exponent and apply the result to $V_{r,\gamma}$. In each case all indices used in this verification are smaller than $\lambda$. Taking the diagonal therefore preserves strict increase at the numerical level, inflation at higher types and all tail comparisons. All $V_{r,\beta}\ge M_r$. In particular at the final argument $x\ge t$ a limit may be replaced by $\lambda[t]$ for a lower bound. We have used no general pointwise monotonicity in ordinals.

Repeatedly apply the identity to obtain

$$
\Phi_m(x)=(V_{m,1}\,M_{m-1}\cdots M_0)(x)
          =((M_m^{[x]} M_{m-1})\cdots M_0)(x).
$$

These canonical calculations agree on different base tails. Indeed the constant starting operations at both bases send arguments agreeing on the smaller domain to results agreeing there. This property is preserved by iteration and by the last-argument diagonal. Thus a calculation on arguments at least n can use canonical numerical values defined on all arguments at least two.

## Spending one input to repair every seed

For $r\ge2$ we have $M_r P_{r-1}\ge M_{r-1}$. The left side uses $n^x$ copies of its next operand where the right side uses x. Also $g\ge s$.

For $r\ge1$ and any $\beta>0$ we claim

$$
(V_{r,\beta}\,P_{r-1}\cdots P_1\,g)(n)
>
(V_{r,\beta}\,M_{r-1}\cdots M_0)(n-1)
$$

on $n\ge3$. At $r=1$ use $g\ge s$ and strict numerical increase of the canonical result. For larger r, replace any limit index repeatedly by its sequence at $t=n-1$. This only lowers the left side and preserves the right side. The descending indices reach a successor $\delta+1$, since sequences at positive t stay positive. On the left this gives n copies of $V_{r,\delta}$. The first sends $P_{r-1}$ to at least $M_{r-1}$. The remaining t copies on $M_{r-1}$ give $V_{r-1,\omega^\delta t}$ by the identity. The right side performs exactly these t copies on the canonical seed. The new index is positive, so use the same claim one type lower. This proves the assertion. Taking $r=m,\beta=1$ proves the lower estimate at $q=n$.

For $q\ge n^2$ take $n\ge6$. The first application of $M_m$ to $P_{m-1}$ gives at least $M_{m-1}$. Reserve the last application of $M_m$. With $B=M_m^{[q-2]}M_{m-1}$ the result before the remaining seeds is at least $M_m B$. For $m\ge3$,

$$ (M_m B)P_{m-2}\ \ge\ M_{m-1}(B M_{m-2}). $$

Indeed at argument x the left uses at least three copies of B. The first repairs $P_{m-2}$, the second is retained and the third dominates $M_{m-1}$. Repeat the same reasoning down to $M_2 T g$, which dominates $T s$. Thus the answer is at least $(B M_{m-2}\cdots M_0)(n)$. Since $q-2>n$ this strictly exceeds $\Phi_m(n)$. Strict improvement at each extra step follows from the iteration inequality below. For $m=1$ simply use $g>s$ and $q\ge n$.

## Paying for the larger clock at all types

The upper bound is the subtle direction. Here is a uniform version of the [two-call argument](174-third.md). For $m\ge3$ set $i=m-2$. Define $E_0=M_{i+1}$, $W_0=M_m P_{m-1}$, and $E_{j+1}=M_m E_j,\ W_{j+1}=M_m W_j$. Thus $W_0$ uses $n^x$ copies where $E_0$ uses x. We must bound $W_{q-1} P_i$ on all the remaining arguments.

Call an argument at sort r large if it dominates $M_r$. If $B\in A_r$ is large, $r\ge1$, and Y at sort $r-1$ is large, then

$$
 (M_{r+1}B)Y\ \ge\ B(BY)\ \ge\ M_r(BY).
$$

The first inequality uses at least two copies, and $BY\ge Y$ is large again. Repeat downwards. If h is B evaluated on a full list of large arguments through sort zero, then $M_{r+1}B$ evaluated on the same list dominates $M_1 h$, hence $h(h(x))>h(x)$. This also proves the strict improvement used above. In particular every $\Phi_m\ge F_\omega$ and already the second iterate of $M_{m+1}$ on $M_m$, with the remaining canonical arguments, beats two calls of $\Phi_m$ for $x\ge3$.

Use the following relation to compare terms even when their lower and upper arguments differ. At sort zero $f\,R_{0,t}\,g$ means $f\le_t g$. At sort $r>0$, $B\,R_{r,t}\,C$ means $C\ge M_r$ and, for every $u\ge t$ and $X\,R_{r-1,u}\,Y$, we have $BX\,R_{r-1,u}\,CY$. These comparisons persist on smaller tails. Equivalently, given the upper operator bound, test the final numerical inequality at each $x\ge t$ on lists of arguments paired at x. The upper intermediate values are automatically large by inflation. Iterating paired operators preserves the relation. In particular $P_r\,R_{r,n}\,M_r$ since x permits at least n iterations.

**Transfer.** If $B\,R_{i,t}\,C$, then $W_j B\,R_{i,t}\, E_j^{[2]} C$.

At zero fix $x\ge t$ and a paired list of lower and upper arguments. Write h for $E_0 C$ evaluated on the upper list. Since every upper argument is large, $z=h(x)\ge\Phi_i(x)>n^x$ for $n\ge6$. The $n^x$ copies of B in the lower calculation can be replaced by the same number of C copies on the upper side. Increasing that count to z and the final argument to z gives $h(z)$. By the iteration inequality applied to $E_0 C$, this is covered by $E_0^{[2]} C$ on the upper list at x.

For the successor step use the induction hypothesis x times. This pays for the lower x transformations by $2x$ upper ones. At every argument at least x, $E_j^{[x]}C\le_x E_{j+1}C$ since the latter allows at least x repetitions. Apply $E_j$ another x times, preserving that tail inequality, and evaluate on the upper arguments at x. The result is bounded by $E_{j+1}^{[2]}C$. This proves the transfer.

Put $B=E_{q-1}^{[2]}M_i$. Transfer and the comparisons for the P seeds bound the answer by $(B M_{i-1}\cdots M_1 g)(n)$. Write $T=B M_{i-1}\cdots M_1$ with $T=B$ for $i=1$. Then $T s\ge F_\omega\ge g$ on the tail. One more application of $E_{q-1}\ge E_0$ to B supplies, by the iteration inequality down to sort one, at least $M_2 T s\ge T(Ts)\ge T g$. Consequently

$$
 p(n)\le (E_{q-1}^{[3]}M_i\,M_{i-1}\cdots M_0)(n)
       < (E_q M_i\,M_{i-1}\cdots M_0)(n).
$$

The strict step permits n copies instead of three, and each improves the value on large arguments. The right side is the canonical diagonal with q transformations of $M_{m-1}$ by $M_m$. At $q=n$ it is $\Phi_m(n)$. Otherwise $q<\Phi_m(n)$ eventually, so it is below $\Phi_m(\Phi_m(n))$. Height two uses [note 173](173-quadratic.md) directly. At height one the upper bound follows from $M_1^{[q]}g\le F_{q+5}$ on this tail and $q+5<F_\omega(n)$.

The same arguments strictly separate different heights. The lower estimate at height $m+1$ uses $\Phi_{m+1}(n-1)$. At $n-1$ even three transformations of $M_m$ give at least three successive calls of $\Phi_m$, which eventually beat two calls at n. The reference functions are increasing and unbounded, so all these eventual comparisons transfer to running maxima, even without assuming that a finite initial segment is ordered.

## Replay

```sh
python3 omega_ladder.py
python3 omega_ladder.py --height 8
python3 omega_ladder.py --against 3 0001010101010110100000000001010101101111011101101010101010
python3 -m unittest test_omega_ladder test_product_clock
```

[The recognizer](../omega_ladder.py) checks syntax and applies the comparison theorem. [The tests](../test_omega_ladder.py) check both strict and failing cases, literal β reductions through height 16, and 384 combinations of height, factors and seed. They do not execute the giant outputs. The ordinal arguments are hand proofs, separate from the finite checks. No global exclusion of shorter programs for these matching-input targets is claimed.
