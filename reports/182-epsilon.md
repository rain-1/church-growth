# A 117-bit program for the exact ε₀ diagonal

How can a fixed term use one more type of function for every extra unit in its input? One might try to generate the source code of a new iterator, interpret it, and then do the same for every lower level. A much shorter approach is to keep an **unfinished application**. One step inserts another argument into its middle. The very same step saves a finished copy for use later.

## Statement

Take $\tau_0=1$, $\tau_{m+1}=\omega^{\tau_m}$, $\varepsilon_0=\sup_m\tau_m$ and $\varepsilon_0[n]=\tau_n$. Use the fundamental sequences of [note 175](175-towers.md), with $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{[x]}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$. Write

$$E(n)=F_{\varepsilon_0}(n)=F_{\tau_n}(n).$$

There are exactly x iterations at a successor evaluated at x. Even the choice between x and $x+1$ matters here. For *every* $n\ge0$, applying this closed 117-bit program to $C_n=\lambda f x.f^n x$ has full β-normal form **literally $C_{E(n)}$**, without η. Only the operator is charged.

```text
000101010101100000010111000000111100001011110101100110001000011000100000000101011110101101000000001110010111101101010

I     = λz.z
S     = λm f x.f (m f x)
d₁    = λs a y.s y a y
G     = λc d.c (λs a.d (λh.s h a)) (d I)
finish = λd.d I

Exact = λn.n G finish d₁ S n
```

Expand the five abbreviations in place. The underlying idea and G are from [Tromp's E0.lam](https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/E0.lam), which credits 2014melo03 and Bertram Felgenhauer. We change the initial arity, the continuation used at the end and the numerical seed. Those choices calibrate **every** input against our precise fundamental sequence. [Note 183](183-copy.md) gives shorter terms when exact equality is relaxed. [Note 184](184-goodstein.md) derives the same index independently from a tree fold and a Goodstein length.

## Inserting an argument without knowing the arity

Write $d_0=\lambda s y.s\,y\,y$ and $d_{i+1}=\lambda s a.d_i(\lambda h.s\,h\,a)$. Then

$$ d_i\,s\,a_i\cdots a_1\,y=s\,y\,a_i\cdots a_1\,y. $$

The base is immediate. The induction hypothesis supplies the continuation with y first. It returns $s\,y\,a_{i+1}$, leaving the old arguments and a final y still to come. Hence $d_i I$ realizes exactly $L_i=\lambda a_i\ldots a_1 y.y\,a_i\ldots a_1\,y$ for $i\ge1$. The proof is by β contractions under the indicated binders.

For any continuation k the state after n steps, with k left untouched, is

$$ (C_n G k)d_1 = k\,d_{n+1}\,(d_n I)\cdots(d_1 I). $$

This follows by unrolling the first G, more generally starting at any $d_j$. The new operator is passed forward, and the old one is placed on the right of the pending application. Choosing `finish` keeps the last operator too. For example input three gives

$$ L_4\,L_3\,L_2\,L_1\,S\,C_3. $$

No variable in the source directly names level four. That binder structure was made by the input.

## Why this is the exact function

The numerical operation at level zero is successor s, realized by S. For each positive level i, $L_i$ realizes the operation $M_i$ from [note 175](175-towers.md). It takes a function at the preceding type and iterates it x times when the final numerical argument is x. The action at level one is $M_1 f(x)=f^{[x]}(x)$. At higher types the iterated object itself acts on functions.

For clarity, put $M_0=s$, $V_{r,0}=M_r$ and $V_{r,\beta+1}=M_{r+1}V_{r,\beta}$. At a limit choose the branch at the last numerical argument. The ordinal identity of note 175 gives

$$ V_{r+1,\beta} M_r=V_{r,\omega^\beta}. $$

It follows from the two fundamental sequence rules by transfinite induction. In the successor case x repetitions append x copies of the previous power. In the limit case one descends in the exponent. The identity only needs the aligned case with empty initial ordinal here. Since $M_{n+1}M_n=V_{n,1}$, each remaining argument down to $M_0$ exponentiates the subscript once. Therefore

$$
(M_{n+1} M_n\cdots M_0)(n)=V_{0,\tau_n}(n)=E(n).
$$

For $n\ge2$ the realization argument of note 175 works on the common tail from two. Each finite stack consists of total operations on the preceding sort. Applying the realizers ends with β-convertibility to a literal numeral. Confluence gives the claimed full normal form. No comparison at a varying ordinal index is needed to prove equality.

At zero the stack is $L_1 S C_0=C_0 S C_0=C_0$, agreeing with $F_1(0)=0$. At one it is $L_2 L_1 S C_1=C_1 L_1 S C_1=L_1 S C_1=S C_1=C_2$, agreeing with $F_\omega(1)=F_1(1)=2$. In particular the second output is two. A program returning one at one would miss this target despite having the same growth scale.

The index is increasing by numerical increase and the strict improvement in tower height of note 175 on arguments at least two, together with the two boundary values. Thus its running record in unshared output bits is $5E(n)+6$.

## Checking the generated stack

[The recognizer](../epsilon.py) also allows one or more nonempty application trees of the input nested around G. On positive inputs their indices multiply to t, as in [note 173](173-quadratic.md). The same proof gives $F_{\tau_t}(n)$. This equals E for one input leaf and eventually exceeds E for more. At one the count is one. At zero each tree is Z or I. If any tree is Z the combined action is I, yielding zero. Otherwise the combined action is G, yielding $L_2 L_1 S Z=S Z=C_1$. Both possibilities are literal numerals, so every member is strict.

```sh
python3 epsilon.py
python3 -m unittest test_epsilon.Epsilon
```

The tests use an ordinary β reducer with k kept as a rigid variable. This makes the entire generated stack visible before its members can act on one another. For inputs zero through twelve each layer is compared structurally with an independently constructed de Bruijn term. The tests also check the boundary reductions after plugging in the real continuation. They do not attempt to print the enormous answer at input two. The uniform result is a mathematical proof. Global shortest length is open.
