# A loop through arbitrarily delayed copies

The 41-bit rank **221849143**, `01000110100001100000010101011110101101010`, has domain exactly $\{0,1\}$. It returns $C_0$ and $C_1$ on those inputs and **diverges at weak head** on every larger Church input. This proof uses full β-normalization without η for outputs and ordinary call-by-name head reduction without going under a leading lambda for divergence.

Write
$$
D a=a\,a,\quad G_d a b=d\,b\,a\,b\,b,\quad F d=d\,G_d,\quad B=G_{G_F}.
$$

Our program is $D F$. At $M=C_n$, put $A=G_M$. Two direct expansions will be useful.

$$
D F M=G_F B M=F M B M M=M A B M M,
\qquad B a b=a\,G_a\,b\,a\,a\,b\,b .
$$

At zero, $M A B M M=B M M=C_0$ by cancellation of pairs of zeroes. At one, $M M=M$ and $M t=t$ whenever $t$ is an abstraction. In particular $A M M=M$, $B M M=M$, and $M A B M M=A B M M=B M M M M=M$.

Take $n\ge2$ in what follows. Write $T^{[r]}x$ for $r$ applications. A term with a divergent head remains divergent on any extra arguments. We use β identities to establish shape and to propagate known divergence, justified by confluence and standardization. The original infinite computation will require a more careful head argument.

## Endomorphisms through two levels

Let $N$ be the class of terms β-convertible to positive numerals. Write $E$ for maps from $N$ to $N$, and $T$ for maps from $E$ to $E$. In particular $N\subseteq E$ by exponentiation, and $N\subseteq T$ by iteration.

For $e\in E$ the operator $G_e$ maps **both** $E$ and $T$ into $E$. Indeed, given $c\in N$,
$$G_e\,a\,c=e\,c\,a\,c\,c=a^{[q]}c\,c$$
for some $q>0$. If $a\in E$, we iterate on a numeral then apply the resulting numeral to $c$. If $a\in T$, we iterate on $c$ regarded as an element of $E$, then apply the resulting endomorphism to $c$. In particular $G_e\in T$.

Define
$$
Y=B M,\quad W=G_Y,\quad Z=B Y,\quad H(t)=M A t M M.
$$
Here $Z$ is a local name for a term, unrelated to zero. Then
$$Y t=H(t)\,t\,t,\qquad H(t)=_\beta A^{[n]} t\,M\,M.$$

Because $A$ maps $E$ into $E$, $H$ sends $E$ into $N$. Also $H$ sends $T$ into $N$ as $n\ge1$ and the first copy of $A$ brings us down to $E$. Thus $Y\in E$, $W\in T$, and $Y W\in E$. For the last step, $Y W=W^{[q]}W$ for some $q>0$. The first application $W W$ is in $E$ by the two-level property and further applications preserve $E$.

## Why the apparent loop is real

We have $Y Y=_{\beta} C_p Y Y$ with $p>0$, since $Y\in E$. A β-convertible equation alone does not prove a loop.

First $Y$ **forces its argument**. On a fresh variable $z$, ordinary head steps reach $z$ with a stack. To see the head, $A x b=M b x b b$ preserves a $z$ head in $b$, since $n>0$. Also for $s=n^n$,
$$A x M=_{\beta} x^{[s]}M\,M.$$
Thus $A z M$ has head $z$. Inductively $A^{[i+1]}z\,M$ with $i>0$ first applies $A^{[i]} z$ to $M$, giving head $z$, then all remaining copies preserve that head since each is of the form $A x$. This proves the claim for $H(z)$ and $Y z$. Existence of a β reduct headed by the fresh variable implies that ordinary head reduction reaches that variable by standardization. The computation can now be replayed with any argument and any spare stack.

Call $t$ a delayed copy if a finite sequence of outer head contractions exposes the **literal expression** $Y$, possibly with zero contractions. Here $Y$ abbreviates $B M$ with its fixed syntax. We claim every state $Y t$ with $t$ a delayed copy and arbitrary spare arguments takes positive head steps to another such state.

Expand $Y t$ by genuine head steps to $H(t)\,t\,t$. Since $t=_\beta Y$, we have $H(t)=_\beta C_p$. On fresh variables $u,v$ ordinary head reduction of $H(t)\,u\,v$ reaches $u R_{p-1}$, where the residual has normal form $u^{[p-1]}v$. Continuing on each residual separately, $R_j$ reaches $u R_{j-1}$ for $j>0$, and $R_0$ reaches $v$. These head and arity assertions follow by standardization and uniqueness of normal form with rigid variables.

Substitute $u=v=t$ in those traces, writing $S_j$ for the instantiated $R_j$. The real computation reaches $t S_{p-1}$, then $Y S_{p-1}$. For $j>0$, forcing by $Y$ enters $S_j$ with spare arguments, exposing $t S_{j-1}$ and hence $Y S_{j-1}$. Stop at $Y S_0$. Here $S_0$ head-reduces to $t$ and thence to the literal $Y$. This is the required delayed copy. Every stage consumed positive steps and no spare argument was needed. Starting at $Y Y$ proves weak-head divergence.

## Propagating the loop

First $Z c=Y W c\,Y\,Y\,c\,c$ diverges for every $c\in N$. Indeed $Y W c$ is a positive numeral, so it iterates $Y$ on $Y$. The first pair diverges and all further copies force their arguments.

Next $Y G_Z$ diverges. For $c\in N$, $A G_Z c=G_Z^{[q]} c\,c$ with $q>0$. Its outer $G_Z$ calls $Z c$ at the head. Every $A x$ also sends a head-divergent argument to a head-divergent result. Hence every $A^{[i]}G_Z$ with $i\ge1$ maps numerals to divergence, by induction using $A x c=x^{[q]}c\,c$. This proves divergence of $H(G_Z)$ and $Y G_Z$.

Now $Z G_Z=Y W G_Z\,Y\,Y\,G_Z\,G_Z$. As $Y W=W^{[q]}W$, applying to $G_Z$ calls $Y G_Z$ at the head, by $W a b=Y b a b b$. Consequently $B Z$ diverges on **all** arguments. The property is preserved by $B$ because $B x b=x G_x b x x b b$.

Finally $A B M=B^{[n^n]} M\,M$. We have $B M=Y$, $B^{[2]}M=Z$, and every iterate of order at least 3 diverges on every argument. Here $n^n\ge4$. Hence $A B M$ diverges. The strictness of each $A x$ propagates this to $A^{[i]} B M$ for every $i\ge1$, including the program's $i=n$.

## Generality and replay

[loop41.py](../loop41.py) also recognizes $\lambda m.K\,G_L\,B\,V$ with any additional arguments, where $K,L,V$ are independent application trees of $m$ alone. At $m=C_n$ for $n\ge2$, all three are numerals of index at least two. The argument for $Y,Z$ uses $M=V$. In the last paragraph replace $A$ by $G_L$ and $n^n$ by $v^\ell$ for $V=C_v,L=C_\ell$. Strictness and the threshold $v^\ell\ge4$ still hold. The outer $K$ supplies a positive number of copies. The rule also permits $D F V$ with spare arguments. These generalizations assert failure on input 2 without assuming anything about inputs 0 or 1.

Replay `python3 -m unittest -v test_loop41` to check the original, its finite outputs, the general syntax and rejection of malformed clocks. The infinite argument is mathematical and the code checks its source hypotheses.
