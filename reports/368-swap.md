# 368. A swap turns the 61-bit hydra into a weak-head diverger

Swap a and b in the [original](319-phase.md). The cost is unchanged.

~~~text
H g a b y = y g g b a y
P m       = m H m m m m
0001010101011000000000010101010110111101111011011101010101010
~~~

**Theorem.** For every even $t\ge2$ and every $h\ge2$, the term $X_h M M M$ has no weak head normal form, where $M=C_t=\lambda f x.f^{[t]}x$, $X_0=M$, $X_{j+1}=H X_j$. In particular $P C_n$ genuinely diverges on every positive even input. This rules out eventual totality. At zero P gives the identity, at one $C_1$. Odd inputs from three remain open here.

The original 61-bit order normalizes at every input and [exceeds Bachmann–Howard](357-buchholz.md) under our sequences. The two programs differ only by **which of two arguments becomes the iterator**. We use call-by-name head β-reduction, stopping at the first lambda, without η. No step limit is used as evidence for divergence.

## What counts as a loop

A displayed prefix P stands for P with any finite suffix of arguments. We write $P\leadsto Q$ if the computation reaches Q with possibly more arguments before that suffix. Letters in a string are applied from the left. Write $M^k$ in a string for k separate M arguments and $F^{[k]}A$ for iteration on A. Put $u_1=t$, $u_{j+1}=t^{u_j}$. A string of k copies of M at the head is β-equivalent to $C_{u_k}$ by $C_p C_q =_\beta C_{q^p}$ for positive p,q.

We count a particular kind of demanded step. Once only M and $E=X_1$ remain, treat E as a free variable e during all numerical simplification. The only rule that opens it is

$$
             e\,a\,b\,y \longrightarrow y\,M\,M\,b\,a\,y .
$$

This distinction makes the prefix proof valid for weak heads. If an open term is β-convertible to $e\,A_1\ldots A_s$, confluence and head standardization give a finite head reduction to that same neutral head with s arguments, respectively β-equivalent to the displayed ones. Closing e by the actual E follows the same steps until that point. With $s\ge3$ the machine then contracts the three binders of E and reaches a representative of the predicted next open β-class. Every numerical simplification below holds with e **opaque**. Thus a cycle through infinitely many saturated e heads forces infinitely many actual head contractions. Simply having a convertible copy of a term under a binder would not suffice.

## The even ladder

Put $T_i=E^{[i]}E$, $R=u_3$, $N=u_4$ and $L=u_6$. The initial reduction is

$$
 X_2 M M M \to M E E M M M =_\beta T_t M M M .
$$

We prove two prefix rules

$$
\begin{aligned}
 T_i M M M &\leadsto T_{i-2} M M M &&(i\ge4),\\
 T_2 M M M &\leadsto T_L M M M .
\end{aligned}
$$

The first rule counts down by twos. The second restores an even index, independently of the waiting suffix. At input two the restored index is $2^{2^{65536}}$.

### Decrement

Fix $i\ge2$. Write $A=T_{i-2}$ and $F_p=(E A)^{[p]}M$. Then

$$
\begin{aligned}
 T_i M M M &\longrightarrow M^4\,T_{i-1}\,M\,M
                 =_\beta F_N M,\\
 F_p z &\longrightarrow z\,M\,M\,F_{p-1}\,A\,z &&(p>0),\\
 F_p M &\longrightarrow M^3\,F_{p-1}\,A\,M
                 =_\beta (F_{p-1}^{[R]} A)\,M .
\end{aligned}
$$

For $p\ge2$ open all R copies of the second line, outside first. Each exposes its argument at the head. Since $R\ge2$, the first two blocks give

$$
 F_p M \leadsto A\,M\,M\,F_{p-2}\,A\,A\,M\,M\,F_{p-2}\,A\,(F_{p-1} A).
 \tag{1}
$$

For $i\ge4$ and $p>2$, $A M M =_\beta T_{i-3}^{[N]}M$ after one opening of E. This is headed by E with two arguments, since $T_{i-3}=E T_{i-4}$. It takes $F_{p-2}$ as y, so a second opening returns the prefix $F_{p-2} M M$. Repeat. At $p=2$ the prefix in (1) is already $A M M M$ because $F_0=M$. This proves the decrement, using even N.

### Restart

For $i=2$ the letter A is E. In (1) the prefix $E M M F_{p-2}$ opens directly to $F_{p-2} M M M M F_{p-2}$. This again allows the decrement of p. At $p=2$ retain the next block in (1). We have

$$
 E M M M E E M M M \longrightarrow M^6 E E M M M
                  =_\beta T_L M M M .
$$

The cycle is now complete. Every turn forces E at the head. The suffix grows but is never needed to cross the next checkpoint.

## Taller inputs

The following finite reductions also work for odd $t\ge2$. A number in a spine stands for $X_j$ at that index. The head rules are

$$
 0\,a\,b\to a^{[t]}b,\qquad
 i\,a\,b\,y\to y\,(i-1)\,(i-1)\,b\,a\,y\quad(i>0).
$$

For $h\ge4$, write $j=h-1$ and $A=X_j^{[t-1]}X_j$. After two steps the prefix is $j\,A\,0\,0\,0$. After two more it is $(j-1)\,B\,0\,A\,0\,0$ with $B=X_{j-1}^{[t-1]}X_{j-1}$. The fifth exposes $A\,(j-2)\,(j-2)\,0\,B\,A$. As $A=X_j C$, the sixth exposes $(j-2)\,(j-1)\,(j-1)\,(j-2)$.

For $k\ge1$ a prefix $k,(k+1),(k+1),k$ becomes, in three steps,

~~~text
k    (k−1) (k−1) (k+1) (k+1) k
k+1  (k−1) (k−1) (k−1) (k−1) (k+1) (k+1) k
k−1  k     k     (k−1) (k−1) (k−1) (k−1) ...
~~~

When $k=1$ stop at the second line. The prefix is $2\,0\,0\,0$. Starting at $k=h-3$, this takes $3h-4$ steps in all.

For $h=3$, the fifth step above gives $A\,0\,0\,0$ with $A=X_2^{[t-1]}X_2$. A prefix $(X_2 C)\,0\,0\,0$ takes three steps to $C\,0\,0\,0$ by exposing $0\,1\,1\,0\,C\,0\,0$, then $1\,B\,0\,C\,0\,0$. Thus $3t+2$ steps suffice here. The divergence proved at height two transfers to every taller height.

## How long is a proof step?

The loop has a short description but a long execution. Counting demanded E openings only, the path from $T_2 M M M$ back to that prefix costs

$$
 1+\frac N2(R+2)+\left(\frac L2-1\right)
                    \left(\frac N2(R+3)-1\right).
$$

Each passage to (1) costs $1+R$. The restart adds one more opening per passage. An ordinary decrement adds two except on its final passage. Entering $F_N M$ costs one per ladder rung. The formula is for this return path, with no minimality claim. It omits all β-work inside the Church powers.

For an independent check, after numerical compression the net number of new pending arguments is
$\frac N2(5R+2)-9+(\frac L2-1)(\frac N2(5R+2)-4)$.
A nonfinal pair of p steps adds $5R+2$ arguments. The ordinary final passage adds $5R-2$. In the restart the final numerical compression and return to $T_L$ save nine arguments relative to a nonfinal passage.

[The replay](../hydra_swap.py) uses a literal argument stack and a table of numerical prefixes. [The tests](../test_hydra_swap.py) vary R, N and L independently in 125 small instances. With the true $R=16,N=65536$ and only the return index L replaced by 2, the first restart takes 589,825 E openings and adds 2,686,967 arguments. The substitution lets the test recognize the return. The theorem uses the actual L.

~~~sh
python3 -m unittest test_hydra_swap
python3 hydra_swap.py --blc 0001010101011000000000010101010110111101111011011101010101010 --input 2
python3 -c 'from hydra_swap import replay; print(replay(2,2,{3:16,4:65536,6:2}))'
~~~

[369](369-copies.md) extends the ladder to all larger copy counts and isolates the obstruction at 68 bits. [370](370-unit.md) gives a separate exact decision procedure at base one. The new proofs are handwritten, with finite checks.
