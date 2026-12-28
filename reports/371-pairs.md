# 371. Why pairs of equal letters disappear at the 68-bit frontier

The [68-bit calculation](369-copies.md) reaches a subproblem of enormous size. Even the **number of distinct labels** in its natural description is allowed to be a tower. We can evaluate the shape of the result uniformly. This gives a termination theorem and a precise place where its hypotheses fail.

Use full β-normalization without η and an even base $t\ge2$. Write $M=C_t$ and

$$
 E\,a\,b\,y=y\,M\,M\,M\,b\,a\,y,\qquad
 D_0=M,\quad D_{j+1}=E D_j,\qquad G(Z)=Z M M M .
$$

Write $F^{[k]}X$ for iteration. A word $i_1\ldots i_r$ denotes the **right-associated** term $D_{i_1}(D_{i_2}(\cdots D_{i_r}))$. Prepending a word to V means using V as an extra rightmost operand. Ordinary applications are still left-associated. All equations below are up to β. As in [311](311-words.md), an intermediate word need not itself be normalized.

**Theorem.** For any nonempty application tree U over the letters $D_i$, the term $G(U)$ has a literal Church numeral of positive even index as its β-normal form. For a word U of length at least two, even $U M M$ suffices. For a word made by prepending adjacent equal pairs to M, already $U M$ suffices.

The letters include $E M$, $E(E M)$ and all their successors. The bare E is **not** a letter. This distinction matters for the actual program.

## The new rule of application

Say V is good if $G(V)=C_k$ for a positive even k. For $i>0$ the rule is

$$
          (D_i X)V = (X^{[k]}D_{i-1}) V .
          \tag{1}
$$

The extra seed $D_{i-1}$ distinguishes this from the word action of 311. A single letter prepends itself. A prefix of r zeros on an operator X acts by iterating X exactly $t^r$ times.

Fix an alphabet through m. Write $Q_m$ for the targets V which are good after **any** prefix over this alphabet, including the empty prefix. It is closed under prefixing by definition. It need not be assumed inhabited. Once goodness of all words through m is proved, all those words automatically belong to $Q_m$.

Here is the strengthened induction on m.

1. All words through m are good. Every word W of length at least two has $W M M$ a positive even numeral.
2. On any target in $Q_m$, a word of length at least two acts by prepending a nonempty string of adjacent equal pairs. The letters in the pairs need not be the same across pairs.
3. More precisely, call a word proper if some **nonfinal** letter is positive. For $m\ge1$ a proper word acts this way already on $Q_{m-1}$ and prepends only letters strictly below m.

At $m=0$ all words are positive even numerals. A word with r nonfinal zeros prepends $t^r$ zeros. This establishes the claims at zero. Suppose the claims hold below m. In particular every lower word belongs to $Q_{m-1}$.

## A pair resets the action to zero

In this section all targets are in $Q_{m-1}$. Say that an operator has action j if it prepends a **positive even** number of copies of $D_j$ on every such target. The number can depend on the target. A bare $D_j$ instead prepends exactly one copy.

For $1\le j\le m$ we will use these facts.

* If X has action zero or is M, then $D_j X$ has action $j-1$. Indeed the k iterates in (1) prepend a positive number r of zeros to $D_{j-1}$. All intermediate targets are lower words. The resulting operator acts by $t^r$ copies of $D_{j-1}$.
* If X has action $j-1$ or is $D_{j-1}$, then $D_j X$ has action zero. The k iterates in (1) now give an odd string of at least three copies of $D_{j-1}$, counting the seed.

For completeness the assertion about an odd string follows by induction. At letter zero it is the ordinary power law. Suppose it holds at $j-1$. This proves the second bullet for j. Starting at the single $D_{j-1}$, each successive prefix j therefore gives actions $0,j-1,0,j-1,\ldots$ by the two bullets. In particular $D_j^{[k]}D_{j-1}$ has action $j-1$ for positive even k. By (1) this proves that $D_j D_j$ has action $j-1$ as well. A third j gives action zero and every further pair preserves zero. This proves the odd-string assertion at j, without assuming the result at j during its proof.

Thus every adjacent pair j,j on an operator of action zero, or on M, restores action zero. A pair of zeros does so by the power law, since intermediate zero prefixes stay in $Q_{m-1}$. In particular every nonempty sequence of pairs on M has action zero. It gives a positive even numeral on M. The empty sequence on M does too.

## Why the application algorithm descends

First consider $D_i X$ for $1\le i\le m$, where X either is a single lower letter or acts on $Q_{m-1}$ by nonempty lower pairs. For $V\in Q_{m-1}$ form $Y=X^{[k]}D_{i-1}$ in (1). Every iterate stays a lower word. The final Y is a lower word of length at least two. The induction hypothesis on Y proves the desired lower-pair action on V. With $V=M$ this also gives $(D_i X) M M = Y M M$, an even numeral. In particular we may prepend **any positive number of copies of the top letter m to a single lower letter** by repeating this argument.

Now prove the proper-word assertion by induction on word length.

* If the first letter is zero and the tail is proper, iteration preserves the lower-pair action on $Q_{m-1}$. On M the resulting lower pairs on M act by zeros by the preceding section, proving the two-argument assertion.
* If the first letter is positive and the tail is proper, use the preceding construction with X the tail.
* Otherwise the first letter i is positive and the tail X is r zeros followed by a single letter j. In (1), $Y=D_j^{[t^r k]}D_{i-1}$. For $j<m$ this is a lower word of length at least two. For $j=m$ it is exactly the independently established top-letter case above. Either way Y acts by lower pairs and $Y M M$ is an even numeral.

This handles every proper word. For a nonproper word of length at least two we simply have r positive in the zero-prefix power law. Its action prepends an even number of copies of one letter, possibly m itself. The pair result proves the two-argument assertion. Applying one more M proves goodness for all nonsingletons.

Finally, at a singleton $j>0$, $G(D_j)=(D_{j-1}^{[N]}M) M$ where $N=t\uparrow\uparrow5$ is the index of five left-associated copies of M. This is again a string of pairs on M applied to M. The case $j=0$ is numerical immediately. Since $Q_m\subseteq Q_{m-1}$, all induction claims follow.

An arbitrary tree now reduces to a word by structural induction. Use the largest letter index as m. Both children reduce to words, the right one belongs to $Q_m$, and the left one prepends a finite string. This proves the theorem. A returned numeral is a finite β-normal form, so ordinary normal order finds it.

## What this buys at input two

In [369](369-copies.md) set $a=N-2$, $B=E E$, $W=D_{a+1}$ and $V=W^{[N-1]}M$. We reached

$$
               G(V)\,M\,W\,V\,D_a\,B\,B\,M^3\ldots
$$

The theorem settles $G(V)$, so $G(V) M$ is a numeral of even index k. The prefix before $D_a$ is therefore $W^{[k+N-1]}M$. This is an odd positive number of copies of $D_{a+1}$ on M. The two bullets give action a. Applying it to the lower letter $D_a$ leaves exactly

$$
          (D_a^{[2r]}D_a)\ B\ B\ M^3\ldots,\qquad r\ge1 .
$$

It is tempting to replace the first parenthesis by its action zero. **That step is unsupported.** Its next target B is not good. In fact $G(B)=D_N M$ has only one binder. The theorem explains both a large successful computation and the obstacle to continuing it. It does not settle the 68-bit diagonal.

## Replay and scope

[The finite checker](../test_hydra_swap.py) tests the two action laws for the constant-exponent specializations $k=2,4,6,8,10$ through letter 29 and checks four successive pairs from an eight-letter alphabet. In these tests the action of letter i on a tail of action b has letter $F_i(b)=F_b^{[k]}(i-1)$ for positive i, with $F_0(b)=b$. This is (1) with the same even k at each invocation. The proof allows k to vary at every step. The argument for unbounded alphabets is handwritten. No time bound or ordinal classification is claimed.

~~~sh
python3 -m unittest test_hydra_swap
~~~
