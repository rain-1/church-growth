# 438. No two levels of the shift hierarchy are comparable

The type mismatch in [wrapper 14](434-shifts.md) is real. For a natural choice of base, **neither inclusion** between the shift carrier and its endomorphisms holds. The same small counterexamples work for every permutation in the [49-bit pilot](427-composition.md), including 136. In fact all the levels above the shift carrier are pairwise incomparable.

~~~text
14    0100011010000110011000000001111001110011100111010
136   0100011010000110011001100000000111001111001111010
B_w   = λa b c.w[a,b;c]
~~~

Use full β-normalization without η. The word w contains both letters, acting by right-nested application. For example $B_{abbb}\,a\,b\,c=a(b(b(b\,c)))$. In this note write B for any one of these operators. Use $B^{[s]}$ for s iterations of B under composition, quite distinct from the application $B\,B$.

## The base and the probe

Take $T_0=R$, the rigid-headed normalizers of [432](432-semantic.md), and $T_{n+1}=E(T_n)=T_n\to T_n$. Say f admits shift d if $f:T_n\to T_{n+d}$ for all sufficiently large n, $d\ge0$. Let $\Sigma$ be the union over finite d. These are the definitions from 434 with the base specified.

Write $I=\lambda z.z$ and $\kappa u=\lambda z.u$ with z fresh. For every $n\ge1$ put $f_n=\kappa^{[n-1]}I$. Then

$$
 f_n\in T_n,\qquad f_n\notin T_j\quad(0\le j<n).
$$

Indeed I preserves R and is a lambda. Taking a fresh constant function lifts membership by one level, and testing that function on a fresh variable shifts any positive lower membership back down by one. No $f_n$ is rigid.

## An exact minimum shift for all words

**Claim.** $B^{[s]}$ has minimum shift s for every positive s.

Each $T_n$ with $n\ge1$ is a composition monoid. Hence for $f,g\in T_n$, $B f g\in T_n$, proving shift one for B and shift s for its s-fold composition.

Conversely, test $B^{[s]} f_n$ on s separate copies of I and then a fresh variable z. The result is β-convertible to $f_{n-1}$ for $n\ge2$.

To check the probe, let $D(t)=B t$. For any positive h, applying $(D(t))^{[h]}$ to I gives a composition of a positive number of copies of t, in the sense that application to any extra argument gives that power. If w contains a copies of its first letter and b copies of its second, the multiplicity starts at zero and changes by $c\mapsto a+bc$ under one more D(t) application. This is just the word law, with I as the zero power. Use it s times, successively peeling $D^s(f_n)$ down to a positive power of $f_n$. A positive power acting on z gives the constant $f_{n-1}$. These tests always supply the extra argument. They require no η identification.

If a shift $d<s$ worked, choose $n\ge s+2$ above its threshold. After s identities and z the result would lie in $T_{n+d-s-1}$, strictly below $T_{n-1}$. This contradicts the probe. In particular $B^{[s]}$ belongs to no sufficiently high $T_j$, since the same test rules out $T_{n+1}$ for each $n\ge s+2$.

## A counterexample on each side

Write $A_0=\Sigma$ and $A_{j+1}=E(A_j)$. Every $A_j$ contains I and all rigids. All are composition monoids, with shift witnesses adding at level zero.

* B belongs to $\Sigma$. But $B B$ is outside $\Sigma$. Otherwise apply it to $I\in T_n$ for every sufficiently large n. The result on an extra argument acts as $B^{[a]}$, where a counts the first letter. Membership in $T_{n+d}$ for large n depends only on such applications. This contradicts the minimum-shift test above.
* $B B$ belongs to $E(\Sigma)$, since on an argument in $\Sigma$ it produces a composition of B and that argument. Hence $E(\Sigma)$ contains something outside $\Sigma$. Conversely B cannot belong to $E(\Sigma)$, since it fails on B itself.

For any $j\ge1$, the constant $\kappa^{[j]}B$ belongs to $A_j$ but is outside $\Sigma$. Indeed $\kappa^{[l]}B$ is outside every sufficiently high $T_n$ for any fixed $l\ge0$, by l fresh tests reducing to B. Testing $\kappa^{[j]}B$ on I therefore contradicts any proposed finite shift.

In the reverse direction B is outside $A_j$ for every $j\ge1$. The case $j=1$ was proved above. For $j\ge2$ let $g=\kappa^{[j-1]}B\in A_{j-1}$. If $B\in A_j$ then $B g I\in A_{j-2}$. But on any argument $B g I$ acts as a positive power of g, hence as g itself because g is constant. Membership in $A_{j-2}$ is determined by applications, including when $j=2$ by the definition of shift. This would give $g\in A_{j-2}$. Testing on $j-2$ fresh variables leaves $\kappa B\in\Sigma$, a contradiction.

Finally any difference $u\in A_i\setminus A_j$ lifts to $\kappa u\in A_{i+1}\setminus A_{j+1}$. Thus the separation in both directions between level zero and any positive level gives the same separation for every pair of levels.

## What this tells us about 14

At the end of 434 a map with type $\Sigma\to E(\Sigma)$ must be iterated. The universal cast back to $\Sigma$ fails even on the tiny witness $B B$. A stronger typing for the actual map or a more restrictive family of arguments may still work. It gives no divergence proof for either wrapper. It also depends on choosing the rigid base. The [list-indexed method for 136](437-diagonal.md) uses other carriers altogether.

~~~sh
python3 -BO separate49.py
~~~

[The checker](../separate49.py) verifies the seven source identities and tests 52 distinct words of length two through five, with 624 literal β probes. It uses a closure stack to reach a closed lambda subterm known syntactically to be normal. The proof for arbitrary s, n, j and words is handwritten.
