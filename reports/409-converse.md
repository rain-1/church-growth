# 409. A sharp word test and the length of the counterexamples

When does a word force divergence **regardless of the strict operand**? The two thresholds from [408](408-aha.md) are exact. Every word they miss has a simple counterexample with an explicit full β-normal form. At the smallest two-letter boundary, the entire computation collapses to the identity.

## Statement

Use $K_x=\lambda z.x$, $R_a=\lambda c.a(K_c)$ and
$H=\lambda a b.a\,b\,(a\,R_a\,b)$, with fresh binders. Let $I=\lambda z.z$. Write $h(x)=H\,x$, $s(x)=\lambda z.x(x z)$, and $[w]=\lambda x.w(x)$ for a word acting from right to left. The empty word represents I. Use β-reduction without η. A closed q is strict here when $q\,z\to^*z\,\vec a$ on a fresh variable z, allowing the empty list.

**Theorem.** For any finite word w the following conditions are equivalent.

1. For **every** strict q, $H\,[w]\,q$ diverges at weak head.
2. $H\,[w]\,I$ diverges at weak head.
3. Either w ends in s and contains at least two h's, or w ends in h and contains at least three h's.

An arbitrary suffix of arguments can also be added universally to condition 1, since weak-head divergence persists under application. The direction $3\Rightarrow1$ is [408](408-aha.md), and $1\Rightarrow2$ uses the identity. The rest of the proof gives the exact answer when 3 fails. The counterexample q is always I, with no suffix. Other choices of q on a failed word are left unrestricted.

Write $K=\lambda x.K_x$. Define $T_0=I$, $T_{k+1}=K_{T_k}$, so $T_k$ literally places I under k unused binders. For $A=2^a$ and $B=2^b$, the full normal form of $H\,[w]\,I$ in the three remaining cases is $T_k$ as follows.

| Word w | Padding k |
|:---|:---|
| $s^a$ | $A$ |
| $s^a h s^b$ | $(2A)^B-2A+1$ |
| $s^a h s^b h$ | $(2A)^{2B}-4A-3AB+3$ |

All indices a and b are nonnegative. The BLC length is $2k+4$. In particular $hh$ gives I, $hsh$ gives $T_9$, and $hhs$ diverges for every strict q.

## Three operations on a padding count

Use $f^{[r]}x$ for r nested calls and $f^r=\lambda x.f^{[r]}x$ for composition. For any term x, $s^a(x)$ acts as $x^A$ when applied to an argument, by repeated doubling. In particular $[s^a]$ acts as Church A on two arguments, including $a=0$. Also

$$
H\,p\,x\to^2 p\,x\,(p\,R_p\,x).
$$

This gives a useful counting rule. If $p\,x\to^*T_j$ with $j\ge1$, then $H\,p\,x\to^*T_{j-1}$. The first constant layer drops the entire feedback computation. Only the positive-padding hypothesis needs to be tracked.

Write $D=H\,I$ and $C_n=\lambda f x.f^{[n]}x$ for positive n. We will use three elementary calculations.

* $D\,T_j\to^*T_{j-1}$ for $j\ge1$, by the counting rule.
* $R_{C_n}\to^*K$ because any positive iteration of $K_x$ on a variable gives x, so $C_n(K_x)\to^*K_x$ under its remaining binder. Consequently $H\,C_n\,x\to^*x^{[n]}(K^{[n]}x)$. In particular $H\,C_n\,I\to^*T_n$, and $H\,C_n\,T_j\to^*T_{j-1}$ for $j\ge1$. For the latter, $C_n\,T_j\to^*T_j$.
* For $d=s^a h s^b$ and $j\ge2$,
  $$
  [d]\,T_j\to^* T_{j-1},\qquad (H\,[d])\,T_j\to^* T_{j-2}.
  $$
  Indeed a square fixes any constant function. The middle h strips a layer by $H(K_x)\to^*s(x)$, since $T_{j-1}$ is still constant. The outer squares then fix that result. The counting rule strips one more layer.

In the following calculations a composition power may have exponent one. All uses are under application, so no η rule is needed.

## No h

For $P=[s^a]$, $P\,I\to^*I$ and $R_P\to^*K$, even for the empty word. Thus

$$
H\,P\,I\to^2 P\,I\,(P\,R_P\,I)\to^*K^{[A]}I\to^*T_A.
$$

Here and below $K^{[A]}I$ means iterating the **operator** K on I, adding A binders.

## One h

Put $P=[s^a h s^b]$. The relay drops the rightmost h and replaces all its trailing squares by one square, giving $R_P\to^*[s^{a+1}]$. Thus $P\,I$ acts as $D^A$. In $P\,R_P$ the b squares first act on $[s^{a+1}]$, giving $[s^{(a+1)B}]$, a numeral of index

$$
n=2^{(a+1)B}=(2A)^B.
$$

Then the h and the outer a squares act. Hence

$$
P\,R_P\,I\to^*(H\,C_n)^{[A]}I\to^*T_{n-A+1}.
$$

The first call creates n layers, and each of the remaining $A-1$ removes one. Finally $P\,I$ removes A more from this result. This gives $T_{n-2A+1}$. The inequality $n\ge2A$ pays for every removal.

## Two h's, ending in h

Put $P=[s^a h s^b h]$. Its relay reduces to $[d]$ for $d=s^a h s^{b+1}$. Set $F=H\,[d]$ and $n=(2A)^{2B}$. By the one-h case and the third elementary calculation,

$$
F\,I\to^*T_{n-2A+1},\qquad F\,T_j\to^*T_{j-2}\quad(j\ge2).
$$

Now $P\,R_P\,I$ acts as A blocks of $H(F^B)$ on I. Each block runs B calls to F and removes one additional layer. There are $AB$ calls in total. The first call creates $n-2A+1$ layers, the other $AB-1$ calls each remove two, and the A blocks remove A more.

The outer $P\,I$ acts as A blocks of $H(D^B)$. Each block removes $B+1$ layers. The final count is therefore

$$
(n-2A+1)-2(AB-1)-A-A(B+1)=n-4A-3AB+3.
$$

To justify every use of the counting rule, all changes after the first creation are subtractions. It suffices that the final balance be nonnegative. We have

$$
n=(2A)^{2B}\ge4A^2\,4^{B-1}\ge4A^2B.
$$

If $A=1$ the final balance is at least $B-1$. If $A\ge2$, use $4A^2B\ge8AB\ge4A+3AB$. This proves all three normal forms and completes the equivalence.

## Replay

Run `python3 -BO aha49_converse.py` from the repository root. The [test](../aha49_converse.py) checks the split on all 1,023 words of length at most nine. Of the 91 predicted counterexamples it independently reduces the 39 with padding at most 10,000. It reads through every leading lambda to the single rigid variable and checks that its index is one with no remaining arguments. The 52 larger cases use the handwritten proof. The 932 words on the divergence side are checked only for agreement of the two ways of expressing the syntactic condition.
