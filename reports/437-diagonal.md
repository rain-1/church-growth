# 437. A diagonal of sixteen million changes of type

**The fifth iterate $x_5$ inside wrapper 136 normalizes.** The key result is an indexed typing of $x_4$. Each application changes the carrier. At the actual height it carries us through all 16,777,216 applications needed for the next proof.

~~~text
0100011010000110011001100000000111001111001111010
(λu.u u) (λx.x (x (x B)))
B a b c = b (a (a c))
~~~

We ask for full β-normalization without η. Call-by-name reaches a lambda by [427](427-composition.md). **The wrapper is open.** The large inner repetition count must be distinguished from the outer iteration number five. Just the base demand $p(N)$ of [431](431-combs.md) leads to $x_{33,554,432}$. There are other demands.

## What the proof must carry

Use [436](436-ladder.md), with even $m\ge4$ and $K=2^m$. Take $D(g)=B\,g$, $C=B^{[m]}$, $X=D(N\circ C)\circ C$, $T=D^{m+1}(X)\circ C$, $Y=D(T)\circ C$. N and $x_0$ are arbitrary rigid heads with normalizable arguments. Set $x_{i+1}=Y x_i$. The source has $m=24$.

Recall the list indices. O is empty and $v::a$ prepends v to a. The relation $s\preceq t$ says that s has at least as many entries as t and every matched entry of s is **above** its partner in t. This order implies $S_s\subseteq S_t$. A judgment $(a,b)$ means $S_a\to S_b$. When $b\preceq a$ the argument can be repeated, and every index t between b and a gives an endomorphism type $E(S_t)$.

For an input y with judgment $(a,b)$ where $b\preceq a$, choose v and put $p=v::a$. Suppose $x_{n-1}^{[K]}$ on a member of $(p,p)$ returns an operator of judgment $(d,w)$. The transport lemma of 436 gives

$$
 x_n y:\big(w::d,\ p::v::b\big).
 \tag{1}
$$

The first component $w::d$ is the domain index. In the proof we check the output is repeatable before using it again. The operator applied K times at one level is the **preceding** operator at the next level down.

The earlier certificate tried to use one intermediate type throughout every K-fold run. Its fourth row would need a finite list containing itself. Here the type at the next step depends on the position in the run.

## The indices that carry the answer

Use the following finite constructors.

$$
\begin{aligned}
 \Delta&=[O,O,O,O,O,O],\\
 V(q)&=[q,\Delta],\\
 Q(q)&=[V(q),q,\Delta],\\
 q_0&=O,\qquad q_{i+1}=Q(q_i),\\
 e_0&=q_1,\qquad e_i=q_i\quad(i>0),\\
 h_0&=V(O),\qquad h_{i+1}=[q_{i+1},V(q_i),e_i,\Delta],\\
 t_i&=[h_i,e_i,\Delta].
\end{aligned}
$$

Three comparisons are useful. First, $\Delta$ is below **every list of length at most six**, since all entries are below O. Second, $h_i\preceq V(q_i)$ by inspecting its first two entries. Third, $e_i\preceq q_i$ with equality away from zero.

**Theorem.** For $0\le i<K$,

$$
 x_4:E(S_{t_i})\longrightarrow E(S_{t_{i+1}}).
 \tag{2}
$$

Consequently $x_4^{[K]}$ maps $E(S_{t_0})$ into $E(S_{t_K})$. In (1) with $n=5$, take $a=b=[e_0,\Delta]$ and $v=h_0$. This gives $p=t_0$, hence

$$
 x_5:E(S_{[e_0,\Delta]})\longrightarrow
           (S_{t_K::t_K}\to S_{t_0::t_0}).
$$

All these types lie between the rigids and the normalizers. This proves full normalization by the fresh-variable test. The changed endpoints supply no further iteration rule by themselves.

## The schedule

There are three indices, each ranging from 0 to $K-1$. Row i is one use of $x_4$. Inside it column j is one of K uses of $x_3$. Inside that, position h is one of K uses of $x_2$. Choose v in (1) by the following rule. Define $\ell=\max(0,i+j+1-K)$.

| Operator | Choice of v |
|---|---|
| $x_4$ | $q_{i+1}$ |
| $x_3$ | $V(q_\ell)$ |
| $x_2$ at $h=K-1$ | $q_\ell$ |
| $x_2$ at $h=K-2$ in column zero | $q_i$ |
| All other $x_2$ | O |

The number $\ell$ starts at zero in every row, stays there for a while, then increases one unit per column to i. Equal positive values lie on diagonals. The exceptional penultimate position in the first column carries information from the preceding row. It is essential for this schedule.

## Innermost run

By the padding argument of 436, $x_1^{[K]}$ takes any endomorphism at a list index to a term of judgment $(O,\Delta)$. Six entries fit since $2K\ge6$. Thus an $x_2$ step takes $(a,b)$ to

$$
 \big([\Delta],\ (v::a)::v::b\big).
$$

It is repeatable provided $\Delta\preceq v::a$. At the start of a row the domain has length three. Going down through $x_4$ and $x_3$ adds one entry each. After any $x_2$ the domain has length one, after $x_3$ it has length two. Hence $v::a$ here has length at most six.

Let Z be the final result index after these K steps. Only its first five entries will be required in comparisons. The final three steps all have incoming domain $[\Delta]$, so each adds $V(v),v$ at the front. With $q=q_\ell$ and $e=q_i$ in column zero, O in other columns, Z begins with

$$
 [V(q),q,V(e),e,V(O),\ldots].
 \tag{3}
$$

In particular $Z\preceq Q(q)$ since $\Delta\preceq V(e)$.

## Across a row

Let $(a,b)$ be the current $x_3$ input and put $r=V(q)::a$. Using the innermost run in (1) gives

$$
 \big([Z,\Delta],\ r::V(q)::b\big).
 \tag{4}
$$

We must prove $Z\preceq r$. The second comparison $\Delta\preceq V(q)$ follows from length.

* In column zero, $q=O$ and $a=q_{i+1}::t_i$. Thus $r=[V(O),q_{i+1},h_i,e_i,\Delta]$. Compare with (3) using $q_{i+1}\preceq O$, $h_i\preceq V(q_i)$, $e_i\preceq q_i$ and $\Delta\preceq V(O)$. This uses the corner choice of $q_i$ in (3).
* In any later column $a=[Z_{\rm prev},\Delta]$. The preceding Z lies below q. This is automatic if $\ell=0$ and follows from (3) with the previous diagonal $\ell-1$ otherwise. Hence $Q(q)\preceq [V(q),Z_{\rm prev},\Delta]=r$.

Thus every step in (4) is repeatable. Moreover in every column after the first we have the two-sided bound $Z\preceq Q(q)\preceq r$.

## Closing the row

Write $Z_*$ for the last Z and $B'$ for the final result index of (4). The last two columns have diagonal numbers i and $\max(0,i-1)$ respectively. Their r's are above $q_{i+1}$ and $e_i$ respectively. For $i=0$ both use diagonal zero and the penultimate lower bound is $q_1$, which explains the exceptional initial value of e. The last two uses of (4) therefore give

$$
 B'\preceq [q_{i+1},V(q_i),e_i,\Delta]=h_{i+1},\qquad
 Z_*\preceq q_{i+1}.
$$

Apply (1) to $x_4$ with input $(t_i,t_i)$ and $p=q_{i+1}::t_i$. The result has judgment

$$
 \big([B',Z_*,\Delta],\ p::p\big).
$$

We claim $p::p\preceq t_{i+1}\preceq[B',Z_*,\Delta]$. The right inequality follows from the last display of bounds and $e_{i+1}=q_{i+1}$. On the left the three comparisons are $h_{i+1}\preceq p$, equality at $q_{i+1}$, and $\Delta\preceq h_i$. The first holds because $h_i\preceq V(q_i)$. This proves (2).

## How much was discovered automatically?

[The program](../diagonal49.py) tries 108 schedules within a supplied template. It varies the diagonal slope, offset, and the two distances from the end of the inner run. At the toy count $K=4$ exactly one passes, the schedule above. This is a test of the index calculus, separate from the requirement $m\ge4$ in the semantic theorem. The form of the indices, allowed schedule family and unbounded proof were supplied by hand.

~~~sh
python3 -BO remaining49.py
python3 -BO ladder49.py
python3 -BO diagonal49.py
python3 -BO test_ladder49.py
~~~

Literal grids at $K=4,5,6,8,16,24$ check every local application, including all intermediate inequalities. Only $K=16$ in that list is the power for an even height at least four. A separate symbolic check uses bounded-length variables to verify the local list comparisons without constructing the large grid. The induction and connection to β-reduction are handwritten, without a Lean claim.

## The next obstruction

Continuing this exact schedule for row $i=K$ would start with $\ell=1$. The second comparison in the first column would require $q_{K+1}\preceq q_1$. The second entries in those lists would then require $O\preceq q_K$, impossible. This is a precise failure of the scheduling rule. Whether a different schedule or a different family of carriers can accept the next round remains open.
