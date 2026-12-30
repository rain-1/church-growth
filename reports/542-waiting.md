# 542. A generator inside a generator

[Lean launch and main theorem](../Church/WaitingLaunch.lean) · [Recursive code](../Church/Waiting.lean) · [Protected path](../Church/WaitingPath.lean) · [Replay](539-replay.txt)

What can a waiting sibling remember? In [533](533-branch.md) one small subtree could construct a first branch when given an operand. Here a subtree can contain a whole list of smaller generators. Each starts only when its own final argument has disappeared. The parent stays available through the entire computation of its children.

## A theorem starting at the literal program

~~~text
P = λm.m (λg a b y.y g g a b y) m m m m
0001010101011000000000010101010110111101111011101101010101010
~~~

Supply the Church numeral $M=C_n$ separately and fully β-normalize without η. Write $s$ for the number of saves of the initial tree and $p(n)=n^{n^s}$ for the output index at positive inputs. Use [the branch convention of 352](352-branches.md), so $F_0(x)=x+1$, a successor iterates the previous row $x$ times from $x$, and a limit uses its branch at $x$.

Commas concatenate lists of summands. A superscript $k$ on a parenthesized summand means $k$ adjacent copies. Define

$$
K_j(b)=D_0(D_j0,b),\qquad W_0(k)=0,\qquad
W_j(k)=(K_j(W_{j-1}(k)))^k \quad(j\ge1).
$$

For instance with two copies and $B_j=D_0D_j0$ we have

$$
W_1(2)=B_1+B_1,\qquad W_2(2)=D_0(D_2 0,B_1,B_1)\cdot 2.
$$

Each copy in the second expression contains both copies in the first. The expressions are legal countable notations. The visible arguments inside a smaller generator start below the new leading index $j$, the leading $D_j0$ has empty argument, and repeats tie in the required order. The induction is `legal` in the launch file.

**Theorem** ([`Church.Waiting.hydra`](../Church/WaitingLaunch.lean)). Take $n\ge5$, $i=n-4$, $m=n^n$, $b=n^m$. For all nonnegative $k,z$ with

$$
k+2\le b,\qquad k+1+z\le b
$$

and every $2\le x\le m$,

$$
\boxed{F_{W_i(k)}^{[n^z]}(x)\le n^s<p(n).}
$$

The same run works for every choice. With $k=2$ one may take $z=b-3$. Even the first call starting at $n$ beats $F_{B_i+2}(n)$, since $B_i+2<W_i(2)$ and the smaller notation has [comparison charge](358-uniform.md) at most four. The extra call budget and all the nested programs come from the original 61 bits.

## What the proof keeps

A tree $j[t_1,\ldots,t_r]$ means $t_r(\cdots(t_1 X_j))$ with $X_0=M$ and $X_{j+1}=H X_j$, where $H$ is the operator in $P$. Denote the leaf 1 by $S$. The [projection lemmas](342-projection.md) let us prune, lower labels and perform budgeted copies called fans. Write $\nu(V)$ for the save count on $V M M M$. A fan at a positive leaf with third operand $V$ can make up to $n^{\nu(V)}$ copies of its residual parent.

The relation `Tape n d A P` says that $P$ encodes a list $d$ by adding children to a protected base $A$. The ready tree has one more $S$ at its end. There are three constructors.

1. An empty list leaves $A$ intact.
2. Append any nonempty ordinary [staircase code](353-stairs.md) for a countable notation.
3. For $1\le j<n$, let $a=j+1$ and $T_j=a[a[a]]$. Put a tape for $b$ on base $T_j$, obtaining $Z$. Append the single child $Z[S]$ to the current prefix to represent $K_j(b)$. The prefix root must be at least $j$.

The third rule uses the same relation recursively. Each base can have unrelated earlier children. The interpretation theorem requires the whole notation to be legal.

### Editing a final generator

At request $2\le x\le\nu(V)$ the operand pays for $x+4$ copies during ordinary descent and $j+x+1$ when a generator starts. For the latter, $j+x+1\le n+x\le n^x$. After descending into the last of $x+4$ siblings, the earlier copies themselves provide enough width to repeat the operation.

* **Limit suffix.** Edit $b$ to $b[x]$. The return produces a spare and a disposable leaf. Fan on the disposable, retaining one ready updated child and reducing two further copies to leaves. This returns the same pair of leaves one level higher.
* **Successor suffix.** If $b=t+1$, remove the unit. This supplies two leaves on the shortened inner tape. Restore the parent with $x$ ready copies and two disposable leaves. The ordinal branch is exactly $x$ summands $K_j(t)$.
* **Empty suffix.** Now $K_j(0)=B_j$. Fan the unused child into $j+x+1$ copies of $T_j$. Fire the last high leaf. Its third operand is the entire prefix with all earlier copies. Keep the original prefix intact and reduce **only the copied base** to a leaf $j$. Repeating inside the copy gives a path of $5(j+x+1)$ nodes of label $j$ below the prefix for the two-copy machine. For the three-copy machine the factor is six. This fits an ordinary staircase for $B_j[x]=D_0 D_{j-1}^{[x]}1$ together with the return leaves. The [path theorem](../Church/WaitingPath.lean) makes no assumption about the earlier children.

These are precisely the recursive cases of `Tape.edit`. For ordinary codes the earlier staircase rules apply. Transfinite induction now gives $\nu(U V)\ge F_d(x)$ for every ready tape $U$ for $d$. The empty list advances the input by at least one save. A successor at the outer list supplies $n^x$ calls, of which $x$ suffice. Use the guaranteed answer as the next request. The limit case is one edit. This proves `realizes` without assuming monotonicity of the rows in their numerical input.

## Constructing the nest

Let $A$ be any parent with root at least $j$. A seed at level $j$ is $a[a[a,a]]$ with $a=j+1$. The following local operation is the key to generating the whole tree under $A$.

1. Fan on the last $a$ to get two children $a[a]$. The first completes $T_j$.
2. For $j>1$ fire the leaf on the second child. Its third operand is $A$. The second child becomes $a[j[j[A]]]$.
3. Lower its root and reduce the copied $A$ to a leaf $j$. Fan on that leaf to make $j[j[j,j]]$, the seed for level $j-1$. The original parent and the completed $T_j$ still surround it.

At $j=1$ the first fan instead makes three copies. Keep one and trim two to $S$. Inductively, after completing a child with two spares, fan on its last spare to get $k+2$ copies. Keep $k$ ready children and trim the final two to spares on the new parent. Thus the same fan bound pays at every level, including when the expanded tree has exponentially many subtrees. See `descend` and `fill`.

The [launch](../Church/Launch.lean) gives the seed for $i$ under a root $i$. Use the final fan for $k+1+z$ copies. Retain $k$ ready children, one list spare and $z$ zeros. If $U$ denotes this ready tape before the zeros, we have projected onto $Z M M M$ with $Z=M^{[z]}U$ and $\nu(Z)\le s$. Applying one more $M$ gives $Z M=_\beta U^{[n^z]}M$ with save count $n^{\nu(Z)}$. Since $\nu(M)=m$, the claimed bound follows.

## Scope and replay

~~~sh
lake build Church.WaitingLaunch
lake env leanchecker Church.WaitingLaunch
bash replay-lean.sh
~~~

Lean checks the β-answer and the non-strict iterate bound together. The final strict exponential and the comparison with $B_i+2$ above are elementary consequences. The [sibling construction](539-siblings.md) and [the new five-constructor bound](544-restart.md) reach larger ordinal indices with a different physical representation. The value here is a general checked rule for nesting generators and returning to a protected prefix. This does not decide the comparison with $F_{B_n}(n)$.
