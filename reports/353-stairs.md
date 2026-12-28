# 353. Two copies can carry a Buchholz context

> **Lean update.** [Report 355](355-lean.md) gives the checked results, proof files and replay commands. The original account follows.

**The third copy is unnecessary for this simulation.** A positive leaf can carry a copy of an arbitrarily long segment of its own computation, including every waiting branch. We first make a mark at each position. We then use a mark two steps ahead to move the copy forward one step. Two decrement links per move suffice.

[Patcail's Lambda Calculus Hydra Proof, part 2](https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/export?format=pdf#page=17) develops context replication for three copies, a fixed branching parameter and a paired-sequence hydra. The last page asks about the two-copy operator. We adapt that idea to both operators, including base two. A staircase makes jumps between indices possible. Spare leaves pay for a branch request that changes between calls. We use [the ordinal terms and cofinal sequences of 352](352-branches.md) directly.

## Claim and machine

~~~text
H2 g a b y = y g g a b y
H3 g a b y = y g g g a b y
~~~

Fix $c=2$ or 3, $n\ge2$, $M=C_n=\lambda f x.f^{[n]}x$, $X_0=M$, $X_{j+1}=H_c X_j$. A tree $j[t_1,\ldots,t_s]$ denotes $t_s(\cdots(t_1 X_j))$. For any such tree V, let $\nu(V)$ be the number of saved outer M applications on $V M M M$. Use full β-normalization without η. Termination and literal numerical output follow from [340](340-paths.md) for two copies and [315](315-hydras.md) for three. In either case the output index is $n^{n^{\nu(V)}}$, and $\nu(M)=n^n$.

For every countable finite-index OT a, for every code P of a defined below, and for all V,

$$
 \boxed{\quad 2\le x\le\nu(V)\quad\Longrightarrow\quad
 \nu(P V)\ \ge\ F^B_a(x).\quad}
$$

The inequality is simultaneous in V. This is what lets us apply another copy of the code with a much larger request.

Follow last children down the tree. Call the root depth zero. Use these moves, all valid under the contextual comparison of [342](342-projection.md) and [316](316-projection.md).

* Trim by lowering labels and deleting subtrees, preserving the root, edges and child order.
* At a positive leaf j at depth at least three, insert c links labelled $j-1$ ending in a copy of its third ancestor with the active child removed. All three original arguments remain. This is a β conversion.
* At such a leaf we may instead remove it and repeat its residual parent as consecutive siblings. We call this a fan. If Y is the residual third ancestor we may keep up to $n^{\nu(Y)}$ copies. For two links this is the one-mark result of 342. For three, lowering to 1 gives $X_1 A B Y=Y M M M A B Y$, so the full number of repetitions before pruning is exactly $n^{n^{\nu(Y)}}$. The larger budget is unnecessary here.

The extra-zero argument in 342 works unchanged for three links, since all newly copied branches can be pruned in the same way. Hence $\nu(Y)\ge n^n$ and $\nu(Y)$ is at least the number of children already present. A fan of four is always possible. A fan of $x+4$ is possible whenever $\nu(Y)\ge x$, since $2^{\max(4,x)}\ge x+4$ for $x\ge2$.

## Staircases

Choose a finite top index R at least as large as every index in a. It can remain fixed throughout all further edits. Write S for the bare label 1. Each raw node in a code has a final child S, called its spare. Other children come first.

* A list is a node labelled 1 whose other children are the codes of its principal summands in order.
* Encode $D_v b$ as a unary path with **five** copies of each label $v+1,v+2,\ldots,R+1$, in that order. The first run may have any length at least five. At its last node place the principal summands of b as children. Every node of the path has the spare described above.
* An alternative code for the unit $D_0 0$ alone is $1[S]$.

For example, suppressing spares, at top 2 the path for $D_0 D_2 0$ reads

~~~text
list   D_0                D_2
 1     11111 22222 33333  33333
                 ^             anchor at the last 2
~~~

The terminal $D_2$ requests a new $D_1$. The last 2 in the enclosing staircase provides its start. The five 3s above the terminal supply the suffix required for a $D_1$. A code with only five copies of the original index would have no such 2 available.

## Down and back

Consider $P V$. The root of P is at depth one. Remove its spare. When descending at a raw node of depth $d\ge2$, fan on its spare at depth $d+1$ to make $x+4$ spent copies, lacking just that spare. Work on the last copy. At $d=2$ the third argument is V. Thereafter the grandparent of the node at d already has at least $x+3$ earlier children. These are the waiting copies of the parent from the preceding fan. This pays for the next one.

On return we arrange for a node to have its spare and a second disposable S. Fan on the disposable to get three ready copies. Keep one intact and trim the other two to S, restoring both leaves at the parent. Delete unused waiting copies. At the top discard the final disposable. This return works all the way up through depth two.

A successor at the list root ends with a unit. Trim it to $1[S]$, fan on S to produce $x+1$ bare ones and lower the last x to zeros. With Q the predecessor list the result is

$$
 (M^{[x]} Q)V=_\beta Q^{[n^x]}V.
$$

For a terminal unit under a principal, descend through the parent, trim that unit to $1[S]$ and fan to obtain two bare ones. This supplies the spare and disposable on the shortened node. Return through the principal. At the very first node of that principal use $x+2$ copies in place of three, keeping x shortened principals and two spares. Its original waiting siblings are still available at the paying ancestor. Continue the ordinary return. This realizes the repeat branch of 352.

## A positive terminal

Suppose the terminal is $D_{u+1}0$. Use $l=u+1$ for the **raw** label of the requested $D_u$ and $p=l+1$ for the terminal's first label. Select the nearest enclosing $D_v$ with $v\le u$. Inside its staircase take the last node of the run labelled l. This is the anchor at depth d. Its parent also has label l. From there to the first node of the terminal the spent path is

~~~text
 f0   f1   f2  ...  fm   p
  l   >l   >l  ...  >l
~~~

Each $f_j$ means a frame $a_j[W_j,\ \cdot\ ]$, with all earlier children $W_j$ preserved. Write $a_0=l$ and $a_{m+1}=p$. Since $R\ge u+1$, the anchor's remaining staircase alone supplies at least five high frames. In particular $m\ge5$. The frames encode precisely the context C of 352, including the suffix needed to turn a copy at l into a complete $D_u$.

Descend through the first and second nodes of the terminal. The former forwards the request and the latter supplies $x+2$ positive children of the first node. Trim the children to S. Remove the temporary waiting copies in this segment, preserving every original summand in the lists $W_j$. The terminal now has form $p[S^{x+2}]$, where the exponent here denotes **siblings**. We use one token for each of x rounds.

### One round

Suppose the terminal has $k+1$ tokens, $k\ge2$. The round will leave the original frames in place, followed by a new run at l and a copy of the context ending in a p with k tokens. The new run has exactly $m(c+2)$ nodes including the copied anchor. Our code permits these longer first runs.

**Mark the path.** Define $K_{m+1}=p[S^k]$ and, working backwards,

$$
 K_j=a_j[W_j,K_{j+1},a_{j+1}].
$$

The last child is a bare mark. Spend the extra token at p in a four-copy fan. Keep the first copy as $K_{m+1}$, the second trimmed to p and the last two trimmed to S. This gives $K_m$ with two extra S children. At each higher frame spend the last S, remove the other extra from the retained copy and repeat the same construction. We reach $K_0$ with two extra S children.

**Move the copy down the path.** For $j=0,\ldots,m-1$ the current working node has the form

$$
 a_j[W_j,K_{j+1},\ (T),\ S,S],
$$

where the parenthesized entry is the bare mark $a_1$ the first time and the stored tree T thereafter. At each iteration perform the following moves.

1. Fan on the last S and keep two siblings. In the first sibling store $K_0$ with one extra S when $j=0$. Otherwise store $l[T,S]$ by lowering $a_j$ and removing the other children. Call the stored tree without that final S **B**. In the second sibling keep only $a_j[W_j,K_{j+1}]$.
2. The active leaf is now the mark $a_{j+2}$ in $K_{j+1}$. Its parent is $a_{j+1}$, its grandparent is the second sibling, and its third ancestor contains the **first sibling**. Expand the mark. Since $a_{j+2}>l$, lower all c new links to l. In the copy of the third ancestor retain just the first sibling and lower the ancestor to l. Its old label is at least l, including on the very first iteration. Delete the original first sibling after it has been copied.
3. At $a_{j+1}$ we now have $W_{j+1}$, the next marked tree $K_{j+2}$, and $c+1$ unary l nodes over B with its extra S. Spend that S and propagate it up the new links. At each stage keep an intact first copy and a second trimmed to S. At the last stage keep two extra S children. The new stored tree is $l^{c+1}[B]$, with the exponent denoting a unary path. Drop $K_{m+1}$ at the last iteration.

This gives the required working form one position farther down. The first iteration adds $c+1$ nodes above $K_0$, whose root itself has label l. Every subsequent iteration adds $c+2$, since B additionally wraps T. After m iterations there are $m(c+2)$ labels l through the root of $K_0$. Remove the marks and extras from its copied path. All $W_j$ remain in both the original and copied contexts. The new innermost terminal has k tokens as required.

**Finish.** Repeat inside the copy x times in total. The final p has two tokens. Spend one, retaining $1[S]$ and two extra S leaves at its parent. Return all the way up by the previous rule, restoring every spare even along the new unary links. The result is a ready list for the branch of 352. In the notation of that report the outer argument is $C[z_x]$ with $z_0=1$, $z_{r+1}=D_u C[z_r]$.

The two-copy version produces $4m$ labels per new first run, while the three-copy version produces $5m$. Both have ample room for the minimum of five. The proof does not erase a link arbitrarily in a raw calculation. It assigns a meaning to the actual longer paths.

## The induction

At zero the list increases $\nu$ by at least one, by the extra-zero lemma. At a limit the construction gives a contextual lower bound by a code of the strictly smaller branch, with the original operand and request. At a successor the first x of the $n^x$ calls suffice. Request x on the first, then the previously guaranteed lower bound at each subsequent call. The actual count always affords the request. Any unused calls only increase it. Transfinite induction on a, simultaneous over all code widths, operands and legal requests, proves the boxed inequality.

## Audit

~~~sh
python3 -m unittest test_buchholz
python3 -O hydra_buchholz.py
~~~

[Compiler](../hydra_buchholz.py) · [Independent replay](../check_buchholz.py) · [Tests](../test_buchholz.py)

The compiler emits only raw steps, trims and fans. A separate checker stores interned applications, decomposes the operator spine and checks every edit and fan budget without importing the compiler. Both take the contextual lemmas as hypotheses. They infer the available budget from the base and the number of waiting children. A semantically sufficient operand with few visible children can therefore be rejected by the implementation. For a finite demonstration at arbitrary x use an operand with x bare zero children as in the tests. Large requests and deep terms are subject to Python memory and recursion limits. The test corpus includes every countable OT through four nodes over indices 0 to 2 in both systems at requests 2 and 5, plus reuse of the enlarged codes and rejection tests. The proof is handwritten. Neither program evaluates the astronomical output or supplies a formal certificate of the transfinite induction.
