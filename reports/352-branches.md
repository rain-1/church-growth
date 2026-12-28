# 352. A cofinal branch rule for Buchholz terms

> **Lean update.** [Report 355](355-lean.md) gives the checked results, proof files and replay commands. The original account follows.

[351](351-collapse.md) located our previous lower bounds below Bachmann–Howard. The next question is whether the lambda terms can manipulate the collapsing expressions themselves. We will use the two operators

~~~text
H2 g a b y = y g g a b y
H3 g a b y = y g g g a b y
~~~

on positive Church numerals, with full β-normalization without η. [353](353-stairs.md) compiles the rule below into both operators. [354](354-launch.md) gives the programs and output bounds. This note specifies the ordinal side independently of their implementation.

**Result.** With the order and normal forms of [Buchholz (1986), §§1–3](https://epub.ub.uni-muenchen.de/3841/), the following effective sequences are strictly increasing and cofinal at every nonzero countable limit up to and including

$$
 \mathcal B=\psi_0(\Omega_\omega).
$$

They define a specific fast-growing hierarchy. We change the branch in §3, clause 4(ii), of the paper. There Buchholz needs descent and uses one substitution. Here we need cofinality and use a variable number of substitutions. We make no identification of the numerical values of different authors' fast-growing hierarchies.

## The notation

Use $\Omega_0=1$, $\Omega_i=\aleph_i$ for $0<i\le\omega$. The formal zero is the empty list. A principal term is $D_v b$ and a term is a finite list of principals. Its ordinal value on normal forms is the sum of the values of the principals, each $D_v b$ denoting $\psi_v(|b|)$. Order principals first by index v and then by argument. Order lists lexicographically with a proper prefix smaller. Write $1=D_0 0$.

For a threshold j define $G_j$ of a list as the union over its principals. Put

$$
 G_j(D_v b)=
 \begin{cases}
 \varnothing & v<j,\\
 \{b\}\cup G_j(b) & v\ge j .
 \end{cases}
$$

The set OT consists recursively of nonincreasing lists of OT principals. In $D_v b$ require $b\in\mathrm{OT}$ and $G_v(b)<b$, meaning every member is strictly smaller. For example $D_0(D_0(D_1 0))$ fails this test, since its outer argument exposes $D_1 0$ which is larger than that argument. This is why merely writing down nested collapse symbols does not suffice.

We use Buchholz's Lemmas 2.2–2.3. On OT the order agrees with ordinal values, and the segment below a countable OT principal has precisely the corresponding order type. Below $D_0 D_\omega 0$ all indices are finite. Indeed an occurrence of $D_\omega$ inside the argument of a top-level $D_0$ either starts that argument or is in a visible subargument. A later summand of that size forces the first summand to be at least that large. In every case the order or the outer $G_0$ condition forbids it. Conversely every countable finite-index OT is below $D_0D_\omega 0$. Thus

$$
 B_i=D_0D_i0\quad(i\ge1),\qquad \mathcal B[x]=B_x
$$

is strictly increasing and cofinal. Any fixed finite-index countable term lies below $B_i$ once i exceeds all its indices.

## The rules

Use $x\ge2$. Remove the last 1 at a successor. At a limit inspect only the last principal, leaving all earlier summands fixed. Follow last children to the terminal $D_l0$.

* If $l=0$ under a parent $D_v(b+1)$, replace that parent by **x copies** of $D_v b$.
* Otherwise write $l=u+1$. Go up to the nearest $D_v$ with $v\le u$, which exists at a countable root. Write that subterm as $D_v C[D_{u+1}0]$. The context C contains the whole argument, including all waiting summands. All enclosing indices **inside C** are greater than u. Take

$$
 z_0=1,\qquad z_{r+1}=D_u C[z_r],\qquad
 (D_v C[D_{u+1}0])[x]=D_v C[z_x].
$$

Keep the remainder of the term unchanged. For example $B_i[x]=D_0 D_{i-1}^{[x]}1$. At $i=1$ the starting ordinal is $\varepsilon_0$, and the seed convention gives a tower of $x+1$ copies of $\omega$. If the path has intermediate nodes, each round copies the **same context**, including its branches, around the previous result.

Define $F^B_0(x)=x+1$, $F^B_{a+1}(x)=(F^B_a)^{[x]}(x)$ and $F^B_a(x)=F^B_{a[x]}(x)$ at limits. The superscript distinguishes these choices from [345](345-klammer.md).

## Why the rules stay in OT

Here are details of the extension to variable substitution depth. They adapt the argument of Buchholz's Lemmas 3.4–3.6. For a finite set H write $H\preceq K$ if each member of H is bounded weakly by a member of K.

Say $s\triangleleft_z t$ if $s<t$ and for every $s\le d\le t$ and every j,

$$
 G_j(s)\preceq G_j(d)\cup G_j(z)\cup\{0\}.
$$

Use $z=0$ for an ordinary numerical branch. We need three observations about the syntax. They hold before imposing OT on the resulting term.

1. Prefixing both lists by the same list preserves this relation. So does applying the same $D_v$ to both. In the latter case an intermediate list begins with $D_v d'$ where $s\le d'\le t$. At threshold $j\le v$ this exposes $d'$ and its visible subarguments. At higher thresholds there is nothing to check.
2. With $G_v(t)<t$, $G_v(z)<s$ and $s\triangleleft_z t$, we have $G_v(s)<s$. For $s=0$ this is immediate. Otherwise the relation at $d=t$ first gives $G_v(s)<t$. If some exposed argument e is at least s, take one of shortest syntactic length. Then $s\le e<t$ and $G_v(e)<s$ by minimality. Apply the relation at $d=e$ to contradict $e\in G_v(s)$.
3. For an open path $b=C[D_{u+1}0]$ as above and an OT list z with top indices at most u, $C[z]\triangleleft_z b$. This follows at the hole and lifts by observation 1. Substitution preserves OT. At each enclosing $D_j$ with $j>u$, observation 2 applies since $G_j(z)$ is empty. The changed final summand only decreases, so the order of sums is preserved. Substitution is strictly increasing in z by the rightmost position of the hole.

Now put $b_r=C[z_r]$ and $b=C[D_{u+1}0]$. We have $b_0<b$ and $G_v(z_0)<b_0$ since $b_0$ is nonempty. Observation 2 yields $G_v(b_0)<b_0$. Since $u\ge v$, $G_u(b_0)\subseteq G_v(b_0)$ and $z_1$ is OT. Also $z_1>1$ and its index is u. Inductively $b_{r+1}>b_r$, $b_{r+1}<b$ and

$$
 G_v(z_{r+1})=\{b_r\}\cup G_v(b_r)<b_{r+1}.
$$

Thus every $b_r$, $D_v b_r$ and $z_{r+1}$ passes the OT test.

To lift this branch through any further enclosing operators we need $D_v b_x\triangleleft_0 D_v b$. For any intermediate first argument $b_x\le d\le b$ and $j\le v$, observation 3 bounds $G_j(b_x)$ by $G_j(d)$, $G_j(z_x)$ and zero. The latter support is $\{b_{x-1}\}\cup G_j(b_{x-1})$. Bound its first member by d and repeat at the same d down to $G_j(1)\subseteq\{0\}$. This proves the relation since the enclosing principal exposes d. Apply observations 1 and 2 outwards.

The repeat rule satisfies the same relation with parameter zero. Removing a last 1 from an argument is an immediate predecessor step with that relation. Observation 2 makes the shortened principal legal. Between its x copies and the old principal the first argument is either the shortened argument or the original, so the support estimate holds. Again lift outwards. All branches decrease, and at a limit they strictly increase with x.

## Why no interval is missed

For any limit branch just described we show that each OT list strictly below the target lies below some branch. The local comparison includes all OT competitors, even at uncountable inner arguments. At a common prefix of summands this reduces to the changing suffix. Through an enclosing principal $D_j$ it suffices to beat the first competing argument at index j, since a strict win there absorbs every remaining summand. A lower first index already loses. At a repeated successor the first possible competitor is at most the shortened principal, and a finite list cannot exhaust arbitrarily many copies.

For a collapse it suffices to show

$$
 d<b,\quad G_v(d)<b \quad\Longrightarrow\quad
 d<b_r\ \text{for some }r.
$$

This includes every competing $D_v d<D_v b$ in OT. Induct on the syntactic length of d. Compare d with b along the path to the hole. If it loses before the hole it also loses to $b_0$, since the prefix is unchanged. Otherwise it reaches the hole with a residual list smaller than $D_{u+1}0$. The empty list and a leading index below u lose to $z_1$. The only remaining case starts with $D_u e$. All enclosing path labels here are at least v, so $e\in G_v(d)$ and $G_v(e)\subseteq G_v(d)$. Hence $e<b$ and $G_v(e)<b$. By induction $e<b_r$ for some r. The whole competing list now loses to $D_u b_r=z_{r+1}$. This proves cofinality. It is important that the induction is on the size of the **competitor**, irrespective of the size of the branches.

## Reproduction and limits

~~~sh
python3 -m unittest test_buchholz.Arithmetic
~~~

[Term arithmetic](../buchholz.py) · [Tests](../test_buchholz.py)

The tests enumerate every nonempty countable OT of up to six nodes with indices 0 to 2. They check 492 successors, 1,078 repeats and 1,061 collapses at arguments 2 and 3. They also check the diagonal formula through index 20. These are finite checks. The universal claims are the handwritten arguments above. Cofinality alone does not give a comparison at a specific integer with another system of fundamental sequences.
