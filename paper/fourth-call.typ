// An editable working paper. The attached figures are vector PDFs.
// Compile from the repository root with typst compile paper/fourth-call.typ output/pdf/fourth-call.pdf
#let ink = rgb("#162832")
#let accent = rgb("#006864")
#let muted = rgb("#455c68")
#let hair = rgb("#afc3c6")
#let proof = "https://github.com/rain-1/church-growth/blob/801f17c381d5f66a025171dc96781440347a1729/"
#let notes = "https://github.com/rain-1/church-growth/blob/eb13fe418617fbddc26ff401f2466bf7a269e933/reports/"
#let bridge = "OrdinalBridge/Bridge/"
#let code(path, name) = link(proof + path)[#text(fill:accent, font:"DejaVu Sans Mono",size:8.7pt,name)]
#let note(path, name) = link(notes+path)[#text(fill:accent,name)]
#let runlabel(body) = text(size:9pt,weight:"semibold",fill:accent,tracking:0.65pt,body)
#let head(name) = block(above:0pt,below:12pt)[#text(size:20.5pt,weight:"bold",fill:ink,name)]
#let sub(name) = block(above:16pt,below:9pt)[#text(size:14.6pt,weight:"bold",fill:accent,name)]
#let statement(body) = block(width:100%,inset:(left:12pt,top:4.5pt,bottom:4.5pt), stroke:(left:1.55pt+accent),above:12pt,below:12pt)[#set par(justify:false);#body]
#let Fig(file, alt, label, caption) = block(above:10pt,below:10pt)[
  #image("figures/"+file+".pdf",width:100%,alt:alt)
  #v(3pt)
  #set text(size:10pt,fill:muted)
  #set par(justify:false,leading:.48em)
  #text(weight:"bold",fill:accent)[Fig. #label]#h(6pt)#caption
]
#let small(body) = block(above:9pt,below:8pt)[#set text(size:10.15pt, fill:muted);#set par(leading:.5em,justify:false);#body]
#let entry(n,body) = block(above:10pt,below:10pt)[#grid(columns:(22pt,1fr),text(fill:accent,weight:"bold")[#n],body)]
#set document(title:"The fourth call: A verified separation between two binary lambda terms",author:"Church Growth project",date:none)
#set page(paper:"us-letter",margin:(x:79pt,top:68pt,bottom:65pt),
  header:context {if counter(page).get().first()>1 [
    #set text(size:9pt,fill:muted)
    #smallcaps[Church Growth]#h(1fr)#emph[The fourth call]
    #v(-5.4pt)
    #line(length:100%,stroke:.5pt+hair)
  ]},
  footer:context [
    #line(length:100%,stroke:.5pt+hair)
    #v(-5pt)
    #text(size:9pt,fill:muted)[Working paper  ·  December 2026]#h(1fr)#text(size:9.5pt,fill:accent,weight:"bold")[#counter(page).display("1")]
  ])
#set text(font:"Libertinus Serif",size:11.9pt,fill:ink,lang:"en")
#set par(justify:true,leading:.66em,spacing:1.04em)
#set math.equation(numbering:none)
#show math.equation.where(block:true): set block(above:7pt,below:7pt)
#show raw: set text(font:"DejaVu Sans Mono",size:8.7pt,fill:ink)
#show link: set text(fill:accent)
#show heading.where(level:1): it => head(it.body)
#show heading.where(level:2): it => sub(it.body)
#let endproof = box(width:6pt,height:6pt,stroke:.65pt+accent)
#let bbl = $upright("BB")_lambda$



#runlabel[CHURCH GROWTH   /   MATHEMATICAL LOGIC]
#v(13pt)
#text(size:35pt,weight:"bold",fill:ink)[The fourth call]
#v(0pt)
#text(size:18.3pt,fill:accent)[A verified separation between two binary lambda terms]
#v(7pt)
#text(size:11pt,fill:muted)[Church Growth project  ·  December 2026]
#v(7pt)
#line(length:100%,stroke:.7pt+hair)
#v(1pt)
#text(size:11.4pt)[*Abstract.* We give a closed 87-bit lambda term whose full normal form is larger than that of Patcail's 90-bit hydra. If the latter has $N$ bits, the former has more than $2^(f(N))$ bits, where $f$ is a specified fast-growing function at a Buchholz ordinal above Bachmann–Howard. We bound the 90-bit computation by assigning ordinals to trees that can retain logically deleted branches. Inside the 87-bit computation we construct four successive calls to $f$. Three already cover the other output's length. The fourth can use that length as its argument. We formalize the comparison in Lean, from the two literal encodings through the inequality of unshared normal-form lengths.]

== 1. Three fewer bits

In Patcail's 90-bit entry for the lambda calculus Busy Beaver problem [2], a variable occurs three times in a row. Removing one copy saves seven bits. Four of them buy an extra application in the clock. The resulting program starts at height 16 instead of 4, but now has only two copies with which to sustain the computation. Which change matters more?

#statement[*Theorem 1 (output separation).* Let $N_(87)$ and $N_(90)$ be the lengths in binary lambda calculus of the full normal forms of the two terms in §2. Both exist. With $f = F^B_(B_(11))$ as defined in §5,
$ N_(87) > 2^(f(N_(90))) . $
The inequality holds for every choice of complete $beta$-reductions.]

Even without the ordinal notation there is a concrete consequence. Since $f(x) >= 2^x$ for $x >= 3$ and every Church numeral occupies at least six bits, the 87-bit output has more than $2^(2^(N_(90)))$ bits.

Two large lower bounds would leave the question unanswered. Patcail's analysis of the three-copy operator [3] raises the question of what two copies can do. We show how to carry a context with just two copies and how to bound the competing computation from above.

We use two different tree simulations. One constructs a calculation inside a terminating run. The other assigns a decreasing rank to every step. The two meet at a single integer, the number of bits in the other normal form. We fix the fundamental sequences throughout.

#small[*Keywords* #h(4pt) Binary lambda calculus, normal forms, hydra games, fast-growing hierarchies, Lean 4.]

#pagebreak()

= 2. Two closed programs

We use Tromp's binary lambda calculus (BLC) [1]. With de Bruijn indices starting at one, a variable $i$ is $i$ ones followed by a zero. Abstraction is `00` followed by the body. Application is `01` followed by the operator and operand in that order. Applications associate to the left. Write $|t|$ for the resulting bit length and $g^([k])$ for $k$-fold iteration, so $g^([0])(x)=x$.

Set $C_n = lambda f x. f^([n])(x)$ and $M=C_2$. In the following definitions, expand the abbreviations before measuring a source.
$ H_2 &= lambda g a b y. y thin g thin g thin a thin b thin y, \
  H_3 &= lambda g a b y. y thin g thin g thin g thin a thin b thin y, \
  P_(87) &= (lambda m. m thin m thin m thin H_2 thin m thin m thin m thin m) M, \
  P_(90) &= (lambda m. m thin m thin H_3 thin m thin m thin m thin m) M. $
The second program is the 90-bit entry attributed to Patcail in the Busy Beaver table [2]. The same table's 94-bit entry uses the clock of $P_(87)$ with $H_3$. The sources in one-based notation and BLC are reproduced below. Each binary line is one complete program.
#block(width:100%,inset:(y:8pt,x:9pt),fill:rgb("#f0f5f5"))[
#show raw: set text(size:7.75pt)
#set text(font:"DejaVu Sans Mono",size:7.75pt)
#text(fill:accent,weight:"bold")[87] #raw("  (\\111(\\\\\\\\144321)1111)(\\\\2(21))")\
#raw("010001010101010101101010000000000101010101101111011110111011010101010100000011100111010")
#v(2pt)
#text(fill:accent,weight:"bold")[90] #raw("  (\\11(\\\\\\\\1444321)1111)(\\\\2(21))")\
#raw("010001010101010110100000000001010101010110111101111011110111011010101010100000011100111010")
]

== Accounting for the saving

In $H_c$, g is variable 4. Deleting its application saves $5+2=7$ bits. Inside the clock, m is variable 1, so another application costs $2+2=4$ bits. The seed has length 16. The outer application, abstraction and seed together cost 20. The remaining contributions are as follows.

#align(center)[#set text(size:10.6pt)
#table(columns:(auto,auto,auto,auto,auto,auto),stroke:none,align:(left,right,right,right,right,right),inset:(x:8pt,y:4pt),
 table.hline(stroke:.65pt+accent),
 [*Source*],[*Outer*],[*Clock*],[$H_c$],[*Apply $H_c$, then four m's*],[*Total*],
 table.hline(stroke:.5pt+hair),
 [$P_(87)$],[20],[10],[39],[$2+4 dot 4$],[*87*],
 [$P_(90)$],[20],[6],[46],[$2+4 dot 4$],[*90*],
 table.hline(stroke:.65pt+accent))]

== The experiment and its score

Reduce under abstractions to full $beta$-normal form, without $eta$. A Church numeral has two binders and a final occurrence of variable 1. Each of its n applications adds two bits for application and three for variable 2. Hence $|C_n|=5n+6$. Every repeated subtree counts in full.

For this paper #bbl$(k)$ is the maximum normal-form bit length among normalizing closed k-bit programs. A witness supplies a lower bound. Comparing two witnesses establishes neither optimality nor the reduction time of either program.

#pagebreak()

= 3. Reading a program as a tree

For positive a and b, $C_a C_b$ reduces to $C_(b^a)$. Thus $M M$ gives four and $(M M) M$ gives sixteen. For a fixed number of copies $c in {2,3}$ set $X_0=M$ and $X_(i+1)=H_c X_i$. The two programs reduce to instances of
$ L(c,h) = X_h thin M thin M thin M, quad (c,h) in {(2,16),(3,4)}. $
We call h the clock height. A raw tree is an ordered tree with natural number labels. A node $i[t_1,...,t_k]$ stands for $t_k (dots (t_1 X_i))$. In particular, applying U to V appends U as the last child of the *root of V*. The head lies at the leaf reached by following last children.

== Three exact moves

Take the root to have depth zero. Call a tree saturated when all labels at depths zero through two are zero. The initial path, from the root, is $0,0,0,h$. The following moves follow the active path and preserve saturation.

*Positive head.* The leaf $j+1$ has at least three ancestors. Let A, B and Y be the first three operands, each obtained from its ancestor by removing the child towards the leaf. Unfolding the head gives
$ X_(j+1) A B Y arrow.r.twohead Y thin underbrace(X_j dots X_j,c " copies") thin A thin B thin Y. $
Replace only the leaf by c unary links labelled j above a copy of Y. Each earlier child of the third ancestor survives in the original and the copy.

#Fig("expansion","A raw positive head labelled four is replaced by three links labelled three and a copy of the third ancestor with its waiting zero child.",1)[A three-copy step with a waiting zero child. The letters indicate residual operands. Even a single copied operand can contain a large computation.]

*Zero with two or more operands.* Use $M A B arrow.r.twohead A (A B)$. Delete the leaf and place two copies of its residual parent as consecutive siblings at the grandparent.

*Zero with one operand.* Set the outer application $M A$ aside and continue on A. At the final zero root restore all saved applications. Each sends a positive numeral index r to $r^2$. Starting at 2, a completed run with m saves therefore has answer $C_(2^(2^m))$. This count tracks saved applications only. It can be far smaller than the number of $beta$-steps.

For example $L(2,0)=M M M M$ successively gives numerals of indices $4,16,65 thin 536$. Hence $2^(2^m)=65 thin 536$ and $m=4$. This small calculation will supply the initial credit for the 87-bit lower bound.

#pagebreak()

= 4. Why two copies suffice for termination

The two-copy operator has one fewer link than the number of operands it reads. This is precisely where a simple termination proof breaks. A new copy can bring a high label within two edges of a node whose old three-layer maximum was small.

#statement[*Lemma 2 (normalization).* For $c in {2,3}$ and seed $M$, every saturated raw tree has a completed run. Its denotation reduces to the literal Church numeral of §3.]

We summarize the checked simulation and give the local invariant that repairs this failure. The comparison game acts on finite trees. It may delete subtrees, lower labels, contract an only child into a parent of no larger label, or repeat a residual parent after deleting a zero leaf. For a positive leaf it may copy the whole context up to the nearest strictly lower ancestor, decrease the copied head and nest finitely many copies around a zero.

Call a position accessible if all its immediate successors are accessible, taking the least such class. The well-foundedness proof adapts the special replacement induction of Nivasch and Shiboli [5]. At a leaf with no lower ancestor, temporarily allow replacement by an accessible tree with a smaller root. The permission is stratified by the root bound. When attaching a child to an enclosing node, the difficult case is a copy that first finds its lower ancestor at that node. Within the child, replace the leaf by zero. The attachment induction now constructs an accessible one-block replacement for the same special position. Repeating the construction gives any finite nesting. The ordinary rules inherit accessibility. Crucially, a special replacement must be checked against the entire ancestor path.

== A local repair for a buried branch

For two copies give a raw node with label i three reserves $s=(s_0,s_1,s_2)$. At every node and edge from parent p to child s require
$ 10i <= s_0 <= s_2 <= s_1 <= s_0+3, \
 s_1 <= p_0+3, quad p_1 <= s_0+4, quad p_2 <= s_1+1, quad p_0 <= s_2+1. $
If h bounds the labels, start all three coordinates at $10h$. A node is simulated by a guard and an inner game node. The guard is at least the inner label, which is at least $(h+1)s_0$. The guard must also cover the inherited charge $max(0,(h+1)p_0+i-h)$ for a positive child.

The crucial operation resets the copied root w to $(w_0,w_0,w_0)$. Every old child still fits. The first and fourth edge inequalities are unchanged and the two middle ones weaken. The inherited charge depends only on the preserved coordinate. This one observation covers a copied subtree of arbitrary depth.

The new links need their own reserves. Appendix A gives the formulas and the check against the game. Each simulated raw move takes at least one game move. Saturation prevents a stuck head. For three copies the simpler paint simulation of §8 suffices. Together with the readout in §3 this proves the lemma. #endproof

#pagebreak()

= 5. Fixing a numerical hierarchy

Two hierarchies with the same ordinal labels can disagree on a particular small argument. We specify the branch rule because the lower bound starts at four. We use finite-index notation in the style of Buchholz [4], with a modified substitution rule.

== Terms and their support

Zero is the empty list. A principal has the form $D_i a$ for a natural index i and a list a. Compare principals by index first and then by their arguments. Compare lists lexicographically with a proper prefix smaller. Write $1=D_0 0$. The support $G_j$ of a list is the union of the supports of its summands, with
$ G_j (D_i a) = cases(emptyset & "if " i<j, {a} union G_(j)(a) & "if " i>=j). $
A list is legal when it is nonincreasing, all arguments are legal, and every $D_i a$ in it satisfies $e<a$ for all $e in G_(i)(a)$. Use the countable segment below $D_1 0$. The checked well-order permits recursion on these terms.

Put $B_i=D_0 D_i 0$ for $i>=1$. The ordinal interpretation uses $Omega_0=1$ and the initial ordinals $Omega_i$ of $aleph_i$ at positive indices through $omega$. Interpret lists by ordinal sums and $D_i a$ by $psi_(i)(|a|)$, where $|a|$ here denotes the ordinal of a. To define $psi_(i)(alpha)$, start with all ordinals below $Omega_i$. Close under addition and under $xi mapsto psi_(j)(xi)$ for generated $xi<alpha$ and $j<=omega$. Take the least ordinal omitted. Then
$ "BH" = B_2 < B_(11) = psi_0 (epsilon_(Omega_10 + 1)) < B_12 < psi_0 (Omega_omega). $
Here BH denotes the Buchholz address $psi_0(epsilon_(Omega_1+1))$ for Bachmann–Howard. The ordinal labels place the result in context. The numerical proof works directly on finite notation.

== The branch at a limit

For $x>=2$ follow the last summand down its last arguments. Leave all earlier summands fixed. If the terminal is 1 under a parent $D_(v)(b+1)$, replace that parent by x copies of $D_v b$. Otherwise the terminal is $D_(u+1)0$. Find the nearest enclosing $D_v$ with $v<=u$, and write this portion as $D_v C[D_(u+1)0]$. Keep all waiting summands in C. Put
$ z_0=1, quad z_(r+1)=D_u C[z_r], quad (D_v C[D_(u+1)0])[x] = D_v C[z_x]. $
Here C denotes a context with one hole. For example $B_(i)[x]=D_0 D_(i-1)^([x]) 1$. The number of substitutions varies with x, a change to the collapse branch in [4, §3]. These branches are legal, strictly below their parent, and increasing and cofinal as x grows.

Write $F_a$ for $F^B_a$ in this convention, and $f = F_(B_(11))$ throughout.
$ F_0(x)=x+1, quad F_(a+1)(x)=F_a^([x])(x), quad F_(a)(x)=F_(a[x])(x) " at a limit." $
The rule at a limit, together with the other two clauses, fixes every numerical value used here. Section 12 links the formal construction and order interpretation.

#pagebreak()

= 6. Programming a lower bound

Let $nu(V)$ count saves on $V M M M$. Then $nu(M)=4$. Write $U succ.eq V$ when $nu$ for U is at least that for V in every one-hole application context. If two raw denotations are $beta$-convertible, their observations agree by confluence, since $m mapsto 2^(2^m)$ is injective. Lowering labels or deleting whole branches can only decrease it. Indeed, follow the larger trace. For an unmatched active leaf, keep a matching copy if a repetition occurs. Matched zeros move together. Matched positives copy ordered residuals. A positive matched to zero expands on the larger side alone and still covers zero.

== Repetition paid for by a third argument

Inserting a zero leaf adds at least one save. Follow the old trace with the leaf marked. Whenever it is copied retain just one mark. When active, the mark makes two copies of its residual parent. Keep one intact and trim the other to a zero one level higher. Eventually this extra zero scores at depth one. Thus $nu(T V)>=nu(V)+1$ for every T, and $nu(Y)>=4+w$ when Y has w children at its root.

Now replay $Y M M M$ with its root M replaced by A. Whenever a positive head copies the root, prune A back to M *in the copy*, keeping the appended children. Each save leaves an outer M around the result. Hence $Y M M A succ.eq M^([nu(Y)]) A$. Lower a positive head to 1 in the two-copy machine and apply this fact to get
$ X_1 A B Y arrow.r.twohead Y M M A B Y succ.eq (A^([2^(nu(Y))]) B) Y. $
We call this a *fan*. It replaces the residual parent A by as many consecutive siblings as requested up to the displayed exponent. Even the smallest payment gives sixteen.

== Encoding a row

Fix a top index R. A list has root 1 and children encoding its summands in order. Encode $D_v b$ by a path of five nodes at each label $v+1,...,R+1$, ending with the summands of b as children. The first run of each path may be longer. Give every list and path node a final spare child $S$, a bare 1. A unit may also be coded as $1[S]$.

#statement[*Lemma 3 (realization).* For a legal countable a and any such code P, for every raw V,
$ 2 <= x <= nu(V) quad ==> quad F_(a)(x) <= nu(P V). $]

Induct on a. Zero adds a save. At a successor, trim the last unit and fan on its spare. Keep one 1 as the predecessor list's spare and x zeros. For predecessor code Q this gives $(M^([x]) Q)V =_(beta) Q^([2^x]) V$. Prune to x iterations. Each row advances its argument by at least one, so at each call we can use the preceding lower bound as the next request. At a limit the construction in Appendix B gives a code for $a[x]$ with the same V. Apply induction there. #endproof

#pagebreak()

= 7. Fitting four calls into 87 bits

We now build the code for $B_(11)$ inside the actual two-copy calculation. In the following argument we may always keep a smaller tree in the order of §6. This is a proof about a completed run, independent of how we would implement a normalizer.

== Building height from width

Start with $L(2,16)$. Expand at depths three, four and five, discarding the copied ancestor on the first two occasions. The path starting at depth three reads
$ 15, quad 14, quad 13, quad 13, quad 0. $
The zero gives two children of label 13 at depth six. Fan at the last of these to duplicate its parent with the first child still attached. Trim the second copy to a bare 1. Fanning on this 1 at depth five now repeats a three-node path rooted at depth four. The paying operand is M. Of the sixteen available copies, keep fourteen. Lower the top to obtain
$ 12[underbrace(U thin dots U,14 " branches")] , quad U=13[13[13]]. $

Expand the last leaf. Its third ancestor is precisely the 12 with the other thirteen branches waiting. Keep those branches in the copy and discard them in the original. Lower the two surviving 13s to 12. Together with two new links this puts the copied root five edges below the old root. Continue inside the copy. We obtain $1+5 dot 14=71$ consecutive labels at least 12.

#Fig("ladder","Of 71 available nodes, one is for a list root, sixty for the outer staircase, five for the inner staircase and two for the return. Three are unused.",2)[A code for $D_0 D_(11) 0$ at top index 11. The outer principal must pass through all twelve levels. The inner one needs just the last level.]

== Restoring the spares

Use two end nodes as $1[S]$. Fan on S and propagate two spares back up the path as in Appendix B. At the list root retain the full child, the spare and two extra zeros. With P the ready code for $B_(11)$ this leaves $Z=M(M P)$ and the original three observing arguments. The two extra zeros give $Z M =_(beta) P^([4]) M$. For the original k saves,
$ nu(P^([4]) M) <= 2^k, quad p = 2^(2^k). $
Indeed $nu(Z)<=k$ and $nu(Z M)=2^(nu(Z))$ by the numeral readout. Lemma 3 already gives $nu(P^([3]) M)>=f^([3])(4)$. Leave the last argument undecided until §11.

#pagebreak()

= 8. Two views of one calculation

For the three-copy upper bound paint each node with the largest label at distance zero, one or two downwards. Saturation keeps the root zero. The initial path for $P_(90)$ becomes $0,4,4,4$. A painted step has one distinguished action followed by edits. These may delete branches, lower labels or contract $i[r[F]]$ to $i[F]$ for $i<=r$.

A save deletes the leaf. A deeper zero repeats the residual parent twice. For a positive leaf $j+1$, the two nearest ancestors have paint at least $j+1$. The nearest ancestor of paint at most j, called the anchor, lies at distance $3+s$. Copy from this anchor with $1+max(0,3-s)$ nested blocks. The s intervening ancestors beyond the first two supply up to three of the needed high links. Each missing link costs one extra block. Prune side branches on the excess path and contract excess high nodes. The last block supplies the residual third ancestor. This is the quantitative simulation in #code(bridge+"Logical.lean","Logical").

== Why keep branches that are already gone?

A contraction can change the next anchor. We rank a *physical* tree which can still contain the contracted nodes, and execute edits on a *logical* tree. Both representations below permit skipped children and require physical paint at least the represented paint.

A *core* representation fixes the root to which the next child must attach. A *full* one also permits an extra ancestor, called a spacer, around another full representation if its paint covers the logical root. To represent an application, use a full operator and a core operand. This last distinction makes appending children well defined.

#Fig("spacers","The logical copy stops at one. Its physical counterpart goes up to zero, keeping waiting branches and an extra node.",3)[One block. The physical parent 3 is too high to anchor a copy at 1. Reaching the zero brings a waiting branch W into the copy. A spacer absorbs the extra level.]

Edits preserve representation without physical motion. For a copy, each extra physical frame up to the eligible ancestor can be retained as a spacer, as in Fig. 3. For a zero, repeat through each spacer, retaining one copy and trimming a second to the next zero. Prune skipped branches when they obstruct the move. Every distinguished action forces a nonempty physical path. If S counts physical nodes, a copy adds at most four blocks of at most S nodes each. The zero construction keeps at most two final copies. Thus at successive raw boundaries $S'<=5S$.

#pagebreak()

= 9. A rank that survives copying

Use paints below 10. For a forest L let $R(L)$ sort its child values into a decreasing list, retaining duplicates. Let $M_(r)(L)$ be the maximum of zero and all arguments A visible along paths in L with every paint at least r. For $t=i[L]$ define
$ A(t) = M_(i)(L) + D_10 R(L), quad V(t) = D_i A(t). $
Addition drops the suffix of smaller principals before appending the new principal. Write $W_(r)(t)=M_(r)([t])$. In particular $W_(r)(t)=0$ for $i<r$, and otherwise $W_(r)(t)=max(A(t),M_(r)(L))$.

The fresh index 10 makes $R(L)<D_10 0$ and $G_10(R(L))=emptyset$. By induction, every dependency in $G_(i)(A(t))$ is below $D_10 0$ or bounded by $M_(i)(L)$. Indeed the visible prefix comes from a descendant reached through paints at least i, and sorting preserves the dependencies of each child. Both bounds are strictly below $A(t)$. Thus V is legal. The arguments stay below $D_11 0$, so at a zero root $B_1<=V(t)<B_(11)$.

For example a leaf of paint j has argument $D_10 0$ at every j. A zero root with just this child has argument $D_10 0+D_10 (D_j D_10 0)=D_10 (D_j D_10 0)$. The final addition absorbs the old prefix. A larger visible prefix could survive, which is why we must track it.

== Nested copies

We prove strict decrease of V together with weak decrease of every W. Deletion and lowering an active leaf satisfy both. At a zero repeat the residual parent has lost a child. In a sorted list replacing one principal by any finite number of strictly smaller ones decreases the list, and duplicating a maximum cannot raise it.

For nested copies we need the following rule of ordinal addition.
$ a<b, quad s<t+D_10 b quad ==> quad s+D_10 a<t+D_10 b. $
Every summand on the right is at least $D_10 b$. Appending the smaller principal either preserves a first strict difference or supplies one after a common prefix.

Let i be the anchor paint, $i<=j$, and C the old forest there with a hole at the active leaf $j+1$. Write $L_* = C[j+1]$, $A_* = A(i[L_*])$. For a zero leaf $z_0$ set
$ L_s=C[z_s], quad z_(s+1)=j[L_s]. $
The replacement starts lower. Above threshold j it is invisible. Induction up the path, where all intervening paints exceed j, gives
$ R(L_s)<R(L_*), quad M_(r)(L_s)<=max(M_(r)(L_*),W_(r)(z_s)). $
Induct on s. Initially $A(z_0)=D_10 0<A_*$. If $W_(i)(z_s)<A_*$ then $M_(j)(L_s)<=M_(i)(L_s)<A_*$. The addition rule gives $A(z_(s+1))<A_*$ and hence $W_(i)(z_(s+1))<A_*$. The same rule with prefix $M_(i)(L_s)$ strictly lowers the anchor argument. For every $r<=i$, the second inequality also bounds all new visible arguments by the old maximum *including the anchor*, by induction on s. Higher thresholds see no anchor. Both conclusions therefore propagate to the root. #endproof

#pagebreak()

= 10. How long can the descent last?

Induct backwards over the raw run with the claim quantified over *every* physical representation of the current logical tree with paint below 10 and root zero. This lets the next step start with all the spacers inherited from earlier steps. Sections 8 and 9 give one strict rank drop per raw move. In particular m saves require a chain of length $ell >= m$ starting at some $B_1<=a<B_(11)$, with initial mass four for $P_(90)$.

== The cost of comparing a smaller index

Write $D_i b :: t$ for a principal followed by a tail. Define depth d and cost c by
$ d(0)&=0, quad & d(D_i b :: t)&=1+max(d(b),d(t)), \
  c(0)&=1, quad & c(D_i b :: t)&=max(d(b),c(b),1+c(t)). $
For a limit a and legal $b<a$, $c(b)<=x$ suffices for $b<a[x]$. At a repeat branch each matching summand consumes one copy. At a collapse, either the comparison is already strict outside the hole or the next comparison is with a visible proper subterm of the competitor. Legality keeps this subterm below the old body, and depth falls at each substitution. Induction on a now gives the comparison we need, including at a successor by iteration,
$ b<a, quad x>=max(2,c(b)) quad ==> quad F_(b)(x)<F_(a)(x). $

For instance $omega=D_0 1$ has $omega[4]=4$. The smaller index 5 wins at input four, since $F_(omega)(4)=F_4(4)<F_5(4)$. Here $c(5)=6$. The cost condition rules out inferring $F_5(4)<F_(omega)(4)$ from $5<omega$ alone.

For mass S put $t=S-1$. The visible maximum has list length at most t and depth at most $2t^2$ since it comes from a proper descendant. Inserting the children into R gives depth at most $t+2t^2$. Appending the fresh principal below at most t retained summands gives $d(A)<=2S^2$. This simultaneous induction gives $c(V)<=2S^2+2$ since $c<=d+1$.

== Paying for the answer

For $u>=256$ with $2S^2+4<=u$ we claim $u+ell < F_a^([3])(u)$. Indeed $F_(a)(v)>=2^v>=v^2$ for $v>=4$, by comparison with the finite row $F_2(v)=v dot 2^v$. The empty chain is immediate. At a step to b put $y=F_(a)(F_(a)(u))>=u^4$. This covers $2(5S)^2+4$ and $c(b)+1$. By induction on the tail, using $c(b+1)<=c(b)+1$,
$ u+ell <= y+ell-1 < F_b^([3])(y) <= F_(b+1)(y) <= F_(a)(y). $

Set $x=f(f(4))>=2^16$ and $T(z)=2^z$. Each further exponential costs at most two iterations since $T(v)< F_(a)(F_(a)(v))$. For $q=T^([2])(m)$ we have $q+3<=T^([2])(q)$ and $5q+6<=2^(q+3)$. Thus five exponentials cover the entire bit length. This uses $3+2 dot 5=13$ iterations. Since $13<=x$ and $c(a)+1<=x$ we obtain
$ N_(90) <= T^([5])(m) < F_a^([13])(x) <= F_(a+1)(x) <= f(x) = f^([3])(4). $

#pagebreak()

= 11. The fourth call

Let $C_p$ and $C_q$ be the two normal forms. The point of the construction is that the lower bound in §7 and the upper bound in §10 refer to the same numerical function at the same arguments. We can put their conclusions side by side.
$ N_(90)=5q+6 quad < quad f^([3])(4) quad <= quad nu(P^([3]) M). $

#statement[*Theorem 4 (prefix bound).* The output index of the 87-bit term satisfies
$ forall z in {2,...,N_(90)}, quad 2^(f(z)) <= p. $]

*Proof.* Take any such z. In Lemma 3 choose $V=P^([3]) M$ and request z. The display above pays for the request. The fourth copy of the code therefore gives
$ f(z) <= nu(P V) = nu(P^([4]) M) <= 2^k, $
where k is the number of saves in the two-copy run. Exponentiate once to get the claim since $p=2^(2^k)$. Take $z=N_(90)$ and use $N_(87)=5p+6>p$. Confluence makes every reachable full normal form of each program equal to the one exhibited, completing the proof of Theorem 1. #endproof

Had we simply requested $f^([3])(4)$ on the fourth call, we would have obtained $2^(f^([4])(4))<=p$. Concluding the prefix bound from that inequality would require a comparison between values of f at different inputs. The proof above never needs one. The choice of request is made by the mathematician. Both closed terms run in isolation.

Taking the full request gives a useful independent statement about the maximum at this exact length. With the convention of §2,
$ upright("BB")_lambda (87) >= N_(87) >= 5 dot 2^(f^([4])(4)) + 6. $
This follows from one closed witness. We did not enumerate the other sources at this length.

== A whole family of comparisons

The proof of §10 used only the initial paint ceiling and the mass budget. Consequently Theorem 4 still holds with $N_(90)$ replaced by the normal-form length of *any* saturated three-copy tree with seed two, labels at most nine and mass S satisfying
$ 2S^2+4<=f^([2])(4). $
For example, every such tree through 181 nodes qualifies, regardless of branching, since $2 dot 181^2+4=65 thin 526<=65 thin 536$. Mass counts raw nodes before normalization.

This includes every term reducing to $L(3,h)$ through height ten. Height zero is immediate. For positive h perform the first expansion before painting. It saves nothing and leaves seven nodes with maximum label $h-1$. The 94-bit clock has height sixteen and falls outside this comparison. Its separate lower bound at $B_12$ does not settle the order of the two actual outputs.

#pagebreak()

= 12. Formal verification and reproduction

The mathematical argument above condenses the formal proofs [6]. For review, begin with the statements in #code(bridge+"Ranking.lean#L78-L89","review87vs90") and #code(bridge+"Gap.lean#L76-L91","gap90, gap_bits"). The first checks both bitstrings, closure, the budgets, reductions to normal numerals and the strict comparison. The others quantify over affordable requests and over arbitrary reachable normal endpoints. The former premise #code(bridge+"Review.lean","Rank90") is proved by #code(bridge+"Ranking.lean#L58-L63","rank90").

== Where to check each step

#block[
#set text(size:10.85pt)
#table(columns:(98pt,1fr),stroke:none,inset:(x:3pt,y:5.3pt),
table.hline(stroke:.65pt+accent),
[Sources and runs],[#code("Church/Records.lean","Records") · #code("Church/Beta.lean","Beta") · #code("Church/Evaluation.lean","Evaluation") · #code(bridge+"Confluence.lean","Confluence")],
[Termination],[#code("Church/GameWF.lean","GameWF") · #code("Church/Two.lean","Two") · #code("Church/Three.lean","Three") · #code("Church/PairMove.lean","PairMove")],
[Ordinal system],[#code("Church/WellFounded.lean","WellFounded") · #code(bridge+"Exact.lean","Exact") · #code(bridge+"Endpoint.lean","Endpoint") · #code(bridge+"Beyond.lean","Beyond")],
[Lower bound],[#code("Church/Fan.lean","Fan") · #code("Church/Carry.lean","Carry") · #code("Church/Finite.lean","Finite") · #code("Church/Launch.lean","Launch") · #code("Church/Bounds.lean","Bounds")],
[Upper simulation],[#code(bridge+"Logical.lean","Logical") · #code(bridge+"Spacer.lean","Spacer") · #code(bridge+"Legal.lean","Legal") · #code(bridge+"Descent.lean","Descent") · #code(bridge+"Ranking.lean","Ranking")],
[Size and gap],[#code(bridge+"Uniform.lean","Uniform") · #code(bridge+"Dominance.lean","Dominance") · #code(bridge+"Control.lean","Control") · #code(bridge+"Gap.lean","Gap") · #code(bridge+"ForestBound.lean","ForestBound")],
table.hline(stroke:.65pt+accent))]

The core requires Lean 4.37.1. The ordinal project uses its pinned Mathlib dependencies. With Elan, Git and Python 3 installed, run the following in a fresh directory. The optional replay scripts additionally require #link("https://github.com/ammkrn/nanoda_lib")[Nanoda] 0.4.31 as `nanoda_bin` on the path.

#block(width:100%,fill:rgb("#f0f5f5"),inset:10pt)[
#set par(leading:.43em)
```sh
git clone https://github.com/rain-1/church-growth.git
cd church-growth
git checkout --detach 801f17c381d5f66a025171dc96781440347a1729
python3 -BO cg_independent87.py .
lake build
lake env lean Audit.lean
lake env leanchecker Church
cd OrdinalBridge
lake build
lake env lean Audit.lean
lake env leanchecker Bridge
```
]

From the repository root, `bash replay-lean.sh` and `bash OrdinalBridge/replay.sh` repeat the Lean checks and export the selected theorems to Nanoda. Our #note("audit87/README.md","replay record") documents fresh project builds with cached dependencies. Nanoda checked 4,412 and 11,729 declarations respectively, including overlapping dependencies. The #note("audit87/comparison.txt#L223-L293","comparison transcript") records only `propext`, `Classical.choice` and `Quot.sound` as axioms.

A separate Python decoder checks the source, closure and launch. It stops before the large calculation. Nanoda checks proof terms from the same formalization. Readers can therefore audit the choice of definitions separately from the validity of the deductions.

#pagebreak()

= Appendix A. Paying for two links

Continue §4. Write $e=h+1$. The guard G and inner label R for a node of reserve s must satisfy $G>=R>=e s_0$ and $G>=I(p,i)$, where $I(p,0)=0$ and $I(p,i)=max(0,e p_0+i-h)$ for $i>0$. Initially take $G=R=10e h$. A dummy pair above the root supplies the same margin, with a final zero above it.

For a positive head $i+1$, let $w,b,a$ be the reserves of the third, second and first ancestors in that order. Write x and y for the two new links and $w'$ for the copied root. Use componentwise maximum and subtraction truncated at zero.
$ x &= max((w_0-6) bold(1), (a_1-4,a_2-1,a_0-1)), \
  y &= max((w_0-3) bold(1), (a_2-5,a_0-2,a_1-5)), \
  w' &= (w_0,w_0,w_0). $
Here $bold(1)=(1,1,1)$. Substitution gives the edge conditions along $a,x,y,w'$. For example $a_0>=10(i+1)-3$ implies $a_2-5>=10i$. The old children below $w'$ fit by §4. All component checks are linear after splitting the maxima, as in #code("Church/Prices.lean","Prices").

== Turning reserves into legal moves

Put $j=e x_0$, $q=max(j,e(w_0-3))$, $z=max(j,R_W)$ where $R_W$ is the old inner label at w. Assign the following inner and outer labels.
#align(center)[#set text(size:10.8pt)
#table(columns:4,stroke:none,align:(left,center,center,center),inset:(x:17pt,y:4pt),
 table.hline(stroke:.65pt+accent),
 [*Node*],[$x$],[$y$],[$w'$],
 table.hline(stroke:.5pt+hair),
 [Inner],[$j$],[$q$],[$z$],
 [Guard],[$max(j,I(a,i))$],[$q$],[$z$],
 table.hline(stroke:.65pt+accent))]

The key strict margin is $x_0<min(a_0,b_0)$. For the term $a_1-4$ use $a_1<=min(a_0,b_0)+3$. For the term $w_0-6$ use $w_0<=b_2+1<=a_1+2<=a_0+5$ and $w_0<=b_0+4$. Both ancestors have positive reserves. Thus j is strictly below both inner labels and the old head guard H. Also $I(a,i)<H$ and $j<=q<=z$.

Delete the inner head. If $I(a,i)>j$ use H to make two nodes and lower them to the new guard and $j+1$. Otherwise lower H directly to $j+1$. Its context copy reaches W because both pairs on the way exceed j. When $q>j$, W and its parent already have prices at least q by $w_0<=p_0+3$ for the parent p. Prune, contract and lower this suffix to the table. The #code("Church/PairMove.lean","pair_move") proof covers all distances to the anchor.

At a deeper zero delete its inner node and lower the guard to zero. Repeat the inner parent twice and trim the active copy to zero. That zero now repeats the *entire pair*. A save needs only deletion.

#pagebreak()

= Appendix B. Carrying a context

We supply the limit edit used in Lemma 3. Here S again denotes a spare leaf. The root of P in $P V$ is at depth one. Remove its spare. At each subsequent node on the descent, fan on its spare to leave $x+4$ copies lacking that spare. Continue on the last copy. At depth two the payment comes from V. Deeper down the paying ancestor has at least $x+3$ waiting children. In either case $2^max(4,x)>=x+4$.

*Returning.* Given a spare and a disposable S, fan on the disposable to make three copies. Keep one intact and trim two to S. This restores both leaves one level higher. Discard unused siblings and remove the final disposable at the top. For a terminal unit under a principal, trim it to $1[S]$ and fan to supply the two leaves. On return at the first node of that principal, keep x shortened copies and two leaves, realizing the repeat branch.

== One substitution at a positive terminal

For $D_(u+1)0$ put $l=u+1$, $p=l+1$. At the nearest enclosing $D_v$ with $v<=u$, start at the last node labelled l in its staircase. Write the path to the terminal as
$ a_0=l, quad a_1,...,a_m>l, quad a_(m+1)=p. $
There are $m>=5$ intervening nodes. Let $W_j$ be the earlier children at position j. Descend one node into the terminal and trim its repeated children to $x+2$ copies of S. Delete temporary waiting copies, preserving every $W_j$.

*Mark.* A round starts with $k+1$ tokens, $k>=2$. Define $K_(m+1)=p[S^k]$ with k sibling leaves and set $K_j=a_(j)[W_j,K_(j+1),a_(j+1)]$ working back to zero. To create each mark, fan four ways. Keep the marked path, a bare copy of its root and two S leaves for the next fan. Remove spare extras from the retained copy. This leaves $K_0$ with two extra leaves.

*Carry.* At frame j, fan on the last S to make two siblings. Store $K_0$ plus a spare in the first on the initial pass. Later store the preceding payload under a new l with a spare. Retain $a_(j)[W_j,K_(j+1)]$ in the second. Its active leaf is now the mark $a_(j+2)$.

The mark's third ancestor contains the stored sibling. Expand. Keep only the stored sibling in the copy and lower its parent and both new links to l. Delete the original stored sibling. Propagate its copied spare through these links, restoring two extra leaves at the next frame. Drop the old terminal on the last pass. The first pass produces four l nodes including the copied anchor. Each later pass adds four more.

After m passes, remove the marks from the copy. The first l lies at the very end of a run of at least five, so even its parent can be lowered to l on the first pass. Both contexts retain all waiting branches. The inserted run has length $4m$, and the terminal has k tokens. Repeat inside the copy x times. Two remaining tokens give the unit and the return leaves. The result encodes precisely $a[x]$, with the longer initial runs allowed in §6.

#pagebreak()

= Appendix C. From functions to closed terms

The comparison grew out of a search with a different scoring rule. Give a closed program an external Church numeral $C_n$, reduce fully and measure the output. This separates the cost of describing a function from the cost of supplying an argument. Put $E(t)=F_(B_t)(t)$ for $t>=1$. The following four functions share the operators of §2. Here p is the output *index* at input n and I denotes the identity.

#block[
#set text(size:10.85pt)
#table(columns:(auto,1fr,auto,auto),stroke:none,align:(right,left,center,left),inset:(x:5pt,y:6pt),
table.hline(stroke:.65pt+accent),
[*Bits*],[*Function*],[*At zero*],[*Bound on positive inputs*],
table.hline(stroke:.5pt+hair),
[61],[$lambda m.m thin H_2 thin m thin m thin m thin m$],[$I$],[$p>E(n-5)$ for $n>=7$],
[65],[$lambda m.m thin H_2 thin m thin m thin m thin m thin m$],[$C_0$],[$p>E(n-5)$ for $n>=7$],
[68],[$lambda m.m thin H_3 thin m thin m thin m thin m$],[$I$],[$p>E(n-4)$ for $n>=6$],
[69],[$lambda m.m (m thin H_2) thin m thin m thin m thin m thin m$],[$C_0$],[$p>E(n)$ for $n>=3$],
table.hline(stroke:.65pt+accent))]
#small[All four give literal numerals on every positive input. The first column excludes the input. The #code("Church/Records.lean","literals") theorem fixes the sources. The growth proofs are in #code("Church/Two.lean","Two") and #code("Church/Three.lean","Three").]

== What four extra bits can do

In the second row, appending one m turns the identity at zero into $C_0$. On a positive input the last application transforms a numeral index r into $n^r$. In the fourth row the clock is also changed. The operator $m thin H_2$ iterates $H_2$ exactly n times. Iterating that operator n times gives height $n^2$. The extra height removes the shift in the guaranteed diagonal argument.

The proof of §7 has a variable-seed version. For $n>=2$ and $c=2,3$ set $l=h-4$ for two copies and $l=h-3$ for three. If $1<=i<l$ and $k=ceil((5(i+2)+2)/(c+3))<=n^(n^n)$, then k branches supply enough path for $B_i$. The initial credit is $n^n$ and the compiler can request any argument from two through that credit. In particular, if $2<=x<=n^n$ the index of the resulting numeral is at least
$ n^((F_(B_i))^([n^n])(x)). $
Use $h=n$ in the first three rows and $h=n^2$ in the last. Take i and x both equal to the displayed argument of E. In each case $k<=i+3<=n+3<=n^(n^n)$, giving the table.

== A fixed row versus the diagonal

For the 61-bit function, #code(bridge+"Endpoint.lean","program61_BH") proves $p>F_("BH")(n)$ for $n>=7$. More generally, for each fixed $alpha<psi_0(Omega_omega)$, #code(bridge+"Beyond.lean","beyond61") gives $p>F_(alpha)(n)$ from an explicit threshold depending on $alpha$. The comparison uses the freedom to request n at an affordable index. The displayed shifted bound alone would not justify changing the input.

Fixing the seed back at two and buying the taller clock gives the closed witness studied here. This is how a question about growth on varying inputs leads to a comparison of two individual normal forms.

#pagebreak()

= Discussion and references

For the two sources in §2 the clock height compensates for losing one copy. The reason is quite specific. Two links suffice to move a stored context down a path by copying a sibling, and the extra clock application buys a path high enough to encode a rank above every one needed on the other side. The output comparison follows from this overlap between the lower and upper simulations.

The nearest comparison left open by this work is the same clock with three links. The 94-bit program starts at height sixteen, so the first expansion still leaves paint as high as fifteen. Raising the ceiling in §9 would also raise the fresh index in the rank. To use the present lower bound against that rank, one would have to recover a smaller index, for example by accounting for which high labels can actually recur in an active context. A different approach would seek an upper bound for the two-copy run tight enough to reverse the comparison.

A separate question is how much source code a given lower bound requires. The staircase uses five consecutive occurrences of each label, and the present launch has three positions to spare. An encoding using fewer positions would be useful only if it also preserved the marks and the return operation. We know no minimality result for either encoding.

== References

#set par(justify:false,leading:.54em)
#set text(size:10.9pt)
#entry([1])[John Tromp. #link("https://tromp.github.io/cl/LC.pdf")[#emph[Functional Bits: Lambda Calculus based Algorithmic Information Theory]]. September 2026, §2.3, Definition 2. BLC encoding and size.]

#entry([2])[Busy Beaver Wiki contributors. #link("https://wiki.bbchallenge.org/w/index.php?title=Lambda_Calculus&oldid=13469#Champions")[#emph[Lambda Calculus]], revision 13469, “Champions.” Source of the 90- and 94-bit entries attributed to Patcail.]

#entry([3])[Patcail. #link("https://docs.google.com/document/d/1xlzaEQGarqnCocf4R2UWfqE3ck8YF_P32CmYxGXLhAI/edit")[#emph[Lambda Calculus Hydra Proof]], part 2, pp. 17–26. Three-copy context replication and the question about two copies. See also #link("https://github.com/tromp/AIT/blob/c134cf1a737b4711ea515e2500d9bcac54ea5d3e/fast_growing_and_conjectures/BO.lam#L1-L8")[Tromp's AIT source archive].]

#entry([4])[Wilfried Buchholz. #link("https://epub.ub.uni-muenchen.de/3841/1/3841.pdf")[A new system of proof-theoretic ordinal functions]. #emph[Annals of Pure and Applied Logic] *32* (1986), 195–207. See §§1–3 and Theorem 3.7.]

#entry([5])[Gabriel Nivasch and Lior Shiboli. #link("https://arxiv.org/abs/2612.29269")[A simple and full proof of termination of Buchholz hydras]. arXiv:2612.29269 (2026).]

#entry([6])[Church Growth project. #link("https://github.com/rain-1/church-growth/tree/801f17c381d5f66a025171dc96781440347a1729")[Lean development], proof revision `801f17c381d5`. Related notes on #note("353-stairs.md","context replication"), #note("356-reserves.md","reserves"), #note("357-buchholz.md","ordinal interpretation") and #note("374-fourth.md","the comparison").]

#v(6pt)
#line(length:100%,stroke:.5pt+hair)
#small[*Provenance.* This working paper was prepared with AI assistance in mathematical exploration, implementation, review and writing. The replay in §12 checks the formal results. This manuscript has not undergone independent peer review.]
