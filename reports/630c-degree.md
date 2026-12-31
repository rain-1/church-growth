# 630c. A three-element algebra rules out scores

~~~text
37.17238117   0001011000011000000101011011101101010
              λm.m (λx.x (λb c.c x b c)) m
~~~

Supply $M=C_s=\lambda f u.f^{[s]}u$ at no cost. Brackets mean iteration. Use full normal-order β reduction without η. Only a literal Church numeral up to renaming earns its index. The record through cutoff N is the largest index earned on inputs from zero through N, starting at $-1$.

**Theorem.** This program never scores on any positive input. Its record is exactly zero for every cutoff because the zero input returns zero. This argument leaves open whether a particular miss diverges or normalizes to another shape.

## Forget the heights

Put $D_x=\lambda b c.c\,x\,b\,c$. Every update is $x\mapsto x D_x$. Work with expressions made of positive numerals, constructors $D_x$ with x such an expression, and application. Assign grades in $\{0,1,2\}$ by

$$g(C_n)=0,\qquad g(D_x)=2,\qquad g(u v)=g(u)*g(v),\qquad i*j=\max(i-1,j).$$

Every update reaches grade two, whatever the previous grade. A numeral on the left preserves the right grade. Waiting powers $[f]_r=\lambda u.f^{[r]}u$ for positive r have the grade of f, since $i*(i*j)=i*j$. Crucially, for arbitrary grades of x, b and c,

$$ (2*g(b))*g(c)=\max(g(b)-1,g(c))=g(c\,x\,b\,c). $$

The placement of x matters. Its contribution has been lowered twice, so it disappears completely. This is the reason we can rebuild the constructor with a fresh parameter at every step.

## Why this excludes a literal numeral

It suffices to show that any expression in the grammar with a full normal form can be reduced to a numeral or a positive waiting power of $D_x$ or $D_x b$, including the bare forms. In these representatives the numeral has grade zero and all other forms miss. Indeed $D_x$ and its powers have two initial binders with head the **second** variable. The saturated one-argument form $D_x b$ and its positive powers have just one initial binder with that variable as head. The variable head is stable because the body of $D_x b$ has head c even when its parameters reduce. In a power of this last form the iterated operand starts as a fresh variable and stays variable-headed.

Every binder in a positive-input grammar expression occurs. If it has a full normal form it is strongly normalizing by [nonerasure](224-relay.md#why-an-eager-execution-can-refute-full-normalization). Hence we can evaluate both children of an application first and apply the following rules.

* A numeral on a numeral gives $C_m C_n=C_{n^m}$. A numeral on another representative makes a waiting power, multiplying counts for nested powers. Both preserve grade.
* A waiting power applied to an argument unfolds into positive repeated application. This preserves grade by the idempotence identity above.
* A bare $D_x$ receiving b gives the one-argument representative. That representative receiving c reduces to $c\,x\,b\,c$ in the grammar, preserving grade by the displayed equation. Continue evaluation.

Here the one-argument representative means the actual abstraction after contracting $D_x b$. Its grade is $2*g(b)$. Representatives with count one can be left bare. Every rule spends at least one β contraction. The only other operations are descent through finite syntax, so strong normalization ensures completion. The resulting representative may still need reductions inside its parameters, which cannot change the stated head shapes. This proves that positive grade excludes a literal score.

## A reusable test

[degree630.py](../degree630.py) accepts any application tree body in x, b, c with head c, using x and satisfying the same grade identity on all 27 assignments. The equation forces occurrence of b by varying its grade while c has grade zero. All these constructors therefore meet the nonerasure and head-shape conditions. Both the initial numeral and the iteration count may be built from nonempty application trees of the input, allowing products of counts via nested iteration. On positive inputs these remain positive. Hence all recognized programs have eventually constant records, even if the answer at zero is unknown.

Run **python3 -B degree630.py**. It checks the source against the frontier, the grade identities and positive and negative syntax examples. The argument for arbitrary reduction lengths is handwritten.
