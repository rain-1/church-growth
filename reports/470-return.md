# 470. When four bits saved bring the whole computation back

A direct experiment replaces the 37-bit T of [our 61-bit witness](383-triple.md) by the 33-bit H of [466](466-ladder.md), keeping the outer program identical. After just three contractions it runs the successful 51-bit program with two extra arguments. **It has no full β-normal form.**

~~~text
M = λf z.f (f z)
H = λf y.y M f y
L = λx.x H x x
(λx.x x) L
010001101000010101100000010101100000011100111010110101010
~~~

Take left association, full β-reduction without η, $C_n=\lambda f z.f^{[n]}z$ and brackets for iteration. Put $X_i=H^{[i]}H$ and $Z_j=H^{[j]}L$. The literal opening is

$$
 (\lambda x.x\,x)L\to L L\to L H L L\to H H H H L L .
$$

By [466](466-ladder.md), the first four H leaves reduce to $X_v$ for $v=c_{65536}(0)$. We can now forget v. **Every** $X_i L L$ has the same obstruction.

Call a term numerical if it sends every $C_n$ for $n\ge2$ by reduction to another such numeral. Every $C_a$ with $a\ge2$ is numerical. If F is numerical, so is $H F$, since

$$
 H F C_n\to^* C_n M F C_n\to^* F^{[2^n]} C_n .
$$

Consequently $L C_n\to^* (H^{[n]} C_n) C_n$ reduces to a numeral. L and all the $Z_j$ are numerical.

For every i and j, $X_i Z_j$ reduces to some $Z_k$ with $k>j$. At zero the result is $Z_{j+1}$. At a successor,

$$
 X_{i+1} Z_j\to^* Z_j M X_i Z_j\to^* X_i^{[a]} Z_j
$$

for the positive index a given by $Z_j M$. Each of these a steps increases j by induction. In particular $X_v L L$ reaches $Z_b L$ with $b>0$. But now

$$
 Z_{j+1} L\to^* L M Z_j L\to^* Z_j^{[r]} L
$$

for the positive index r given by $L M$. The innermost application is $Z_j L$. Descend b times inside these contexts. The resulting subterm $Z_0 L$ is exactly $L L$, so we can repeat this nonempty sequence forever.

Every binder uses its argument. By the [non-erasing lemma in 460](460-descent.md), this infinite internal reduction rules out full normalization. The argument does not decide weak-head termination. It rules out this particular substitution in the 61-bit source and applies for every size of the intermediate index.

## Check the three-step opening

~~~sh
python3 -BO - <<'PY'
from ladder51 import H
from verify_61 import app, encode, require, step
L = (app(1, H, 1, 1),)
s = ((app(1, 1),), L)
require(encode(s) == "010001101000010101100000010101100000011100111010110101010", "source")
require(step(step(step(s))) == app(H, H, H, H, L, L), "opening")
PY
~~~

The two inductions and the infinite reduction are handwritten.
