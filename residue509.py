"""Synthesize and replay parity-indexed application grammars. Report 509."""
from functools import cache, lru_cache
from itertools import islice, product

from guard503 import _nonerasing, _obstruction
from negative42 import free as open_term
from symbolic import app, lam, replace, small

# A bank of small previously discovered tables. Each is revalidated. These
# are rule parameters, independent of any BLC ranks or program constants.
BANK = (
    "012012111", "012222012", "012313111", "013030133",
    "013222013", "012000100", "012000103", "0121111441142114",
    "0144414404022444", "0144414444344044", "0144414444404444",
    "0144040414444444", "0414434443411444", "0144222401444444",
    "0123011141114222", "0123014400001141", "0123111131134111",
    "0123111311144111", "0123414400004444", "0123414400402224", "0123414400404222",
)


def _decode(code):
    """Expand a three-grade table into four grades, with an empty last row."""
    n = 3 if len(code) == 9 else 4
    if len(code) != n*n or any(c not in "01234" or int(c)>n for c in code):
        raise ValueError(code)
    return tuple(tuple(int(code[i*n+j]) if i<n and j<n and int(code[i*n+j])<n else 4
                       for j in range(4)) for i in range(4))


def _valid(rows, parity):
    if rows[0][0] != 0 or 0 in rows[0][1:]:
        return False
    for i, h in enumerate(rows[0]):
        if not i or h == 4:
            continue
        row = rows[i] + (4,)
        for j, v in enumerate(rows[h]):
            if v == 4:
                continue
            y = j
            for _ in range(6+parity):
                y = row[y]
            if y != v or row[row[v]] != v:
                return False
    return True


def _pack(codes):
    """One bit per table. A separate bit mask selects each input parity."""
    mask = [[[0] * 5 for _ in range(4)] for _ in range(4)]
    valid = [0,0]
    for k, code in enumerate(codes):
        t = _decode(code)
        bit = 1 << k
        for p in (0,1):
            if _valid(t,p):
                valid[p] |= bit
        for i,row in enumerate(t):
            for j,u in enumerate(row):
                mask[i][j][u] |= bit
    all_bits = (1 << len(codes))-1
    need = [0, all_bits, 0, 0]
    for _ in range(4):
        for i in range(1,4):
            for j in range(1,4):
                need[i] |= mask[0][i][j] & need[j]
    # Two distinct judgment bits for each model, one for each parity.
    width = len(codes)
    def twice(v):
        return v | (v << width)
    even, odd = valid[0], valid[1] << width
    packed = [[[twice(x) for x in cell] for cell in row] for row in mask]
    return packed, list(map(twice,need)), even, odd, width


@cache
def _bank():
    return _pack(BANK)


guard = lru_cache(65536)(_obstruction)


def _search(b, packed, fuel, *, stationary=False):
    mask, need, even, odd, width = packed
    rigid = _nonerasing(b)
    empty = [0]*4
    active = even | odd

    def apply(left,right,out):
        for i,u in enumerate(left):
            if u:
                for j,v in enumerate(right):
                    if pair := u & v:
                        m = mask[i][j]
                        for r in range(4):
                            out[r] |= pair & m[r]

    @cache
    def kind(t, env, k):
        d = len(env)
        out = empty.copy()
        if type(t) == int:
            out[0 if t == d else env[t]] = active
            return out
        if lam(t):
            guarded = guard(t[0],d+1,rigid)
            for i in range(1,4):
                out[i] = active if guarded else active & ~need[i]
            for j in range(4):
                if not any(out):
                    break
                v = kind(t[0],(j,)+env,k)
                for i in range(1,4):
                    if out[i]:
                        m = mask[i][j]
                        matches = m[4]
                        for r in range(4):
                            matches |= m[r] & v[r]
                        out[i] &= matches
            return out
        a,y = t
        if k and lam(a):
            contracted = replace(a[0],y)
            if small(contracted,192):
                out = kind(contracted,env,k-1).copy()
        left = kind(a,env,k)
        if any(left):
            apply(left,kind(y,env,k),out)
        if k and app(a) and lam(a[1]) and (num := kind(a[0],env,k)[0]):
            states = kind(y,env,k-1)
            if not any(states):
                return out
            step = [kind(a[1][0],(j,)+env,k-1) for j in range(4)]
            loop = empty.copy()
            for j in range(4):
                if stationary:
                    loop[j] = step[j][j]
                else:
                    for h in range(4):
                        loop[j] |= step[j][h] & step[h][j]
            stable = empty.copy()
            for i in range(7 if stationary else 8):
                advance, extended = empty.copy(), empty.copy()
                for j,u in enumerate(states):
                    if not u:
                        continue
                    v = stable[j] | (u & loop[j])
                    if i >= 6:
                        out[j] |= v & num & (active if stationary else even if i==6 else odd)
                    for h,w in enumerate(step[j]):
                        if w:
                            advance[h] |= u & w
                            extended[h] |= v & w
                states, stable = advance, extended
        return out

    try:
        accept = kind((b,0),(),fuel)[1]
        return accept & even, (accept & odd) >> width
    finally:
        kind.cache_clear()


def control(b):
    """First matching proof class, keeping the table bank and search fuel fixed."""
    if open_term(b):
        raise ValueError("expected closed program")
    try:
        e, o = _search(b, _bank(), 2)
        if not (e and o):
            return None
        if not (e & o):
            return "split"
        s, t = _search(b, _bank(), 2, stationary=True)
        return "stationary" if s & t else "cycle"
    except RecursionError:
        return None


def prove(b):
    if open_term(b):
        raise ValueError("expected closed program")
    try:
        pair = _search(b,_bank(),2)
        if all(pair):
            return "phase-" + "-".join(BANK[(v&-v).bit_length()-1] for v in pair)
    except RecursionError:
        pass


def check(b, label):
    """Validate both witnesses without using the learned bank or searching other tables."""
    if open_term(b):
        return False
    try:
        tag, even, odd = label.split("-")
        return (tag == "phase" and
                bool(_search(b, _pack((even,)), 2)[0]) and
                bool(_search(b, _pack((odd,)), 2)[1]))
    except (ValueError, RecursionError):
        return False


def candidates():
    """Enumerate fresh rules. The search is finite and deliberately incomplete."""
    # All three-grade partial tables with numerical entries of the right shape.
    for x, y in product("123", repeat=2):
        for cells in product("0123", repeat=6):
            yield "0" + x + y + "".join(cells)

    # Four-grade partial idempotents, identifying permutations of auxiliary grades.
    rows = [r for r in product(range(5), repeat=4)
            if all(x == 4 or r[x] == x for x in r)]
    swap = (0,1,3,2,4)
    flip = {r:tuple(swap[r[j]] for j in swap[:4]) for r in rows}
    forms = {r:"".join(map(str,r)) for r in rows}
    for g,a,b in product(rows, repeat=3):
        if (g,a,b) <= (flip[g],flip[b],flip[a]) and 4 in g+a+b:
            yield "0123" + forms[g] + forms[a] + forms[b]

    # Explore two other numerical rows. Permit a nonidempotent last row.
    for a in rows:
        for b in product("01234", repeat=4):
            yield "01211114" + forms[a] + "".join(b)
    for ab in product("01234", repeat=8):
        yield "01444144" + "".join(ab)


def synthesize(b, batch=4096):
    """Discover an even and an odd witness without consulting BANK."""
    if open_term(b):
        raise ValueError("expected closed program")
    models = candidates()
    found = [None,None]
    while codes := list(islice(models,batch)):
        try:
            pair = _search(b, _pack(codes), 2)
        except RecursionError:
            return
        for p, hits in enumerate(pair):
            if found[p] is None and hits:
                found[p] = codes[(hits&-hits).bit_length()-1]
        if all(found):
            return "phase-" + "-".join(found)


if __name__ == "__main__":
    import argparse
    import csv
    from collections import Counter

    import blc
    import ranges

    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--synthesize", type=int, help="search for new tables at this rank")
    parser.add_argument("--bits", type=int, default=38)
    args = parser.parse_args()
    if args.synthesize is not None:
        source = blc.parse(ranges.program(args.bits,args.synthesize))
        answer = synthesize(source)
        if answer and not check(source,answer):
            raise ValueError(answer)
        print(answer or "open")
    else:
        hits = Counter()
        with open(f"results/round501/open{args.bits}.csv") as stream:
            for row in csv.DictReader(stream):
                b = blc.parse(row["program"])
                if label := prove(b):
                    if not check(b,label):
                        raise ValueError(row)
                    print(row["rank"],label,row["term"])
                    hits[label] += 1
        print(hits,sum(hits.values()))
