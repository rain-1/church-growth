"""Replay positive normalization proofs for bounds on full unshared sizes.

The two upper bounds in report 654 hold on positive inputs. 'omega-twice'
means eventual strict domination by n -> F_omega(F_omega(n)). Neither
bound determines a growth stratum, and failure says nothing about holes.
"""
import argparse
import csv
from collections import Counter

import blc
import positive
import rank
import words
from families import app, lam

OLD = ("lazy", "constant", "early", "affine", "safe", "orbit",
       "neutral", "wrapped", "linear")
NEW = ("numeric", "arrows", "wide")
POLICIES = OLD + NEW
PR_POLICIES = POLICIES + ("families", "orbits", "closure")
ALL = PR_POLICIES + ("words", "rank")

PR_RANK = ("constant-reset", "wrapped-power", "test-reset", "fixed-reset",
           "constant-layers", "final-numeral", "repeat-number", "constant-swap",
           "constant-coat", "append-K", "coat-square")


class NoDepth(Exception):
    pass


def _depth(t, env, heights, h):
    """Infer a fixed word height. All iterator boundaries use ceiling h.

    Called only after a successful word judgment. Mirror its choices,
    including linear abstraction and the distinguished MAP variable.
    """
    def linear(u):
        if u == 0:
            return 0
        if 0 not in positive.free(u):
            return 1 + _depth(u, env, heights, h)
        a, b = u
        if 0 not in positive.free(a):
            return max(_depth(a, env, heights, h), linear(b))
        return max(linear(a), 1 + _depth(b, env, heights, h))

    if isinstance(t, int):
        return heights[t]
    if positive.literal(t):
        return 0
    if lam(t):
        env, heights = (words.W,) + env, (h,) + heights
        return linear(t[0])
    a, b = t
    k = _depth(b, env, heights, h)
    if isinstance(a, int) and env[a] == words.MAP:
        if k > h:
            raise NoDepth
        return h
    if lam(a) and words.word(a[0], (words.W,) + env):
        return _depth(a[0], (words.W,) + env, (k,) + heights, h)
    if (app(a) and words.num(a[0], env) and lam(a[1])
            and words.word(a[1][0], (words.W,) + env)):
        if k > h or _depth(a[1][0], (words.W,) + env, (h,) + heights, h) > h:
            raise NoDepth
        return h
    return max(0, _depth(a, env, heights, h) - 1, k)


def _bounded(t, rule, h):
    """Additional sufficient criterion for a primitive recursive bound."""
    env = (words.N,)
    u = t[0]
    if rule == "nested-map":
        body = u[1][0][1][0]
    elif rule == "map-power":
        body = rank.iterate(u[1])[0][0]
    else:
        if not words.recognize(u, env):
            u = words.simplify(u)
        while lam(u) and not words.word(u, env):
            env = (words.W,) + env
            u = u[0]
        zeros = (0,) * len(env)
        if rule == "word":
            _depth(u, env, zeros, h)
            return True
        if rule == "word-map":
            return _depth(u[1][0], (words.W,) + env, (h,) + zeros, h) <= h
        if rule == "seeded-map":
            if _depth(u[1], env, zeros, h) > h:
                return False
            body = u[0][1][0][0]
        else:
            body = u[1][0][0]  # map-lift
    return _depth(body, (words.W, words.MAP) + env,
                  (h, h) + (0,) * len(env), h) <= h


def _classify(t, p):
    """Interpret a proof already replayed by positive.attempt."""
    policy, rule = p["policy"], p["rule"]
    if policy in POLICIES:
        return "primitive" if rule == "iterate_classes" else None
    if policy in PR_POLICIES:
        return "primitive"
    if policy == "rank":
        if rule in PR_RANK:
            return "primitive"
        if rule == "numeral-action":
            pair = rank.iterate(t[0][0])[0][0]
            return "omega-twice" if pair == rank.PAIRS[4] else "primitive"
        if rule == "rank":
            step = rank.iterate(t[0])
            return "primitive" if step == ((0, (rank.PAIRS[0],)),) else "omega-twice"
        if rule == "numeral-thread":
            return "omega-twice"
        if rule not in ("nested-map", "map-power"):
            return None
    elif policy == "words":
        if rule == "projection-algebra":
            return "primitive"
        if rule not in ("word", "word-map", "map-lift", "seeded-map"):
            return None
    else:
        return None
    for h in range(9):
        try:
            if _bounded(t, rule, h):
                return "primitive"
        except NoDepth:
            pass
    return "omega-twice"


def classify(t, proof):
    """Return a ceiling only after fresh replay of a positive.py proof."""
    if not isinstance(proof, dict) or proof.get("policy") not in ALL:
        return None
    try:
        if positive.validate(t, proof):
            return _classify(t, proof)
    except (RecursionError, ValueError):
        return None


def verify(t, proof):
    return classify(t, proof) is not None


def prove(t):
    """Search a closed term using the original 3000-judgment cap."""
    try:
        proof = positive.search(t, policies=ALL)
        if proof:
            return _classify(t, proof)
    except (RecursionError, ValueError):
        return None


EXAMPLES = {
    "numeric": ("00011000000110011101110", (24, 60, 273)),
    "arrows": ("00011000000111001111010", (18, 33, 148)),
    "wide": ("0001100000011100100111010", (12, 12, 12)),
}


def check():
    import atlas
    import normal_size
    for policy, (bits, expected) in EXAMPLES.items():
        t = blc.parse(bits)
        assert positive.search(t, policies=OLD) is None
        p = positive.attempt(t, policy, 3000)
        assert classify(t, p) == prove(t) == "primitive"
        for n, size in enumerate(expected, 1):
            arg = t, atlas.numeral(n)
            assert normal_size.trees(arg).bits == normal_size.closures(arg).bits == size
    assert set(ALL) == set(positive.ALL)
    assert prove(atlas.OMEGA) is None


def audit(path="results/atlas.csv"):
    """Replay the recorded positive policies. Check overlaps separately."""
    seen, groups, hits = set(), Counter(), Counter()
    with open(path) as src:
        for row in csv.DictReader(src):
            bits, policy = row["program"], row["positive_policy"]
            t = blc.parse(bits)
            if len(bits) > 29 or bits in seen or blc.encode(t) != bits:
                raise ValueError(bits)
            seen.add(bits)
            if not policy:
                if row["status"] == "total":
                    raise ValueError(row)
                groups["no recorded positive proof"] += 1
                continue
            p = positive.attempt(t, policy, 3000)
            if not p or int(row["judgments"]) != p["judgments"]:
                raise ValueError(row)
            ceiling = classify(t, p)
            if not ceiling:
                raise ValueError(row)
            family = "old core"
            if policy in NEW:
                if not positive.search(t, policies=OLD):
                    family = "new core"
                    hits.update(q for q in NEW if positive.attempt(t, q, 3000))
            elif policy not in OLD:
                family = policy
            groups[family + " / " + ceiling] += 1
    if len(seen) != sum(blc.count("bits", i) for i in range(4, 30)):
        raise ValueError("incomplete atlas")
    return dict(sorted(groups.items())), dict(sorted(hits.items()))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--atlas", action="store_true")
    args = parser.parse_args()
    check()
    print("positive654 checks passed")
    if args.atlas:
        for group in audit():
            print(group)
