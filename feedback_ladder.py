"""Construct and compare the iterated feedback family of note 160."""

import argparse

import blc
import growth37


def program(level, seed=(0, 0)):
    """H_0 = V_Q V_Q, H_{k+1} = V_Q H_k, sharing V_Q with a binder."""
    if type(level) is not int or level < 0:
        raise ValueError("expected a nonnegative feedback level")
    v = ((((0, 1), seed), 0),)
    body = 0
    for _ in range(level + 1):
        body = 0, body
    return (body,), (v,)


def recognize(t, *, partial=False):
    """Return level and clock. Partial records allow a miss at zero (note 277)."""
    if type(t) != tuple or len(t) != 2:
        return None
    binder, v = t
    if type(binder) != tuple or len(binder) != 1:
        return None
    body = binder[0]
    level = -1
    while type(body) == tuple and len(body) == 2 and body[0] == 0:
        body = body[1]
        level += 1
    if body != 0 or level < 0:
        return None
    # The earlier recognizer takes exactly one feedback step.
    clock = growth37.seed_clock((((0, (0, 0)),), v))
    if clock and (partial or clock.accepts_zero):
        return level, clock
    return None


def compare(left, right, *, partial=False):
    """Sign of the eventual record difference. None means unsupported."""
    a, b = (recognize(t, partial=partial) for t in (left, right))
    if a is None or b is None:
        return None
    if a[0] != b[0]:
        return 1 if a[0] > b[0] else -1
    return a[1].compare(b[1])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--partial", action="store_true",
                        help="include all seed trees, even those returning I at zero")
    parser.add_argument("pair", nargs="*", help="two closed BLC programs")
    args = parser.parse_args()
    if not args.pair:
        for i in range(5):
            bits = blc.encode(program(i, 0) if args.partial else program(i))
            print(f"H_{i}  {len(bits)} bits  {bits}")
    elif len(args.pair) == 2:
        sign = compare(*map(blc.parse, args.pair), partial=args.partial)
        print(
            {1: "left wins", -1: "right wins", 0: "eventual tie", None: "unsupported"}[
                sign
            ]
        )
    else:
        parser.error("supply two programs or omit both")
