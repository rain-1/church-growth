"""Discover holes in measured domains and prove an infinite alternating family."""
import argparse
import blc

K = ((1,),)
DUP = ((0, 0),)
STEP = (((0, K), DUP),)
SUCC = ((((1, ((2, 1), 0)),),),)  # lambda n f x. f (n f x)


def alternating(offset):
    if offset < 0:
        raise ValueError("negative offset")
    seed = 0
    for _ in range(offset):
        seed = SUCC, seed
    return (((0, STEP), seed),)


def recognize(f):
    match f:
        case (((0, step), seed),) if step == STEP:
            b = 0
            while type(seed) == tuple and len(seed) == 2 and seed[0] == SUCC:
                b += 1
                seed = seed[1]
            if seed == 0:
                return b
    return None


def size(b, n):
    """Exact score of alternating(b) at n. D denotes full divergence."""
    if b < 0 or n < 0:
        raise ValueError("negative parameter")
    if n == 0:
        return 5*b+6
    remaining = b+2-n
    if remaining >= 0:
        return 8+2*remaining
    return "D" if remaining % 2 else 7


def recovery(f):
    # lambda n. n (lambda x.n) U with closed unsolvable U
    match f:
        case (((0, (1,)), u),):
            from positive import free
            return not free(u) and blc.run(u).status in ("loop", "pump")
    return False


def witness(bits, upto):
    """Search lambda n. n A n. A may mention n."""
    from atlas import point
    import positive
    from domains import nowhere
    for step in blc.generate("bits", bits-10, 1):
        f = (((0, step), 0),)
        if positive.search(f, 60) or nowhere(f):
            continue
        failure = None
        # At zero the result is always C_0.
        for i in range(1, upto+1):
            v = point(f, i, 350)
            if v == "D":
                failure = i
            elif failure is not None and type(v) == int:
                yield blc.encode(f), failure, i
                break


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bits", type=int, default=33)
    cli.add_argument("--upto", type=int, default=4)
    args = cli.parse_args()
    for bits, failed, resumed in witness(args.bits, args.upto):
        print(bits, failed, resumed)
