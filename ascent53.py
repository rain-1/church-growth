"""Finite checks for the 53-bit cubic feedback witness in report 458."""

from tick_census import normal, normalize, tick
from verify_61 import M, app, closed, encode, parse, require, step

BITS = "01000110100001100110011000000101101100000011100111010"
T = tick(1)
D = (T, T)
J = (T, D)
K = (T, J)
X = ((1, (1, (1, T))),)
SOURCE = (((1, 1),), X)


def numeral(n):
    body = 1
    for _ in range(n):
        body = (2, body)
    return ((body,),)


def layers(n):
    body = n + 1
    for _ in range(n):
        body = (app(1, body, M),)
    return (body,)


def main():
    require(M == numeral(2), "Church two")
    require(closed(SOURCE) and parse(BITS) == SOURCE, "candidate")
    require(len(BITS) == 53 and encode(SOURCE) == BITS, "literal")
    require(step(SOURCE) == (X, X), "outer duplication")
    require(step((X, X)) == (X, (X, (X, T))), "three calls")
    require(step((X, T)) == K, "first call")
    require(step((X, K)) == (K, (K, (K, T))), "second call")
    require(step(step((K, T))) == (K, M), "seed")
    print("53 bits, source and all opening identities OK")
    for t in range(1, 7):
        result = normalize((X, numeral(t)), fuel=100000)
        require(normal(result) and result == layers(t**3), "readout tree")
        require(len(encode(result)) == 4 + 25*t**3, "readout length")
        print(f"t={t}  layers={t**3}  bits={len(encode(result))}")


if __name__ == "__main__":
    main()
