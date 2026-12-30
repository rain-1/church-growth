"""Read the 32-bit J without expanding any huge Church numeral. See note 478."""
import argparse

J = "00010110000101100000011011011010"


def hit(n):
    if n < 0:
        raise ValueError("negative input")
    return n == 3 or n % 6 == 0


def record_input(cutoff):
    """Where the maximum numerical index through the cutoff was attained."""
    if cutoff < 0:
        raise ValueError("negative cutoff")
    if cutoff < 6:
        return 0 if cutoff < 3 else 3
    return cutoff - cutoff % 6


def depths(cutoff):
    """Exact record depths against the two specified diagonals in note 478."""
    if cutoff < 6:
        raise ValueError("the depth theorem starts at six")
    r = 2 * (cutoff // 6)
    return {"Delta": r - 1, "A": r if cutoff % 6 == 0 else r - 1}


def digits(n, places=80):
    """Decimal suffix of the literal output index at input n. None means a miss."""
    if places < 1:
        raise ValueError("positive digit count required")
    if not hit(n):
        return None
    if n == 0:
        return "0" * places
    if n != 3:
        need = 3 * (places + 2)
        # Compare with n^n without constructing it for a large n.
        if pow(n, min(n, need.bit_length())) < need:
            raise ValueError("requested precision exceeds the simple height certificate")
    m = 10 ** max(2, places)
    if n == 3:
        x = 3
        for _ in range(27):
            x = pow(3, x, m)
    else:
        x = pow(n, n, m)  # tower of height two
        for _ in range(places):
            # Add m to force a large exponent even for a zero residue.
            x = pow(n, x + m, m)
    return str(x).zfill(places)[-places:]


def formula(n):
    """Exact compact expression. All rows and round functions have fixed base n."""
    if not hit(n):
        return "other normal form"
    if n == 0:
        return "0"
    if n == 3:
        return "E_3^[27](3)"
    return f"T_{n}^[{n // 3}]({n})"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=int, nargs="*", default=[0, 1, 2, 3, 6, 8, 12])
    parser.add_argument("--digits", type=int, default=80)
    args = parser.parse_args()
    for n in args.inputs:
        try:
            index = digits(n, args.digits)
            rec = record_input(n)
        except ValueError as exc:
            parser.error(str(exc))
        print(f"n={n}   {formula(n)}")
        if index is not None:
            print("  index suffix", index)
        print("  record input", rec, "  depths", depths(n) if n >= 6 else "outside theorem")


if __name__ == "__main__":
    main()
