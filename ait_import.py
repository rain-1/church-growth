"""Read the AIT fast-growing sources as data. No optimizer or eta conversion."""

import argparse
import csv
import hashlib
from pathlib import Path
import re
import sys

import blc

IDENT = r"[\w']+"
# AIT's Lambda.lhs uses this particular fixed point for recursive lets.
FIX = ((((0, 0),), ((1, (0, 0)),)),)


def parse(text):
    """The named fragment used by the 26 files. Reject unconsumed input."""
    tokens = iter(re.findall(IDENT + r"|\S", re.sub(r"--[^\n]*", "", text)))
    word = next(tokens, None)

    def take(expected=None):
        nonlocal word
        if word is None or expected is not None and word != expected:
            raise ValueError(f"expected {expected!r}, got {word!r}")
        old = word
        word = next(tokens, None)
        return old

    def name():
        x = take()
        if x in ("let", "in") or not re.fullmatch(IDENT, x):
            raise ValueError(f"expected name, got {x!r}")
        return x

    def expr():
        if word == "let":
            take()
            items = []
            while word != "in":
                key = name()
                take("=")
                items.append((key, expr()))
                if word != ";":
                    break
                take()
            take("in")
            body = expr()
            for key, rhs in reversed(items):
                body = ("let", key, rhs, body)
            return body
        if word == "\\":
            take()
            key = name()
            if word == ".":
                take()
            return ("lambda", key, expr())
        value = None
        while word not in (None, ")", ";", "in"):
            if word == "(":
                take()
                term = expr()
                take(")")
            else:
                term = name()
            value = term if value is None else (value, term)
        if value is None:
            raise ValueError("empty application")
        return value

    tree = expr()
    if word is not None:
        raise ValueError(f"trailing {word!r}")
    return tree


def references(t, key):
    if isinstance(t, str):
        return t == key
    if len(t) == 2:
        return any(references(a, key) for a in t)
    # let binds its name both in the definition and in its continuation.
    return t[1] != key and any(references(a, key) for a in t[2:])


def compile_term(tree, inline=False):
    """Each macro supplied by a let in inline mode must itself be closed."""

    def walk(t, env):
        if isinstance(t, str):
            for i, (name, _) in enumerate(env):
                if t == name:
                    val = env[i][1]
                    return (
                        val if val is not None else sum(a is None for _, a in env[:i])
                    )
            raise ValueError(f"unbound {t!r}")
        if len(t) == 2:
            return tuple(walk(a, env) for a in t)
        key = t[1]
        bound = ((key, None),) + env
        if len(t) == 3:
            return (walk(t[2], bound),)
        _, _, rhs, body = t
        if references(rhs, key):
            value = FIX, (walk(rhs, bound),)
        else:
            value = walk(rhs, env)
        if inline:
            if any(a is None for _, a in env):
                raise ValueError("inline mode only handles top-level definitions")
            return walk(body, ((key, value),) + env)
        return (walk(body, bound),), value

    return walk(tree, ())


def source(path, binding=None, *, inline=False):
    tree = parse(Path(path).read_text(encoding="utf-8"))
    if binding:

        def select(t):
            if isinstance(t, str) or len(t) != 4:
                raise ValueError(f"no binding {binding!r}")
            op, key, rhs, body = t
            return op, key, rhs, key if key == binding else select(body)

        tree = select(tree)
    return compile_term(tree, inline)


def inventory(root):
    for f in sorted(Path(root).iterdir()):
        if not f.is_file():
            continue
        size = ""
        if f.suffix == ".lam":
            term = source(f)
            bits = blc.encode(term)
            if blc.parse(bits) != term:
                raise ValueError(f"round trip failed for {f}")
            size = len(bits)
        yield f.name, size, hashlib.sha256(f.read_bytes()).hexdigest()


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("path", type=Path)
    p.add_argument("--binding")
    p.add_argument("--inline", action="store_true")
    a = p.parse_args()
    if a.path.is_dir():
        w = csv.writer(sys.stdout, lineterminator="\n")
        w.writerow(("file", "unoptimized_bits", "sha256"))
        w.writerows(inventory(a.path))
    else:
        print(blc.encode(source(a.path, a.binding, inline=a.inline)))
