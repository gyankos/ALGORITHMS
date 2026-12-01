#!/usr/bin/env python3
"""Generate test vectors for BigInt / Rational from Python's exact int and Fraction.

Each line: an operation, its operands and the expected result, separated by spaces.
    python3 gen_vectors.py > vectors.txt
The generator is deterministic (fixed seed).
"""
import math
import random
from fractions import Fraction

rng = random.Random(20261201)
out = []


def rand_int():
    kind = rng.random()
    if kind < 0.15:
        n = rng.randint(-20, 20)
    elif kind < 0.35:
        n = rng.randint(-10**9, 10**9)  # around the limb size
    elif kind < 0.5:
        n = rng.choice([1, -1]) * (10**rng.randint(8, 40) + rng.randint(-3, 3))  # carries / borrows
    else:
        n = rng.randint(-10**rng.randint(10, 120), 10**rng.randint(10, 120))
    return n


def rand_frac():
    d = 0
    while d == 0:
        d = rand_int()
    return Fraction(rand_int(), d)


def tdiv(a, b):
    q = abs(a) // abs(b)
    if (a < 0) != (b < 0):
        q = -q
    return q, a - q * b


def ediv(a, b):
    r = a % abs(b)
    return (a - r) // b, r


for _ in range(400):
    a, b = rand_int(), rand_int()
    out.append(f"add {a} {b} {a + b}")
    out.append(f"sub {a} {b} {a - b}")
    out.append(f"mul {a} {b} {a * b}")
    out.append(f"cmp {a} {b} {(a > b) - (a < b)}")
    out.append(f"gcd {a} {b} {math.gcd(a, b)}")
    if b != 0:
        q, r = tdiv(a, b)
        out.append(f"divt {a} {b} {q} {r}")
        q, r = ediv(a, b)
        out.append(f"dive {a} {b} {q} {r}")

for _ in range(60):
    a = rand_int()
    e = rng.randint(0, 25)
    out.append(f"pow {a} {e} {a ** e}")
    m = abs(a)
    n = rng.randint(1, 7)
    root = int(round(m ** (1.0 / n))) if m < 10**300 else 0
    # exact floor root
    lo, hi = 0, 1
    while hi ** n <= m:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** n <= m:
            lo = mid
        else:
            hi = mid - 1
    out.append(f"iroot {m} {n} {lo}")

for _ in range(250):
    x, y = rand_frac(), rand_frac()
    out.append(f"radd {x} {y} {x + y}")
    out.append(f"rsub {x} {y} {x - y}")
    out.append(f"rmul {x} {y} {x * y}")
    if y != 0:
        out.append(f"rdiv {x} {y} {x / y}")
    out.append(f"rcmp {x} {y} {(x > y) - (x < y)}")
    out.append(f"rfloor {x} {math.floor(x)}")
    out.append(f"rceil {x} {math.ceil(x)}")
    f = float(x) if abs(x) < Fraction(10) ** 300 else None
    if f is not None and f != 0 and math.isfinite(f):
        out.append(f"rdouble {x} {f!r}")

for _ in range(150):
    d = rng.choice([rng.uniform(-1e6, 1e6), rng.uniform(-1, 1) * 10 ** rng.randint(-300, 300),
                    float(rng.randint(-10**15, 10**15)), 0.1, 1 / 3, 2.0**-1074, 1.7976931348623157e308])
    out.append(f"rfromdouble {d!r} {Fraction(d)}")

for s in ["0.125", "-1.5e-3", "12e2", "+7", "-0.0", "3.14159", "1/3", "-10/4", "6/-4"]:
    if "/" in s:
        n, dd = s.split("/")
        val = Fraction(int(n), int(dd))
    else:
        val = Fraction(s)
    out.append(f"rparse {s} {val}")

print("\n".join(out))
