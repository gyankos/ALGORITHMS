#!/usr/bin/env python3
"""Expected safe values from Python's cmath (principal branches, C99 conventions).

For each function and real input x: the real part of the principal complex value,
and admissible = 1 iff that value is real (imaginary part 0).  Points where cmath
raises (poles: log 0, atanh(±1)) expect 0 and admissible = 0.
    python3 gen_cmath.py > cmath_vectors.txt
"""
import cmath

xs = [-3.0, -2.0, -1.5, -1.0, -0.75, -0.5, -0.25, 0.0, 0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0, 10.0]
fns = {
    "sqrt": cmath.sqrt, "log": cmath.log, "log10": cmath.log10,
    "asin": cmath.asin, "acos": cmath.acos, "atan": cmath.atan,
    "asinh": cmath.asinh, "acosh": cmath.acosh, "atanh": cmath.atanh,
    "exp": cmath.exp, "sin": cmath.sin, "cos": cmath.cos, "sinh": cmath.sinh, "cosh": cmath.cosh,
}
for name, f in fns.items():
    for x in xs:
        try:
            z = f(complex(x, 0.0))
            print(f"{name} {x!r} {z.real!r} {1 if z.imag == 0 else 0}")
        except ValueError:
            print(f"{name} {x!r} 0.0 0")
# powers with a negative base and a non-integer exponent: principal value
for base in [-8.0, -4.0, -2.718281828459045, -0.5]:
    for e in [0.5, 1.0 / 3.0, 0.25, 1.5, -0.5, 2.0, 3.0]:
        z = complex(base, 0.0) ** e
        print(f"pow {base!r} {e!r} {z.real!r} {1 if abs(z.imag) == 0 else 0}")
