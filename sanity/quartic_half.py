"""Independent check outside Lean of statement 3 (Q, the real root > 1 of x^4 = x + 1).

For x = y = 1/2, x + y mod 1 = 0 is fixed by the tick, so the carry after K ticks is 2 T^K(1/2).
The orbit of 1/2 is followed in exact rational coordinates in the basis 1, Q, Q^2, Q^3 (each
floor is decided at 80 digits with its margin printed), and the same coordinates are evaluated
at a complex root sigma of x^4 - x - 1 with |sigma| > 1. On an eventually periodic orbit the
sigma-images would stay bounded; here they grow past every bound reached, and all carries up to
K are distinct.

Usage: python3 -I sanity/quartic_half.py [K]
"""
import sys
from fractions import Fraction as Fr
import mpmath as mp

mp.mp.dps = 80
K = int(sys.argv[1]) if len(sys.argv) > 1 else 400
roots = mp.polyroots([1, 0, 0, -1, -1], maxsteps=200, extraprec=200)
Q = max((z.real for z in roots if abs(z.imag) < mp.mpf(10)**-50))
sig = max((z for z in roots if z.imag > 0), key=abs)


def ev(t, z):
    return sum(mp.mpf(c.numerator) / c.denominator * z**i for i, c in enumerate(t))


def mulQ(t):  # multiply by Q, using Q^4 = Q + 1
    a, b, c, d = t
    return (d, a + d, b, c)


t = (Fr(1, 2), Fr(0), Fr(0), Fr(0))
seen = {t: 0}
min_margin = mp.inf
max_sig = mp.mpf(0)
first_repeat = None
for k in range(1, K + 1):
    u = mulQ(t)
    v = ev(u, Q)
    f = int(mp.floor(v))
    min_margin = min(min_margin, v - f, f + 1 - v)
    t = (u[0] - f, u[1], u[2], u[3])
    max_sig = max(max_sig, abs(ev(t, sig)))
    if t in seen and first_repeat is None:
        first_repeat = (seen[t], k)
    seen.setdefault(t, k)
print("Q =", mp.nstr(Q, 15), "; |sigma| =", mp.nstr(abs(sig), 12))
print("K =", K, "; distinct carries 2 T^k(1/2), 0 <= k <= K:", len(seen))
print("first repeated orbit point:", first_repeat)
print("max |sigma-image of T^k(1/2)|, k <= K:", mp.nstr(max_sig, 10))
print("closest approach of Q T^k(1/2) to an integer (floor margin):", mp.nstr(min_margin, 6))
