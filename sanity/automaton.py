"""Independent check outside Lean of statement 2 (the 43 carries of the plastic number).

The carry after K ticks satisfies D_0 = floor(x + y) and D_(K+1) = rho D_K - e_K, where
e_K = (digit of x) + (digit of y) - (digit of x + y mod 1). A state is (cx, cy, cs, D): for each
of x, y and x + y mod 1, the ticks since its last digit 1 (capped at 4; a digit 1 needs at least
four 0s before it, since the expansion of 1 in base rho is 10001), and D as an integer triple
(a, b, c) for a + b rho + c rho^2. Carries lie in (-1, 2). States with no infinite continuation
are pruned (greatest fixed point). This is a separate implementation from scripts/gen_data.py
(which certifies a rank function for the Lean kernel instead of pruning), in 60-digit floating
point. It also checks the description of the 43 values as 0, +-rho^m or +-(rho^m + rho^n).

Usage: python3 -I sanity/automaton.py
"""
import itertools
import mpmath as mp

mp.mp.dps = 60
r = mp.findroot(lambda x: x**3 - x - 1, 1.3)


def val(t):
    a, b, c = t
    return a + b * r + c * r * r


def mulr(t):  # multiply by rho, using rho^3 = rho + 1
    a, b, c = t
    return (c, a + c, b)


def sub(t, e):
    a, b, c = t
    return (a - e, b, c)


def step_c(c, a):
    return 0 if a == 1 else min(c + 1, 4)


def allowed(c):
    return (0, 1) if c == 4 else (0,)


def succ(st):
    cx, cy, cs, D = st
    for ax in allowed(cx):
        for ay in allowed(cy):
            for az in allowed(cs):
                n = sub(mulr(D), ax + ay - az)
                if -1 < val(n) < 2:
                    yield (step_c(cx, ax), step_c(cy, ay), step_c(cs, az), n)


start = [(4, 4, 4, (0, 0, 0)), (4, 4, 4, (1, 0, 0))]
seen = set(start)
fr = list(start)
while fr:
    nf = []
    for s in fr:
        for n in succ(s):
            if n not in seen:
                seen.add(n)
                nf.append(n)
    fr = nf
alive = set(seen)
changed = True
while changed:
    changed = False
    for s in list(alive):
        if not any(n in alive for n in succ(s)):
            alive.discard(s)
            changed = True
R = set(x for x in start if x in alive)
fr = list(R)
while fr:
    nf = []
    for s in fr:
        for n in succ(s):
            if n in alive and n not in R:
                R.add(n)
                nf.append(n)
    fr = nf
vals = sorted(set(s[3] for s in R), key=val)
print("reachable states", len(seen), "; with an infinite continuation", len(alive),
      "; live and reachable", len(R), "; distinct carries", len(vals))
print("least carry", mp.nstr(val(vals[0]), 12), "; greatest carry", mp.nstr(val(vals[-1]), 12))

# compare with the list plasticCarryTriples of Challenge.lean
src = open("Challenge.lean", encoding="utf-8").read() if __import__("os").path.exists("Challenge.lean") \
    else open("../Challenge.lean", encoding="utf-8").read()
block = src[src.index("def plasticCarryTriples"):src.index("end PlasticCarry")]
import re
listed = [tuple(int(v) for v in m) for m in re.findall(r"\((-?\d+), (-?\d+), (-?\d+)\)", block)]
print("plasticCarryTriples has", len(listed), "triples; equal to the automaton's set:", set(listed) == set(vals),
      "; listed in increasing order of value:", listed == vals)

# description: 0, +-rho^m, +-(rho^m + rho^n), exponents from 2 down to -13
pw = {m: r**m for m in range(-13, 3)}
def describe(t):
    v = val(t)
    if abs(v) < mp.mpf(10)**-40:
        return "0"
    for sgn in (1, -1):
        for m in pw:
            if abs(v - sgn * pw[m]) < mp.mpf(10)**-40:
                return "%srho^%d" % ("+" if sgn > 0 else "-", m)
        for m, n in itertools.combinations_with_replacement(sorted(pw), 2):
            if m != n and abs(v - sgn * (pw[m] + pw[n])) < mp.mpf(10)**-40:
                return "%s(rho^%d + rho^%d)" % ("+" if sgn > 0 else "-", n, m)
    return None
desc = [describe(t) for t in vals]
print("every carry is 0, +-rho^m or +-(rho^m + rho^n) with -13 <= m, n <= 2:", all(desc))
for t, d in zip(vals, desc):
    print("  %-14s %+.12f  %s" % (str(t), float(val(t)), d))
