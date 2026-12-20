# Generates the Lean data for PlasticCarry: the carry automaton (the same transition rules as
# sanity/automaton.py) and the 43 witnesses of scripts/witnesses43.txt.  Replicates in exact
# integer arithmetic every check the Lean kernel will run, and fails loudly if any fails.
#
# Usage: python3 -I scripts/gen_data.py scripts/witnesses43.txt scripts/out
import sys, re
import mpmath as mp

mp.mp.dps = 80
r = mp.findroot(lambda x: x**3 - x - 1, 1.3)

def val(t):
    a, b, c = t
    return a + b * r + c * r * r

def mulr(t):
    a, b, c = t
    return (c, a + c, b)

def sub(t, e):
    a, b, c = t
    return (a - e, b, c)

def step_c(c, a):
    return 0 if a == 1 else min(c + 1, 4)

def allowed(c):
    return (0, 1) if c == 4 else (0,)

# ---------------- exact integer bounds, as in Lean ----------------
DN = 10 ** 30
LN = int(mp.floor(r * DN))
UN = LN + 1
assert LN ** 3 - LN * DN ** 2 - DN ** 3 < 0 < UN ** 3 - UN * DN ** 2 - DN ** 3

def loT(v, lo, hi):
    return v * lo if v >= 0 else v * hi

def hiT(v, lo, hi):
    return v * hi if v >= 0 else v * lo

def lbD(t):
    return t[0] * DN ** 2 + loT(t[1], LN * DN, UN * DN) + loT(t[2], LN ** 2, UN ** 2)

def ubD(t):
    return t[0] * DN ** 2 + hiT(t[1], LN * DN, UN * DN) + hiT(t[2], LN ** 2, UN ** 2)

def keep(t):  # Lean `keep`: discards only values certainly outside (-1, 2)
    return (-DN ** 2 < ubD(t)) and (lbD(t) < 2 * DN ** 2)

def succ(st, use_keep):
    cx, cy, cs, D = st
    for ax in allowed(cx):
        for ay in allowed(cy):
            for az in allowed(cs):
                n = sub(mulr(D), ax + ay - az)
                ok = keep(n) if use_keep else (-1 < val(n) < 2)
                if ok:
                    yield (step_c(cx, ax), step_c(cy, ay), step_c(cs, az), n)

start = [(4, 4, 4, (0, 0, 0)), (4, 4, 4, (1, 0, 0))]

def reach(use_keep):
    seen = set(start); fr = list(start)
    while fr:
        nf = []
        for s in fr:
            for n in succ(s, use_keep):
                if n not in seen:
                    seen.add(n); nf.append(n)
        fr = nf
    return seen

seen = reach(False)
assert seen == reach(True), "integer filter differs from the real filter"
alive = set(seen); changed = True
while changed:
    changed = False
    for s in list(alive):
        if not any(n in alive for n in succ(s, True)):
            alive.discard(s); changed = True
dead = seen - alive
depth = {}
def dep(s):
    if s in depth: return depth[s]
    ch = list(succ(s, True))
    d = 0 if not ch else 1 + max(dep(n) for n in ch)
    depth[s] = d; return d
for s in dead: dep(s)
for s in dead:
    for n in succ(s, True):
        assert n in dead and depth[n] < depth[s]
for s in alive:
    for n in succ(s, True):
        assert n in seen

vals43 = sorted(set(s[3] for s in alive), key=val)
D50 = sorted(set(s[3] for s in seen), key=val)
print('states', len(seen), 'live', len(alive), 'dead', len(dead), 'max depth', max(depth.values()),
      'live values', len(vals43), 'all values', len(D50))
assert len(seen) == 1110 and len(alive) == 830 and len(vals43) == 43 and len(D50) == 50

NV = len(D50) + 1  # slot len(D50) = "not in the list"
def key(st):
    cx, cy, cs, D = st
    i = D50.index(D) if D in D50 else len(D50)
    return ((cx * 5 + cy) * 5 + cs) * NV + i
NK = 125 * NV
lab = [0] * NK
for s in alive: lab[key(s)] = 1
for s in dead: lab[key(s)] = 2 + depth[s]
TBL = 0
for k in range(NK):
    assert lab[k] < 16
    TBL |= lab[k] << (4 * k)

# replicate the Lean all-keys check
def decode(k):
    i = k % NV; q = k // NV
    return (q // 25, (q // 5) % 5, q % 5, D50[i] if i < len(D50) else (0, 0, 0))
def labk(k): return (TBL >> (4 * k)) % 16
for k in range(NK):
    l = labk(k)
    if l == 0: continue
    assert k % NV < len(D50)
    s = decode(k)
    assert key(s) == k
    for n in succ(s, True):
        ln = labk(key(n))
        if l == 1: assert ln != 0
        else: assert 2 <= ln < l
    if l == 1: assert s[3] in vals43
for s in start: assert labk(key(s)) != 0

# ---------------- witnesses ----------------
wit = []
for line in open(sys.argv[1]):
    m = re.search(r"D=\s*\(([-\d, ]+)\).*K=\s*(\d+) x=\(([-\d, ]+)\) y=\(([-\d, ]+)\)", line)
    if not m: continue
    D = tuple(map(int, m[1].split(','))); K = int(m[2])
    x = tuple(map(int, m[3].split(','))); y = tuple(map(int, m[4].split(',')))
    wit.append((D, K, x, y))
assert len(wit) == 43 and sorted(w[0] for w in wit) == sorted(vals43)

def validW(t): return 0 <= lbD(t) and ubD(t) < DN ** 2
def stepW(t):
    s = mulr(t); d = lbD(s) // DN ** 2
    return (s[0] - d, s[1], s[2])
witL = []
for D, K, x, y in wit:
    s = tuple(a + b for a, b in zip(x, y))
    f = 1 if val(s) >= 1 else 0
    s = (s[0] - f, s[1], s[2])
    ts = [x, y, s]
    for t in ts: assert validW(t)
    for k in range(K):
        ts = [stepW(t) for t in ts]
        for t in ts: assert validW(t), (D, K, k)
    got = tuple(ts[0][i] + ts[1][i] - ts[2][i] for i in range(3))
    assert got == D, (D, got)
    witL.append((x, y, f, K, D))
witL.sort(key=lambda w: val(w[4]))

def tri(t): return '(%d, %d, %d)' % t

out = sys.argv[2]
with open(out + '/triples43.lean.txt', 'w') as fh:
    fh.write('[' + ', '.join(tri(t) for t in vals43) + ']\n')
with open(out + '/data.lean.txt', 'w') as fh:
    fh.write('def Ln : ℤ := %d\n' % LN)
    fh.write('def Un : ℤ := %d\n' % UN)
    fh.write('def Dn : ℤ := %d\n\n' % DN)
    fh.write('/-- The 50 carry values met by the 1,110 reachable automaton states, by value. -/\n')
    fh.write('def vals50 : List Tri :=\n  [' + ', '.join(tri(t) for t in D50) + ']\n\n')
    fh.write('/-- Labels of the automaton states, 4 bits per key (0 unreachable, 1 live, 2 + d dead\n'
             'within d steps). Generated by scripts/gen_data.py. -/\n')
    fh.write('def TBL : ℕ := 0x%x\n\n' % TBL)
    fh.write('/-- The 43 witnesses `(x, y, f, K, D)`: `x ⊕ y = x + y - f`, carry after `K` ticks `= D`. -/\n')
    fh.write('def witnesses : List (Tri × Tri × ℤ × ℕ × Tri) :=\n  [')
    fh.write(',\n   '.join('(%s, %s, %d, %d, %s)' % (tri(x), tri(y), f, K, tri(D)) for x, y, f, K, D in witL))
    fh.write(']\n')
print('Ln', LN)
print('max witness coord', max(max(abs(c) for c in w[0] + w[1]) for w in witL))
print('all checks pass')
