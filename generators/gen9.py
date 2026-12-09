"""Untrusted certificate generator for the p = 9 far-field checker P9X (parts/H_loc.lean + H_locC.lean.part).

Adapted (own code) from Research/AttainmentP8/generators/gen8.py (2026-12-05): nine facilities, 18 coordinates,
all nine facilities anchored (anchor (i/2, j/2), label 3i+j, = P9X.ancN), threshold Ln/Ld = 0.230636927820
(= P9.Ln / P9.Ld), acceptance instructions ('R', 0) = box inside the near-field box NB in anchor labels
(mirror of P9.accNB) and ('R', 1) = facility-4 box strictly below the diagonal (mirror of P9.accSym); no radial
leaves.  Every emitted instruction is verified here in exact integer arithmetic by a port of the Lean checker;
the Lean kernel re-verifies everything.  Floating point is used only to *find* instructions.  The tree follows
the split coordinates recorded by the C++ engine discovery/loc9t (trace=FILE); where the exact node test cannot
close a node that the C++ engine closed, it falls back to its own splits (exact lookahead, GEN8_LOOK as in gen8).

usage: python3 -I gen9.py trace.txt roots.jsonl ids(comma list|all) nproc out.pkl
env:   GEN9_OUTDIR=DIR (one pickle per subtree), GEN9_NOLOOK=1 (widest-coordinate fallback)
"""
import sys, os, json, math, time, pickle, itertools
import numpy as np
from scipy.optimize import linprog
from multiprocessing import Pool

P = 9; N = 18
SC = 1 << 30; UU = 2 * SC; SA = 1048576
Ln, Ld = 230636927820, 10 ** 12                   # threshold L = Ln/Ld, L^2 >= t* + 1e-20 (= P9.Ln, P9.Ld)
T = Ln * Ln * SC * SC; D = Ld * Ld; Tn = Ln * Ln; Td = Ld * Ld
ANCN = [(i * SC // 2, j * SC // 2) for i in range(3) for j in range(3)]   # = P9X.ancN
_NB = json.load(open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'discovery', 'data', 'nb_anchor_int.json')))
NBLO, NBHI = _NB['lo'], _NB['hi']                 # = P9.nbN in anchor labels (P9.lab)
def accNB(B): return all(NBLO[2 * a] <= B[a][0] and B[a][1] <= NBHI[2 * a] and NBLO[2 * a + 1] <= B[a][2] and B[a][3] <= NBHI[2 * a + 1] for a in range(P))
def accSym(B): return B[4][3] < B[4][0]

# ------------------------------------------------------------------ exact checks (ports of P9X, as gen8 ports P8Loc)
def gapN(a, b0, b1): return max(max(a - b1, 0), max(b0 - a, 0))
def minSqN(px, py, b): return gapN(px, b[0], b[1]) ** 2 + gapN(py, b[2], b[3]) ** 2
def farN(px, py, b): return T < D * minSqN(px, py, b)
def inQN(px, py): return 0 <= px <= SC and 0 <= py <= SC
def allFar(B, px, py): return all(farN(px, py, B[f]) for f in range(P))
def othersFar(B, i, px, py): return all(f == i or farN(px, py, B[f]) for f in range(P))
def conValid(b, px, py, nb):
    dxm = gapN(px, b[0], b[1]); dym = gapN(py, b[2], b[3]); sub = lambda a, c: max(a - c, 0)
    c1 = (nb[0] <= b[0]) or (nb[0] <= px and T <= D * (sub(px, nb[0]) ** 2 + dym ** 2))
    c2 = (b[1] <= nb[1]) or (px <= nb[1] and T <= D * (sub(nb[1], px) ** 2 + dym ** 2))
    c3 = (nb[2] <= b[2]) or (nb[2] <= py and T <= D * (sub(py, nb[2]) ** 2 + dxm ** 2))
    c4 = (b[3] <= nb[3]) or (py <= nb[3] and T <= D * (sub(nb[3], py) ** 2 + dxm ** 2))
    return c1 and c2 and c3 and c4
def emptyN(b): return b[1] < b[0] or b[3] < b[2]
def ancFar(k, b): return farN(ANCN[k][0], ANCN[k][1], b)
def boxSub(A, B): return all(B[f][0] <= A[f][0] and A[f][1] <= B[f][1] and B[f][2] <= A[f][2] and A[f][3] <= B[f][3] for f in range(P))

# ------------------------------------------------------------------ exact Lagrangian leaf (port of witF / leafF)
def tdiv(a, b):
    if b == 0: return 0
    q = abs(a) // abs(b)
    return q if (a >= 0) == (b > 0) or a == 0 else -q
def cenC(B, i): f, c = divmod(i, 2); return (B[f][0] + B[f][1]) if c == 0 else (B[f][2] + B[f][3])
def wdC(B, i): f, c = divmod(i, 2); return (B[f][1] - B[f][0]) if c == 0 else (B[f][3] - B[f][2])
def coef(entries):
    v = [0] * N
    for i, x in entries: v[i] += x
    return v
def wit(B, ct):
    kind, fa, fb, fc, side, own, mu = ct; S = SA; Uz = UU
    cz = lambda m, c: cenC(B, 2 * m + c)
    if kind == 0:
        return [S * Uz * (side % 2), S * Uz * (side // 2)], [[0] * N, [0] * N]
    if kind == 1:
        xa, ya, xb, yb = cz(fa, 0), cz(fa, 1), cz(fb, 0), cz(fb, 1); Y = Uz * side
        num = (xb * xb + (Y - yb) ** 2) - (xa * xa + (Y - ya) ** 2); dx = xb - xa; den = 2 * dx; q = den * dx
        A0 = coef([(2 * fa, tdiv((num - xa * den) * S, q)), (2 * fa + 1, tdiv((Y - ya) * den * S, q)),
                   (2 * fb, tdiv((xb * den - num) * S, q)), (2 * fb + 1, tdiv((yb - Y) * den * S, q))])
        return [tdiv(num * S, den), Y * S], [A0, [0] * N]
    if kind == 2:
        xa, ya, xb, yb = cz(fa, 0), cz(fa, 1), cz(fb, 0), cz(fb, 1); X = Uz * side
        num = (yb * yb + (X - xb) ** 2) - (ya * ya + (X - xa) ** 2); dy = yb - ya; den = 2 * dy; q = den * dy
        A1 = coef([(2 * fa, tdiv((X - xa) * den * S, q)), (2 * fa + 1, tdiv((num - ya * den) * S, q)),
                   (2 * fb, tdiv((xb - X) * den * S, q)), (2 * fb + 1, tdiv((yb * den - num) * S, q))])
        return [X * S, tdiv(num * S, den)], [[0] * N, A1]
    xa, ya, xb, yb, xc, yc = cz(fa, 0), cz(fa, 1), cz(fb, 0), cz(fb, 1), cz(fc, 0), cz(fc, 1)
    m11, m12, m21, m22 = xb - xa, yb - ya, xc - xa, yc - ya
    Dt = m11 * m22 - m12 * m21; R1 = (xb * xb + yb * yb) - (xa * xa + ya * ya); R2 = (xc * xc + yc * yc) - (xa * xa + ya * ya)
    Px = R1 * m22 - R2 * m12; Py = m11 * R2 - m21 * R1; D2 = 2 * Dt; E = D2 * Dt
    ax, ay, bx, bY, cx, cy = xa * D2 - Px, ya * D2 - Py, xb * D2 - Px, yb * D2 - Py, xc * D2 - Px, yc * D2 - Py
    ua = m22 - m12; va = m11 - m21
    A0 = coef([(2 * fa, tdiv(-(ua * ax * S), E)), (2 * fa + 1, tdiv(-(ua * ay * S), E)), (2 * fb, tdiv(m22 * bx * S, E)),
               (2 * fb + 1, tdiv(m22 * bY * S, E)), (2 * fc, tdiv(-(m12 * cx * S), E)), (2 * fc + 1, tdiv(-(m12 * cy * S), E))])
    A1 = coef([(2 * fa, tdiv(-(va * ax * S), E)), (2 * fa + 1, tdiv(-(va * ay * S), E)), (2 * fb, tdiv(-(m21 * bx * S), E)),
               (2 * fb + 1, tdiv(-(m21 * bY * S), E)), (2 * fc, tdiv(m11 * cx * S, E)), (2 * fc + 1, tdiv(m11 * cy * S, E))])
    return [tdiv(Px * S, D2), tdiv(Py * S, D2)], [A0, A1]
def absW(f, B): return sum(abs(f[i]) * wdC(B, i) for i in range(N))
def contact_data(B, ct):
    V, A = wit(B, ct); own = ct[5]
    alpha = lambda m, c: V[c] - SA * cenC(B, 2 * m + c)
    def gZ(m):
        a0, a1 = alpha(m, 0), alpha(m, 1)
        L0 = [A[0][i] - (SA if i == 2 * m else 0) for i in range(N)]; L1 = [A[1][i] - (SA if i == 2 * m + 1 else 0) for i in range(N)]
        return [2 * (a0 * L0[i] + a1 * L1[i]) for i in range(N)]
    CZ = lambda m: alpha(m, 0) ** 2 + alpha(m, 1) ** 2
    aw0, aw1 = absW(A[0], B), absW(A[1], B)
    gapZ = lambda m, c: max(0, abs(alpha(m, c)) - ((aw0 if c == 0 else aw1) + SA * wdC(B, 2 * m + c)))
    inq = (0 <= V[0] - aw0 and V[0] + aw0 <= SA * UU and 0 <= V[1] - aw1 and V[1] + aw1 <= SA * UU)
    go = gZ(own); Co = CZ(own); hiq = Co + absW(go, B)
    Dl = []
    for m in range(P):
        if m == own: Dl.append(0); continue
        if hiq <= gapZ(m, 0) ** 2 + gapZ(m, 1) ** 2: Dl.append(0); continue
        gm = gZ(m); Dl.append(Co - CZ(m) + absW([go[i] - gm[i] for i in range(N)], B))
    return inq, Co, max(Dl), go
def leafOK(B, cs):
    tot = 0; G = [0] * N; M = 0
    for ct in cs:
        inq, Co, Dl, go = contact_data(B, ct)
        if not inq: return False
        mu = ct[6]; tot += mu * (Co - Dl); M += mu
        for i in range(N): G[i] += mu * go[i]
    return M * (SA * UU) ** 2 * Tn < (tot - absW(G, B)) * Td

PR = list(itertools.combinations(range(P), 2)); TR = list(itertools.combinations(range(P), 3))
def candidates(F):
    cs = []
    def nearest(p):
        d = np.sqrt(((F - p) ** 2).sum(1)); return d, d.min()
    for side, (x, y) in enumerate([(0, 0), (1, 0), (0, 1), (1, 1)]):
        d, dm = nearest(np.array([x, y])); cs.append(((0, 0, 0, 0, side, int(np.argmin(d)), 0), dm))
    for i, j in PR:
        (x1, y1), (x2, y2) = F[i], F[j]
        for yb in (0, 1):
            if abs(x2 - x1) > 1e-12:
                xs = ((x2 ** 2 + (yb - y2) ** 2) - (x1 ** 2 + (yb - y1) ** 2)) / (2 * (x2 - x1))
                if 0 < xs < 1:
                    d, dm = nearest(np.array([xs, yb]))
                    if d[i] <= dm + 1e-9: cs.append(((1, i, j, 0, yb, i, 0), dm))
        for xb in (0, 1):
            if abs(y2 - y1) > 1e-12:
                ys = (((xb - x2) ** 2 + y2 ** 2) - ((xb - x1) ** 2 + y1 ** 2)) / (2 * (y2 - y1))
                if 0 < ys < 1:
                    d, dm = nearest(np.array([xb, ys]))
                    if d[i] <= dm + 1e-9: cs.append(((2, i, j, 0, xb, i, 0), dm))
    for i, j, k in TR:
        A = np.array([F[j] - F[i], F[k] - F[i]]) * 2; b = np.array([F[j] @ F[j] - F[i] @ F[i], F[k] @ F[k] - F[i] @ F[i]])
        if abs(np.linalg.det(A)) > 1e-12:
            p = np.linalg.solve(A, b)
            if 0 < p[0] < 1 and 0 < p[1] < 1:
                d, dm = nearest(p)
                if d[i] <= dm + 1e-9: cs.append(((3, i, j, k, 0, i, 0), dm))
    return cs
def try_leaf(B, dmin=Ln / Ld - 0.025, MUS=2 ** 32):
    lo = np.array([B[i // 2][0 if i % 2 == 0 else 2] for i in range(N)]) / SC
    hi = np.array([B[i // 2][1 if i % 2 == 0 else 3] for i in range(N)]) / SC
    F = ((lo + hi) / 2).reshape(P, 2)
    rows = []
    for ct, dm in candidates(F):
        if dm < dmin: continue
        inq, Co, Dl, go = contact_data(B, ct)
        if inq: rows.append((ct, Co, Dl, go))
    if not rows: return None
    w = np.array([wdC(B, i) for i in range(N)], float) / UU
    K = len(rows); sc = float(SA * UU) ** 2; Tf = Tn / Td
    scale = max(1e-12, float(w.max()) ** 2)
    Cv = np.array([(r[1] - r[2]) / sc - Tf for r in rows]) / scale
    G = np.array([[x * UU / sc for x in r[3]] for r in rows])
    c = np.r_[-Cv, w / scale]; Aub = np.r_[np.c_[G.T, -np.eye(N)], np.c_[-G.T, -np.eye(N)]]
    res = linprog(c, A_ub=Aub, b_ub=np.zeros(2 * N), A_eq=np.r_[np.ones(K), np.zeros(N)][None], b_eq=[1],
                  bounds=[(0, None)] * (K + N), method='highs',
                  options=dict(primal_feasibility_tolerance=1e-10, dual_feasibility_tolerance=1e-10))
    if res.status != 0: return None
    mu = np.round(res.x[:K] * MUS).astype(np.int64)
    cs = [tuple(list(r[0][:6]) + [int(m)]) for r, m in zip(rows, mu) if m > 0]
    if cs and len(cs) < 256 and leafOK(B, cs): return cs
    return None

# ------------------------------------------------------------------ float heuristics
L2e = (Ln / Ld) ** 2 * (1 + 1e-9)
OFF = [1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2]
ANGS = np.c_[np.cos(np.arange(16) * np.pi / 8), np.sin(np.arange(16) * np.pi / 8)]
GRID = np.array([(i / 20, j / 20) for i in range(21) for j in range(21)])
def vertsF(F):
    out = [(0, 0), (1, 0), (0, 1), (1, 1)]
    for i in range(P):
        for j in range(i + 1, P):
            (x1, y1), (x2, y2) = F[i], F[j]; nx = 2 * (x2 - x1); ny = 2 * (y2 - y1); c = x2 * x2 + y2 * y2 - x1 * x1 - y1 * y1
            for xv in (0, 1):
                if abs(ny) > 1e-14:
                    t = (c - nx * xv) / ny
                    if 0 <= t <= 1: out.append((xv, t))
            for yv in (0, 1):
                if abs(nx) > 1e-14:
                    t = (c - ny * yv) / nx
                    if 0 <= t <= 1: out.append((t, yv))
            for k in range(j + 1, P):
                (x3, y3) = F[k]; m = np.array([[x2 - x1, y2 - y1], [x3 - x1, y3 - y1]]) * 2
                r = np.array([x2 * x2 + y2 * y2 - x1 * x1 - y1 * y1, x3 * x3 + y3 * y3 - x1 * x1 - y1 * y1])
                d = m[0, 0] * m[1, 1] - m[0, 1] * m[1, 0]
                if abs(d) > 1e-14:
                    p = ((r[0] * m[1, 1] - m[0, 1] * r[1]) / d, (m[0, 0] * r[1] - m[1, 0] * r[0]) / d)
                    if 0 <= p[0] <= 1 and 0 <= p[1] <= 1: out.append(p)
    return np.array(out)
def samplesF(B):
    F = np.array([((b[0] + b[1]) / 2 / SC, (b[2] + b[3]) / 2 / SC) for b in B]); V = vertsF(F)
    d = np.sqrt(((V[:, None, :] - F[None]) ** 2).sum(2)).min(1); V = V[d >= Ln / Ld - 0.03]
    pts = [GRID, V] + [(V[:, None, :] + o * ANGS[None]).reshape(-1, 2) for o in OFF]
    Pt = np.clip(np.vstack(pts), 0, 1)
    return np.unique(np.round(Pt * SC).astype(np.int64), axis=0)
def md2F(Pt, B):
    out = np.empty((len(Pt), P))
    for f, b in enumerate(B):
        dx = np.maximum(0, np.maximum(b[0] - Pt[:, 0], Pt[:, 0] - b[1])).astype(float)
        dy = np.maximum(0, np.maximum(b[2] - Pt[:, 1], Pt[:, 1] - b[3])).astype(float)
        out[:, f] = (dx * dx + dy * dy) / SC / SC
    return out
def disk_nb(px, py, b):
    """float disk bounds of box b around (px, py) (integers), rounded outward"""
    x, y = px / SC, py / SC
    dym = max(0, b[2] / SC - y, y - b[3] / SC); dxm = max(0, b[0] / SC - x, x - b[1] / SC)
    if dym * dym >= L2e or dxm * dxm >= L2e: return None
    rx = math.sqrt(L2e - dym * dym); ry = math.sqrt(L2e - dxm * dxm)
    return [math.floor((x - rx) * SC) - 2, math.ceil((x + rx) * SC) + 2, math.floor((y - ry) * SC) - 2, math.ceil((y + ry) * SC) + 2]
SIGF = float(os.environ.get('GEN8_SIGF', '0.02'))     # contraction significance (fraction of the box width)
AGGR = False                                     # aggressive retry (any improvement counts, all witnesses, more rounds)
def significant(b, nb, side):
    w = (b[1] - b[0]) if side < 2 else (b[3] - b[2])
    if AGGR: return abs(nb[side] - b[side]) >= 1
    return abs(nb[side] - b[side]) >= max(108, SIGF * w)

# ------------------------------------------------------------------ node test (exact instructions)
RETRY = False
LOOK = not os.environ.get('GEN9_NOLOOK')    # exact lookahead split at fallback nodes (gen8's GEN8_LOOK=1)
def close_node(B, want_leaf):
    ins = []; B = list(B)
    for rnd in range(40 if AGGR else 12):
        changed = False
        if accSym(B): ins.append(('R', 1)); return ins, True, B
        if accNB(B): ins.append(('R', 0)); return ins, True, B
        for k in range(P):                       # anchors
            b = B[k]
            if ancFar(k, b): ins.append(('N', k)); return ins, True, B
            nb = disk_nb(ANCN[k][0], ANCN[k][1], b)
            if nb is None: continue
            new = [max(b[0], nb[0]), min(b[1], nb[1]), max(b[2], nb[2]), min(b[3], nb[3])]
            new = tuple(new[s] if significant(b, new, s) else b[s] for s in range(4))
            if new != tuple(b) and conValid(b, ANCN[k][0], ANCN[k][1], new):
                ins.append(('A', k, new)); B[k] = new; changed = True
                if emptyN(new): ins.append(('E', k)); return ins, True, B
        Pt = samplesF(B); Dm = md2F(Pt, B)
        far = (Dm > L2e).all(1)
        for c in (np.where(far)[0] if AGGR else np.where(far)[0][:20]):
            px, py = int(Pt[c, 0]), int(Pt[c, 1])
            if inQN(px, py) and allFar(B, px, py): ins.append(('W', px, py)); return ins, True, B
        close = Dm <= L2e; single = close.sum(1) == 1
        for f in range(P):
            idx = np.where(single & close[:, f])[0]
            if len(idx) == 0: continue
            b = B[f]
            xs = Pt[idx, 0] / SC; ys = Pt[idx, 1] / SC
            dym = np.maximum(0, np.maximum(b[2] / SC - ys, ys - b[3] / SC)); dxm = np.maximum(0, np.maximum(b[0] / SC - xs, xs - b[1] / SC))
            rx = np.sqrt(np.maximum(0, L2e - dym * dym)); ry = np.sqrt(np.maximum(0, L2e - dxm * dxm))
            cand = [np.argmax(xs - rx), np.argmin(xs + rx), np.argmax(ys - ry), np.argmin(ys + ry)]
            for side in range(4):
                s = idx[cand[side]]; px, py = int(Pt[s, 0]), int(Pt[s, 1])
                nb = disk_nb(px, py, B[f])
                if nb is None: continue
                new = list(B[f])
                if side == 0: new[0] = max(B[f][0], nb[0])
                if side == 1: new[1] = min(B[f][1], nb[1])
                if side == 2: new[2] = max(B[f][2], nb[2])
                if side == 3: new[3] = min(B[f][3], nb[3])
                new = tuple(new)
                if new == tuple(B[f]) or not significant(B[f], new, side): continue
                if inQN(px, py) and othersFar(B, f, px, py) and conValid(B[f], px, py, new):
                    ins.append(('C', f, px, py, new)); B[f] = new; changed = True
                    if emptyN(new): ins.append(('E', f)); return ins, True, B
        if not changed: break
    if want_leaf:
        cs = try_leaf(B)
        if cs: ins.append(('L', cs)); return ins, True, B
    return ins, False, B

def parse_trace(s):
    toks = s.split()
    out = []
    for t in toks:
        if t[0] == 'S':
            q, v = t[1:].split(':'); out.append(('S', int(q), float(v)))
        elif t == 'CAPPED': raise RuntimeError('C++ subtree capped')
        else: out.append((t,))
    return out
def skip(tr, pos):
    """skip the subtree starting at tr[pos]; return position after it"""
    if tr[pos][0] == 'S': return skip(tr, skip(tr, pos + 1))
    return pos + 1
def split_box(B, q, m):
    f, a = divmod(q, 2); b = B[f]
    lo, hi = (b[0], b[1]) if a == 0 else (b[2], b[3])
    if not (lo < m < hi): m = (lo + hi) // 2
    b1 = list(B); b2 = list(B)
    if a == 0: b1[f] = (lo, m, b[2], b[3]); b2[f] = (m, hi, b[2], b[3])
    else: b1[f] = (b[0], b[1], lo, m); b2[f] = (b[0], b[1], m, hi)
    return f, a, m, b1, b2

class Gen:
    def __init__(self, tr): self.tr = tr; self.ins = []; self.st = {'nodes': 0, 'fallback': 0, 'guided': 0}
    def solve(self, B, pos, depth=0):
        """pos: index into trace for this node, or None (unguided)"""
        self.st['nodes'] += 1
        tok = self.tr[pos] if pos is not None else None
        want_leaf = tok is None or tok[0] in ('G',) or depth > 0 and tok is None
        pre, ok, B = close_node(B, want_leaf=(tok is None or tok[0] == 'G'))
        if not ok and RETRY and tok is not None and tok[0] in ('W', 'E', 'G', 'N'):
            # the C++ engine closed this node but the standard exact test did not: retry aggressively
            global AGGR
            AGGR = True
            try:
                pre2, ok, B = close_node(B, want_leaf=True)
            finally:
                AGGR = False
            pre = pre + pre2; self.st['retry'] = self.st.get('retry', 0) + 1
            if ok: self.st['retry_ok'] = self.st.get('retry_ok', 0) + 1
        self.ins.extend(pre)
        for I in pre: self.st[I[0]] = self.st.get(I[0], 0) + 1
        nxt = None
        if ok:
            return skip(self.tr, pos) if pos is not None else None
        if depth > 200: raise RuntimeError('too deep')
        if tok is not None and tok[0] == 'S':
            self.st['guided'] += 1
            f, a, m, b1, b2 = split_box(B, tok[1], int(round(tok[2] * SC)))
            self.ins.append(('S', f, a, m)); self.st['S'] = self.st.get('S', 0) + 1
            p = self.solve(b1, pos + 1, depth + 1)
            p = self.solve(b2, p, depth + 1)
            return p
        # C++ closed this node (or no guidance) but the exact test did not: unguided split, widest coordinate
        # (GEN8_LOOK=1: exact lookahead over the coordinates of width >= 10% of the widest, as loc8r's look16)
        if tok is not None: self.st['fallback'] += 1
        wd = lambda i: (B[i // 2][1] - B[i // 2][0]) if i % 2 == 0 else (B[i // 2][3] - B[i // 2][2])
        q = max(range(N), key=wd)
        if LOOK and wd(q) > 1:
            wmax = wd(q); best = None
            for qq in sorted(range(N), key=lambda i: -wd(i)):
                if wd(qq) < 0.1 * wmax or wd(qq) < 2: break
                b = B[qq // 2]; lo, hi = (b[0], b[1]) if qq % 2 == 0 else (b[2], b[3])
                _, _, _, c1, c2 = split_box(B, qq, (lo + hi) // 2)
                sc = 0; vol = 0.0
                for c in (c1, c2):
                    _, okc, cb = close_node(c, want_leaf=True)
                    sc += okc
                    vol += sum(math.log(max(1, (cb[k][1] - cb[k][0]) * (cb[k][3] - cb[k][2]))) for k in range(P)) if not okc else 0.0
                key = (sc, -vol)
                if best is None or key > best[0]: best = (key, qq)
            q = best[1]; self.st['look'] = self.st.get('look', 0) + 1
        b = B[q // 2]; lo, hi = (b[0], b[1]) if q % 2 == 0 else (b[2], b[3])
        f, a, m, b1, b2 = split_box(B, q, (lo + hi) // 2)
        self.ins.append(('S', f, a, m)); self.st['S'] = self.st.get('S', 0) + 1
        self.solve(b1, None, depth + 1); self.solve(b2, None, depth + 1)
        return skip(self.tr, pos) if pos is not None else None

def run_one(args):
    sid, root, trace = args
    sys.setrecursionlimit(100000)
    g = Gen(parse_trace(trace)); t0 = time.time()
    try:
        end = g.solve(root, 0)
        g.st['complete'] = end == len(g.tr)
    except Exception as e:
        g.st['error'] = str(e)
    g.st['sec'] = round(time.time() - t0, 1)
    return sid, root, g.ins, g.st

def int_box(lo, hi):
    return [(math.floor(lo[2 * f] * SC), math.ceil(hi[2 * f] * SC), math.floor(lo[2 * f + 1] * SC), math.ceil(hi[2 * f + 1] * SC)) for f in range(P)]

if __name__ == '__main__':
    trfile, rootsfile, ids, npr, out = sys.argv[1:6]
    traces = {}
    for ln in open(trfile):
        sid, rest = (ln.rstrip('\n') + ' ').split(' ', 1); traces[int(sid)] = rest.strip()
    roots = {}
    rows = [json.loads(l) for l in open(rootsfile)]
    for r in rows:
        k = r['i']
        roots[k] = [tuple(b) for b in r['exact']] if 'exact' in r else int_box(r['lo'], r['hi'])
    ids = sorted(traces) if ids == 'all' else [int(x) for x in ids.split(',')]
    jobs = [(i, roots[i], traces[i]) for i in ids]
    res = {}; t0 = time.time(); tot = {}
    outdir = os.environ.get('GEN9_OUTDIR')
    with Pool(int(npr)) as pool:
        for sid, root, ins, st in pool.imap_unordered(run_one, jobs):
            if outdir:
                pickle.dump({sid: (root, ins, st)}, open(os.path.join(outdir, '%d.pkl' % sid), 'wb'))
                res[sid] = (root, None, st)
            else:
                res[sid] = (root, ins, st)
            for k, v in st.items():
                if isinstance(v, (int, float)) and not isinstance(v, bool): tot[k] = tot.get(k, 0) + v
            print('sub', sid, st, flush=True)
    pickle.dump(res, open(out, 'wb'))
    print('TOTAL', tot, 'wall', round(time.time() - t0))
