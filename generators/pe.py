"""Serialize sympy polynomials as Lean `PE` terms (own code)."""
import sympy as sp

def q(r):
    r = sp.Rational(r)
    if r.q == 1: return '(%d : ℚ)' % r.p
    return '((%d : ℚ) / %d)' % (r.p, r.q)

def mono(coeff, powers, varidx):
    """coeff * prod var^e ; returns PE string."""
    factors = []
    for v, e in powers:
        for _ in range(e): factors.append('(.var %d)' % varidx[v])
    if not factors: return '(.cst %s)' % q(coeff)
    t = factors[0]
    for f in factors[1:]: t = '(.mul %s %s)' % (t, f)
    if coeff == 1: return t
    if coeff == -1: return '(.neg %s)' % t
    return '(.mul (.cst %s) %s)' % (q(coeff), t)

def pe(expr, gens, varidx):
    P = sp.Poly(sp.expand(expr), *gens)
    terms = P.terms()
    if not terms: return '(.cst 0)'
    parts = [mono(c, list(zip(gens, m)), varidx) for m, c in terms]
    # balanced sum to keep depth small
    while len(parts) > 1:
        nxt = []
        for i in range(0, len(parts) - 1, 2): nxt.append('(.add %s %s)' % (parts[i], parts[i + 1]))
        if len(parts) % 2: nxt.append(parts[-1])
        parts = nxt
    return parts[0]
