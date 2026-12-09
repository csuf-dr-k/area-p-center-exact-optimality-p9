"""Tiny expression AST mirrored as Lean `PE` terms (own code)."""
import sympy as sp
class E:
    def __add__(s, o): return Op('add', s, lift(o))
    def __radd__(s, o): return Op('add', lift(o), s)
    def __sub__(s, o): return Op('sub', s, lift(o))
    def __rsub__(s, o): return Op('sub', lift(o), s)
    def __mul__(s, o): return Op('mul', s, lift(o))
    def __rmul__(s, o): return Op('mul', lift(o), s)
    def __neg__(s): return Op('neg', s)
class C(E):
    def __init__(s, v): s.v = sp.Rational(v)
    def pe(s):
        r = s.v
        return '(.cst %d)' % r.p if r.q == 1 else '(.cst ((%d : ℚ) / %d))' % (r.p, r.q)
    def ev(s, env): return s.v
class V(E):
    def __init__(s, i): s.i = i
    def pe(s): return '(.var %d)' % s.i
    def ev(s, env): return env[s.i]
class Op(E):
    def __init__(s, op, *a): s.op = op; s.a = a
    def pe(s): return '(.%s %s)' % (s.op, ' '.join(x.pe() for x in s.a))
    def ev(s, env):
        v = [x.ev(env) for x in s.a]
        if s.op == 'add': return v[0] + v[1]
        if s.op == 'sub': return v[0] - v[1]
        if s.op == 'mul': return v[0] * v[1]
        if s.op == 'neg': return -v[0]
        if s.op == 'sq': return v[0] ** 2
        if s.op == 'inv': return 1 / v[0]
def lift(o): return o if isinstance(o, E) else C(o)
def sq(x): return Op('sq', x)
def inv(x): return Op('inv', x)
def div(x, y): return Op('mul', x, inv(y))
def orient(a, b, c): return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])
def sqd(u, v): return sq(u[0] - v[0]) + sq(u[1] - v[1])
def circ(p, q, r):
    """circumcenter coordinates, mirroring the Lean definition `circ`."""
    D = 2 * ((q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0]))
    A = (sq(q[0]) + sq(q[1])) - (sq(p[0]) + sq(p[1]))
    B = (sq(r[0]) + sq(r[1])) - (sq(p[0]) + sq(p[1]))
    Nx = A * (r[1] - p[1]) - B * (q[1] - p[1])
    Ny = (q[0] - p[0]) * B - (r[0] - p[0]) * A
    return (div(Nx, D), div(Ny, D))

def vars_of(e):
    if isinstance(e, V): return {e.i}
    if isinstance(e, Op):
        s = set()
        for x in e.a: s |= vars_of(x)
        return s
    return set()
