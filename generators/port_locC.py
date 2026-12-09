"""Port Research/AttainmentP8/parts/P8LocC.lean.part (compact certificate decoder, P8X) to P9X:
8 -> 9 facilities, anchors Fin 9 (no castSucc), 4-bit facility fields, indexed acceptance hook
`acc : ℕ → Box9 → Bool` with soundness hypothesis `hacc` in place of the region list.
usage: python3 -I port_locC.py [src] [out]"""
import sys, re
src = sys.argv[1] if len(sys.argv) > 1 else '../../AttainmentP8/parts/P8LocC.lean.part'
out = sys.argv[2] if len(sys.argv) > 2 else '../parts/H_locC.lean.part'
t = open(src).read()


def rep(a, b, n=1):
    global t
    assert t.count(a) == n, (t.count(a), a[:80])
    t = t.replace(a, b)


rep('''* tag 9, contraction of facility `i` with sample point `(px, py)`: fields `i` (3 bits at 4), side (2 bits at 7),
  `px`, `py`, new value (32 bits at 9, 41, 73);
* tag 10, anchor contraction of facility `k < 7`: fields `k` (3 bits at 4), side (2 bits at 7), new value
  (32 bits at 9).''', '''* tag 9, contraction of facility `i` with sample point `(px, py)`: fields `i` (4 bits at 4), side (2 bits at 8),
  `px`, `py`, new value (32 bits at 10, 42, 74);
* tag 10, anchor contraction of facility `k`: fields `k` (4 bits at 4), side (2 bits at 8), new value
  (32 bits at 10).''')
rep('# Part C: compact certificate encoding (2026-12-03, size reduction)',
    '# Part C: compact certificate encoding (ported from the p = 8 checker `P8LocC`)')
rep('''  | 9 => .I (.C (fac (fld3 n 4)) (fld n 9) (fld n 41)
            (setSide (B.get (fac (fld3 n 4))) (Nat.land (Nat.shiftRight n 7) 3) (fld n 73)))
  | 10 => .A (anc (fld3 n 4)) (setSide (B.get (anc (fld3 n 4)).castSucc) (Nat.land (Nat.shiftRight n 7) 3) (fld n 9))''',
    '''  | 9 => .I (.C (fac (fld4 n 4)) (fld n 10) (fld n 42)
            (setSide (B.get (fac (fld4 n 4))) (Nat.land (Nat.shiftRight n 8) 3) (fld n 74)))
  | 10 => .A (anc (fld4 n 4)) (setSide (B.get (anc (fld4 n 4))) (Nat.land (Nat.shiftRight n 8) 3) (fld n 10))''')
rep('  | .R j, B => regOK regs j B', '  | .R j, B => acc j B')
rep('(regs : List Box8) (hregs : ∀ R ∈ regs, Good Ln Ld Goal R)',
    '(acc : ℕ → Box9 → Bool) (hacc : ∀ j B, acc j B = true → Good Ln Ld Goal B)', 2)
t = re.sub(r'\bhregs\b', 'hacc', t)
t = re.sub(r'\bregs\b', 'acc', t)
t = t.replace('(acc : List Box8)', '(acc : ℕ → Box9 → Bool)')
for a, b in [('Box8', 'Box9'), ('Fin 8', 'Fin 9'), ('P8X', 'P9X'), ('.castSucc', '')]:
    t = t.replace(a, b)
for bad in ['Box8', 'Fin 8', 'Fin 7', 'castSucc', 'regs', 'regOK', 'fld3', 'P8X']:
    assert bad not in t, bad
open(out, 'w').write(t)
print('wrote', out, t.count('\n'), 'lines')
