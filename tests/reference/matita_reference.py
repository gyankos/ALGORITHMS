#!/usr/bin/env python3
"""Reference oracle for the C++ port of the Matita Dataflow Library.

A deliberately literal, line-by-line transliteration of the original .ma files
(dataflow.ma, framework.ma, AEan.ma, RDan.ma, VBEan.ma, LVan.ma, all_lib.ma),
written independently of the C++ code: plain recursion on lists, no caches,
everything recomputed from the program at every step exactly as Matita's
`normalize` would.  It prints the same report as examples/all_lib.cpp, and
tests/reference/all_lib.expected is its output.

    python3 matita_reference.py > all_lib.expected
"""
import sys

sys.setrecursionlimit(100000)

# --------------------------------------------------------------- stdlib
def hd(l, d): return l[0] if l else d
def tail(l): return l[1:]
def length(l): return len(l)
def minus(n, m): return n - m if n > m else 0
def eqb(a, b): return a == b
def make_list(a, n): return [] if n == 0 else [a] + make_list(a, n - 1)
def nth_opt(n, l):
    if not l: return None
    return l[0] if n == 0 else nth_opt(n - 1, l[1:])
def lmap(f, l): return [f(x) for x in l]
def lfilter(p, l): return [x for x in l if p(x)]
def fst(p): return p[0]
def snd(p): return p[1]

# --------------------------------------------------------------- dataflow.ma: list helpers
def memf(f, l, n):
    if not l: return False
    return True if f(l[0], n) else memf(f, l[1:], n)

def intersect(f, l, m):
    if not l: return []
    a, b = l[0], l[1:]
    return [a] + intersect(f, b, m) if memf(f, m, a) else intersect(f, b, m)

def union(f, l, cup):
    if not l: return cup
    a, b = l[0], l[1:]
    return union(f, b, cup) if memf(f, cup, a) else [a] + union(f, b, cup)

def meta_funb(f, acc, l, fun):
    if not l: return []
    a, b = l[0], l[1:]
    if eqb(length(hd(b, [])), 0): return fun(acc, a)
    return meta_funb(f, intersect(f, a, acc), b, fun)

def meta_fun(f, l, fun):
    if eqb(length(l), 1): return hd(l, [])
    return meta_funb(f, hd(l, []), tail(l), fun)

def Intersect(f, l): return meta_fun(f, l, lambda x, y: intersect(f, x, y))
def Union(f, l): return meta_fun(f, l, lambda x, y: union(f, x, y))

def difference(f, l, diff):
    if not l: return []
    a, b = l[0], l[1:]
    return difference(f, b, diff) if memf(f, diff, a) else [a] + difference(f, b, diff)

# --------------------------------------------------------------- terms
# expr:  ('Var', n) | ('Nat', n) | ('Val', e, op, e)       op in 'sum','dif','tim'
# bexpr: ('tt',) | ('ff',) | ('Not', b) | ('BVal', b, op, b) | ('AVal', e, rop, e)
# stm:   ('assign', x, e) | ('dskip',) | ('concat', s, s) | ('ifte', b, s, s) | ('while', b, s)
# idxstm:('iassign', n, x, e) | ('idskip', n) | ('iconcat', s, s) | ('iifte', n, b, s, s) | ('iwhile', n, b, s)
# asset: ('aassign', n, x, e) | ('abval', n, b) | ('askip', n)
def Var(n): return ('Var', n)
def Nat(n): return ('Nat', n)
def add(a, b): return ('Val', a, 'sum', b)
def sub(a, b): return ('Val', a, 'dif', b)
def mul(a, b): return ('Val', a, 'tim', b)
def ge(a, b): return ('AVal', a, 'Ge', b)
TT = ('tt',)
def asg(x, e): return ('assign', x, e)
def jj(a, b): return ('concat', a, b)
def se(b, t, f): return ('ifte', b, t, f)
def While(b, s): return ('while', b, s)

def expr_e(x, y):
    if x[0] == 'Var': return y[0] == 'Var' and eqb(x[1], y[1])
    if x[0] == 'Nat': return y[0] == 'Var' and eqb(x[1], y[1])
    if y[0] != 'Val': return False
    return expr_e(x[1], y[1]) and (expr_e(x[3], y[3]) and x[2] == y[2])

def bexpr_e(x, y):
    k = x[0]
    if k in ('tt', 'ff'): return y[0] == k
    if k == 'Not': return y[0] == 'Not' and bexpr_e(x[1], y[1])
    if k == 'BVal': return y[0] == 'BVal' and bexpr_e(x[1], y[1]) and x[2] == y[2] and bexpr_e(x[3], y[3])
    return y[0] == 'AVal' and expr_e(x[1], y[1]) and x[2] == y[2] and expr_e(x[3], y[3])

def depth(s):
    k = s[0]
    if k in ('assign', 'dskip'): return 0
    if k == 'concat': return 1 + depth(s[1]) + depth(s[2])
    if k == 'ifte': return 2 + depth(s[2]) + depth(s[3])
    return 1 + depth(s[2])

def stm_to_idx_list(n, s):
    k = s[0]
    if k == 'assign': return ('iassign', n, s[1], s[2])
    if k == 'dskip': return ('idskip', n)
    if k == 'concat': return ('iconcat', stm_to_idx_list(n, s[1]), stm_to_idx_list((depth(s[1]) + 1) + n, s[2]))
    if k == 'ifte': return ('iifte', n, s[1], stm_to_idx_list(n + 1, s[2]), stm_to_idx_list((depth(s[2]) + 2) + n, s[3]))
    return ('iwhile', n, s[1], stm_to_idx_list(n + 1, s[2]))

def stmc(s): return stm_to_idx_list(0, s)

def get_label_of_asset(x): return x[1]

def asset_e(a, b):
    if a[0] == 'aassign': return b[0] == 'aassign' and eqb(a[1], b[1]) and eqb(a[2], b[2]) and expr_e(a[3], b[3])
    if a[0] == 'abval': return b[0] == 'abval' and eqb(a[1], b[1]) and bexpr_e(a[2], b[2])
    return b[0] == 'askip' and eqb(a[1], b[1])

def iinit(s):
    if s[0] == 'iconcat': return iinit(s[1])
    return s[1]

def init(s): return iinit(stmc(s))

def ffinal(s):
    k = s[0]
    if k in ('iassign', 'idskip', 'iwhile'): return [s[1]]
    if k == 'iconcat': return ffinal(s[2])
    return union(eqb, ffinal(s[3]), ffinal(s[4]))

def final(s): return ffinal(stmc(s))

def bblocks(s):
    k = s[0]
    if k == 'iassign': return [('aassign', s[1], s[2], s[3])]
    if k == 'idskip': return [('askip', s[1])]
    if k == 'iconcat': return union(asset_e, bblocks(s[1]), bblocks(s[2]))
    if k == 'iifte': return union(asset_e, [('abval', s[1], s[2])], union(asset_e, bblocks(s[3]), bblocks(s[4])))
    return union(asset_e, [('abval', s[1], s[2])], bblocks(s[3]))

def blocks(s): return bblocks(stmc(s))

def get_lth_of_list(ls, l):
    if not ls: return ('askip', 99)
    return ls[0] if eqb(get_label_of_asset(ls[0]), l) else get_lth_of_list(ls[1:], l)

def get_lth(s, l): return get_lth_of_list(blocks(s), l)

def fflow(s):
    k = s[0]
    if k in ('iassign', 'idskip'): return []
    if k == 'iconcat': return fflow(s[1]) + fflow(s[2]) + lmap(lambda x: (x, iinit(s[2])), ffinal(s[1]))
    if k == 'iifte': return fflow(s[3]) + fflow(s[4]) + [(s[1], iinit(s[3])), (s[1], iinit(s[4]))]
    return fflow(s[3]) + [(s[1], iinit(s[3]))] + lmap(lambda x: (x, s[1]), ffinal(s[3]))

def flow(s): return fflow(stmc(s))
def fflowR(s): return lmap(lambda p: (p[1], p[0]), flow(s))

def FVe(e):
    if e[0] == 'Var': return [e[1]]
    if e[0] == 'Nat': return []
    return union(eqb, FVe(e[1]), FVe(e[3]))

def FVb(e):
    k = e[0]
    if k in ('tt', 'ff'): return []
    if k == 'Not': return FVb(e[1])
    if k == 'BVal': return union(eqb, FVb(e[1]), FVb(e[3]))
    return union(eqb, FVe(e[1]), FVe(e[3]))

def FV(s):
    k = s[0]
    if k == 'iassign': return union(eqb, [s[2]], FVe(s[3]))
    if k == 'idskip': return []
    if k == 'iconcat': return union(eqb, FV(s[1]), FV(s[2]))
    if k == 'iifte': return union(eqb, FVb(s[2]), union(eqb, FV(s[3]), FV(s[4])))
    return union(eqb, FVb(s[2]), FV(s[3]))

def AExp_a(e):
    if e[0] in ('Var', 'Nat'): return []
    return union(expr_e, [e], union(expr_e, AExp_a(e[1]), AExp_a(e[3])))

def AExp_b(e):
    k = e[0]
    if k in ('tt', 'ff', 'Not'): return []
    if k == 'BVal': return union(expr_e, AExp_b(e[1]), AExp_b(e[3]))
    return union(expr_e, AExp_a(e[1]), AExp_a(e[3]))

def AExp(s):
    k = s[0]
    if k == 'iassign': return AExp_a(s[3])
    if k == 'idskip': return []
    if k == 'iconcat': return union(expr_e, AExp(s[1]), AExp(s[2]))
    if k == 'iifte': return union(expr_e, AExp_b(s[2]), union(expr_e, AExp(s[3]), AExp(s[4])))
    return union(expr_e, AExp_b(s[2]), AExp(s[3]))

# --------------------------------------------------------------- framework.ma
def entry(g): return fst(g)
def exit_(g): return snd(g)
def make_bot(s): return make_list(([], []), length(blocks(s)))
def preceed_flows(s, l): return lmap(fst, lfilter(lambda x: eqb(snd(x), l), s))

def nth_list_proj(n, proj, ll):
    a = nth_opt(n, ll)
    return [] if a is None else proj(a)

def group_of_l(E, i, F, eq, Sup, proj, kill, gen, ini, S, l, it):
    if memf(eqb, E, l) and ini:
        return Sup(eq, [i] + lmap(lambda x: nth_list_proj(x, proj, it), preceed_flows(F, l)))
    return Sup(eq, lmap(lambda x: nth_list_proj(x, proj, it), preceed_flows(F, l)))

def from_of_l(E, i, F, eq, Sup, proj, kill, gen, ini, S, l, it):
    return union(eq, difference(eq, group_of_l(E, i, F, eq, Sup, proj, kill, gen, ini, S, l, it), kill(S, l)), gen(S, l))

def F_isForw(b): return flow if b else fflowR
def E_isForw(b, g): return [init(g)] if b else final(g)
def Sup_isMust(b): return Intersect if b else Union
def projEn_isForw(b): return exit_ if b else entry

def mk_framework(forw, must, i, eq, kill, gen, ini, program):
    E, F, Sup, proj = E_isForw(forw, program), F_isForw(forw)(program), Sup_isMust(must), projEn_isForw(forw)
    return dict(
        Fforw=forw,
        MFentry=lambda S, l, st: group_of_l(E, i, F, eq, Sup, proj, kill, gen, ini, S, l, st),
        MFexit=lambda S, l, st: from_of_l(E, i, F, eq, Sup, proj, kill, gen, ini, S, l, st))

def lth_state_update(prog, state, fm, lab):
    if fm['Fforw']: return (fm['MFentry'](prog, lab, state), fm['MFexit'](prog, lab, state))
    return (fm['MFexit'](prog, lab, state), fm['MFentry'](prog, lab, state))

def make_len_n(n): return [0] if n == 0 else make_len_n(n - 1) + [n]

def state_update(prog, state, frame):
    return lmap(lambda x: lth_state_update(prog, state, frame, x), make_len_n(minus(length(blocks(prog)), 1)))

def F_step(s, state, F): return state_update(s, state, F(s))

def compute_soft_F(start, p, soft, F):
    return start(soft) if p == 0 else F_step(soft, compute_soft_F(start, p - 1, soft, F), F)

def approx_F(start, paces, soft, F): return lmap(lambda n: compute_soft_F(start, n, soft, F), make_len_n(paces))

# --------------------------------------------------------------- AEan.ma
def killAE(S, l):
    b = get_lth(S, l)
    if b[0] == 'aassign': return lfilter(lambda y: memf(eqb, FVe(y), b[2]), AExp(stmc(S)))
    return []

def genAE(S, l):
    b = get_lth(S, l)
    if b[0] == 'aassign': return lfilter(lambda y: not memf(eqb, FVe(y), b[2]), AExp_a(b[3]))
    if b[0] == 'abval': return AExp_b(b[2])
    return []

def AE_top(S): return make_list((AExp(stmc(S)), AExp(stmc(S))), minus(length(blocks(S)), 1))
def AE(S): return mk_framework(True, True, [], expr_e, killAE, genAE, False, S)
def approx_AE(n, soft): return approx_F(AE_top, n, soft, AE)

# --------------------------------------------------------------- RDan.ma   LabelExt: ('lnat', n) | ('wat',)
def isAAssign(b): return b[0] == 'aassign'

def cp_e(x, y):
    (a, b), (c, d) = x, y
    if not eqb(a, c): return False
    if b[0] == 'lnat': return d[0] == 'lnat' and eqb(b[1], d[1])
    return d[0] == 'wat'

def killRD(S, l):
    b = get_lth(S, l)
    if b[0] == 'aassign':
        return [(b[2], ('wat',))] + lmap(lambda x: (b[2], ('lnat', get_label_of_asset(x))), lfilter(isAAssign, blocks(S)))
    return []

def genRD(S, l):
    b = get_lth(S, l)
    return [(b[2], ('lnat', b[1]))] if b[0] == 'aassign' else []

def iRD(S): return lmap(lambda x: (x, ('wat',)), FV(stmc(S)))
def RD(S): return mk_framework(True, False, iRD(S), cp_e, killRD, genRD, True, S)
def RD_bot(S): return make_bot(S)
def approx_RD(n, soft): return approx_F(RD_bot, n, soft, RD)

# --------------------------------------------------------------- VBEan.ma
killVB = killAE

def genVB(S, l):
    b = get_lth(S, l)
    if b[0] == 'aassign': return AExp_a(b[3])
    if b[0] == 'abval': return AExp_b(b[2])
    return []

VB_top = AE_top
def VB(S): return mk_framework(False, True, [], expr_e, killVB, genVB, False, S)
def approx_VB(n, soft): return approx_F(VB_top, n, soft, VB)

# --------------------------------------------------------------- LVan.ma
def killLV(S, l):
    b = get_lth(S, l)
    return [b[2]] if b[0] == 'aassign' else []

def genLV(S, l):
    b = get_lth(S, l)
    if b[0] == 'aassign': return FVe(b[3])
    if b[0] == 'abval': return FVb(b[2])
    return []

def LV(S): return mk_framework(False, False, FV(stmc(S)), eqb, killLV, genLV, True, S)
def LV_bot(S): return make_bot(S)
def approx_LV(n, soft): return approx_F(LV_bot, n, soft, LV)

# --------------------------------------------------------------- printing (same format as print.cpp)
OPS = {'sum': '+', 'dif': '-', 'tim': '*', 'Ge': '≥', 'Le': '≤', 'aand': '∧', 'oor': '∨'}

def sh(x):
    if isinstance(x, list): return '[' + '; '.join(sh(y) for y in x) + ']'
    if isinstance(x, int): return str(x)
    k = x[0]
    if k in ('Var', 'Nat'): return f'{k} {x[1]}'
    if k in ('Val', 'BVal', 'AVal'): return f'({sh(x[1])} {OPS[x[2]]} {sh(x[3])})'
    if k == 'tt': return '⊤'
    if k == 'ff': return '⊥'
    if k == 'Not': return '¬' + sh(x[1])
    if k == 'iassign': return f'⌊{x[2]} <- {sh(x[3])}⌋^{x[1]}'
    if k == 'idskip': return f'⌊skip⌋^{x[1]}'
    if k == 'iconcat': return f'({sh(x[1])} ;; {sh(x[2])})'
    if k == 'iifte': return f'(se ⌊{sh(x[2])}⌋^{x[1]} allora {sh(x[3])} altri {sh(x[4])})'
    if k == 'iwhile': return f'(While ⌊{sh(x[2])}⌋^{x[1]} do {sh(x[3])} done)'
    if k == 'aassign': return f'⌈{x[2]} <- {sh(x[3])}⌉^{x[1]}'
    if k == 'abval': return f'⌈{sh(x[2])}⌉^{x[1]}'
    if k == 'askip': return f'⌈skip⌉^{x[1]}'
    if k == 'lnat': return str(x[1])
    if k == 'wat': return '?'
    # a pair
    return f'〈{sh(x[0])},{sh(x[1])}〉'

out = []
def query(title, v): out.append(f'== {title}\n{sh(v)}\n\n')
def state_lines(st): return ''.join(f'  {l}: entry={sh(e)} exit={sh(x)}\n' for l, (e, x) in enumerate(st))
def query_approx(title, approx):
    out.append(f'== {title}\n' + ''.join(f'iteration {k}:\n' + state_lines(st) for k, st in enumerate(approx)) + '\n')

def fixpoint(start, soft, F, max_steps=10000):
    st, it = start(soft), 0
    while it < max_steps:
        nxt = F_step(soft, st, F)
        if nxt == st: return st, it, True
        st, it = nxt, it + 1
    return st, it, False

def fix(title, res):
    st, it, ok = res
    out.append(f'== [fixpoint] {title}: ' + ('converged after ' if ok else 'NOT converged after ') + f'{it} steps\n' + state_lines(st) + '\n')

# --------------------------------------------------------------- all_lib.ma
aX, aY, aZ, aA, aB, aN, aM, aR, aS, aT, aU, aV = 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 11
vX, vY, vZ, vA, vB, vN, vM, vR, vS, vT, vU, vV = (Var(n) for n in (aX, aY, aZ, aA, aB, aN, aM, aR, aS, aT, aU, aV))

ex = jj(jj(asg(5, Nat(2)), asg(6, Nat(3))), While(TT, asg(6, Nat(3))))
query('[dataflow.ma] ex: stmc ex', stmc(ex))

software2 = jj(asg(aX, add(vX, vA)), While(ge(add(vX, vA), mul(Nat(2), vA)),
               jj(asg(aA, sub(vX, Nat(1))), jj(asg(aX, add(vX, vA)), asg(aB, mul(Nat(2), vA))))))
software = jj(asg(aX, add(vX, vA)), While(ge(add(vX, vA), mul(Nat(2), vA)),
              jj(asg(aA, add(vA, Nat(1))), jj(asg(aX, add(vX, vA)), asg(aB, mul(Nat(2), vA))))))
query('[AEan.ma] blocks_Test: blocks software', blocks(software))
query('[AEan.ma] labels_Test: stmc software', stmc(software))
query('[AEan.ma] flow_Test: flow software', flow(software))
query_approx('[AEan.ma, extra] approx_AE 4 software', approx_AE(4, software))
query_approx('[AEan.ma, extra] approx_AE 4 software2', approx_AE(4, software2))

luglio1_2011 = jj(asg(aX, Nat(1)), jj(jj(asg(aY, Nat(2)), asg(aA, vX)),
                  While(ge(vB, Nat(2)), jj(asg(aA, add(vX, vY)), jj(asg(aY, vB), asg(aB, sub(vB, Nat(1))))))))
query_approx('[RDan.ma] rt2: approx_RD 8 luglio1_2011', approx_RD(8, luglio1_2011))

profe_1 = se(ge(vA, vB), jj(asg(aZ, sub(vB, vA)), asg(aY, sub(vA, vB))),
             jj(asg(aZ, sub(vA, vB)), asg(aY, sub(vB, vA))))
query_approx('[VBEan.ma] vbt: approx_VB 4 profe_1', approx_VB(4, profe_1))

profe_2 = jj(asg(aX, Nat(2)), jj(asg(aY, Nat(4)), jj(asg(aX, Nat(1)),
             jj(se(ge(vY, vX), asg(aZ, vY), asg(aZ, mul(vY, vY))), asg(aX, vZ)))))
query('[LVan.ma] labels_TestLV: stmc profe_2', stmc(profe_2))
query('[LVan.ma] flow_TestLV: flow profe_2', flow(profe_2))
query_approx('[LVan.ma] lvt: approx_LV 8 profe_2', approx_LV(8, profe_2))

maggio24_2012 = While(ge(vX, sub(vA, vB)), se(ge(vA, vB), asg(aX, mul(sub(vA, vB), vX)), asg(aX, mul(sub(vA, vB), vX))))
query('[all_lib.ma] blocks_Test: blocks maggio24_2012', blocks(maggio24_2012))
query('[all_lib.ma] labels_Test: stmc maggio24_2012', stmc(maggio24_2012))
query('[all_lib.ma] flow_Test: flow maggio24_2012', flow(maggio24_2012))
query_approx('[all_lib.ma] at: approx_AE 4 maggio24_2012', approx_AE(4, maggio24_2012))

e15_giugno_2012 = jj(asg(aS, Nat(1)), While(ge(vN, Nat(0)), se(ge(vN, Nat(0)),
                     jj(asg(aR, add(vS, Nat(1))), asg(aN, sub(vN, Nat(1)))),
                     jj(asg(aR, add(vS, Nat(1))), asg(aS, sub(vR, Nat(1)))))))
query('[all_lib.ma] teste15L: stmc e15_giugno_2012', stmc(e15_giugno_2012))
query('[all_lib.ma] flow15L: flow e15_giugno_2012', flow(e15_giugno_2012))
query_approx('[all_lib.ma] teste15: approx_LV 5 e15_giugno_2012', approx_LV(5, e15_giugno_2012))

ex_test = jj(jj(asg(aB, sub(vY, vX)), asg(aA, add(vX, vY))), asg(aX, mul(add(vX, vY), sub(vY, vX))))
query_approx('[all_lib.ma] t_66: approx_VB 4 ex_test', approx_VB(4, ex_test))

ex_6giu11 = jj(se(ge(vX, vY), jj(asg(aZ, add(vX, vY)), asg(aV, sub(vX, vY))),
                  jj(asg(aZ, sub(vY, vX)), asg(aV, add(vX, vY)))), asg(aX, mul(add(vX, vY), sub(vY, vX))))
query_approx('[all_lib.ma] t_66: approx_VB 8 ex_6giu11', approx_VB(8, ex_6giu11))

e5_luglio_2012 = jj(asg(aZ, sub(vX, vY)), While(ge(vX, vY),
                    jj(se(ge(sub(vX, vY), vU), asg(aX, sub(vX, vU)), asg(aY, sub(vY, vU))), asg(aZ, sub(vX, vY)))))
query('[all_lib.ma] t_5lu: stmc e5_luglio_2012', stmc(e5_luglio_2012))
query('[all_lib.ma] f_5lu: flow e5_luglio_2012', flow(e5_luglio_2012))
query_approx('[all_lib.ma] c_5lu: approx_VB 8 e5_luglio_2012', approx_VB(8, e5_luglio_2012))

fix('solve_AE software', fixpoint(AE_top, software, AE))
fix('solve_AE maggio24_2012', fixpoint(AE_top, maggio24_2012, AE))
fix('solve_RD luglio1_2011', fixpoint(RD_bot, luglio1_2011, RD))
fix('solve_VB profe_1', fixpoint(VB_top, profe_1, VB))
fix('solve_VB e5_luglio_2012', fixpoint(VB_top, e5_luglio_2012, VB))
fix('solve_LV profe_2', fixpoint(LV_bot, profe_2, LV))
fix('solve_LV e15_giugno_2012', fixpoint(LV_bot, e15_giugno_2012, LV))

sys.stdout.buffer.write(''.join(out).encode('utf-8'))
