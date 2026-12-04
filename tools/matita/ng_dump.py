#!/usr/bin/env python3
"""Matita's compiled objects (.ng, OCaml Marshal of NCic.obj) as S-expressions.

The objects of Matita 0.99.3's library, as its own kernel accepted them, are the reference the
C++ port of the kernel (include/matita/kernel.hpp) is tested against: every object Matita
checked must check here too.  Matita stores each object, `(magic, obj)`, with OCaml's Marshal
(nCicLibrary.ml); this reads that format (OCaml's runtime/intext.h) and prints the obj in the
syntax src/matita/sexp.cpp reads:

  term  := (Rel n) | (Meta n shift (Irl n) | (Ctx term*)) | (Appl term*) | (Prod "x" term term)
         | (Lambda "x" term term) | (LetIn "x" term term term) | (Const ref) | (Sort Prop)
         | (Sort (Type (alg "uri")*)) | (Implicit tag) | (Match ref term term (term*))
  ref   := (Ref "uri" Decl | (Def h) | (Fix fixno recno h) | (CoFix h) | (Ind b tyno leftno)
                          | (Con tyno conno leftno))
  obj   := (Obj "uri" height kind)
  kind  := (Constant rel "name" term|None term pragma) | (Fixpoint b pragma (fn rel "name" recno term term)*)
         | (Inductive b leftno (ty rel "name" term (con rel "name" term)*)*)
  rel   := (t|f ...)   the relevance of each argument (for conversion)

usage: ng_dump.py FILE.ng ...      (or a directory: every .ng under it, in path order)
GNU GPL v3 or later (see COPYING).
"""
import os
import struct
import sys


class Reader:
    """OCaml's Marshal format (intext.h), the subset values of NCic use."""

    def __init__(self, data):
        self.d = data
        self.p = 0
        self.objs = []

    def u8(self):
        v = self.d[self.p]
        self.p += 1
        return v

    def s(self, fmt, n):
        v = struct.unpack(fmt, self.d[self.p:self.p + n])[0]
        self.p += n
        return v

    def header(self):
        magic = self.s('>I', 4)
        if magic == 0x8495A6BE:      # small: data length, objects, size 32, size 64
            self.p += 16
        elif magic == 0x8495A6BF:    # big (OCaml >= 4.09)
            self.p += 4 + 8 + 8 + 8
        else:
            raise ValueError('not an OCaml Marshal stream (magic %x)' % magic)

    def block(self, tag, size):
        b = Block(tag, [None] * size)
        if size > 0:
            self.objs.append(b)
        for i in range(size):
            b.fields[i] = self.value()
        return b

    def string(self, n):
        v = self.d[self.p:self.p + n].decode('utf-8', 'replace')
        self.p += n
        self.objs.append(v)
        return v

    def value(self):
        c = self.u8()
        if c >= 0x80:
            return self.block(c & 0xF, (c >> 4) & 0x7)
        if c >= 0x40:
            return c & 0x3F
        if c >= 0x20:
            return self.string(c & 0x1F)
        if c == 0x00:
            return self.s('>b', 1)
        if c == 0x01:
            return self.s('>h', 2)
        if c == 0x02:
            return self.s('>i', 4)
        if c == 0x03:
            return self.s('>q', 8)
        if c in (0x04, 0x05, 0x06):
            off = self.s({4: '>B', 5: '>H', 6: '>I'}[c], {4: 1, 5: 2, 6: 4}[c])
            return self.objs[len(self.objs) - off]
        if c == 0x08:
            hd = self.s('>I', 4)
            return self.block(hd & 0xFF, hd >> 10)
        if c == 0x13:
            hd = self.s('>Q', 8)
            return self.block(hd & 0xFF, hd >> 10)
        if c == 0x09:
            return self.string(self.u8())
        if c == 0x0A:
            return self.string(self.s('>I', 4))
        if c in (0x0B, 0x0C):
            v = self.s('>d' if c == 0x0B else '<d', 8)
            self.objs.append(v)
            return v
        raise ValueError('unsupported Marshal code %#x at %d' % (c, self.p - 1))


class Block:
    __slots__ = ('tag', 'fields')

    def __init__(self, tag, fields):
        self.tag = tag
        self.fields = fields


def hash_variant(name):
    """OCaml's hash of a polymorphic variant's name (caml_hash_variant)."""
    accu = 0
    for ch in name.encode():
        accu = (223 * accu + ch) & 0xFFFFFFFFFFFFFFFF
    accu &= 0x7FFFFFFF
    return accu - (1 << 31) if accu > 0x3FFFFFFF else accu


VARIANTS = {hash_variant(n): n for n in
            ['Type', 'Succ', 'CProp', 'Closed', 'Hole', 'Tagged', 'Term', 'Typeof', 'Vector',
             'Axiom', 'Definition', 'Fact', 'Lemma', 'Theorem', 'Corollary', 'Example',
             'Coercion', 'Elim', 'Projection', 'InversionPrinciple', 'DiscriminationPrinciple',
             'Variant', 'Local', 'Regular', 'Generated', 'Provided', 'Implied', 'Record']}


def q(s):
    return '"' + s.replace('\\', '\\\\').replace('"', '\\"') + '"'


def lst(v):
    out = []
    while isinstance(v, Block):
        out.append(v.fields[0])
        v = v.fields[1]
    return out


def uri(v):  # (shareno, string)
    return q(v.fields[1])


def ref(v):  # Ref (uri, spec)
    u, sp = v.fields
    if isinstance(sp, int):
        spec = 'Decl'
    else:
        f = sp.fields
        spec = {0: lambda: '(Def %d)' % f[0],
                1: lambda: '(Fix %d %d %d)' % tuple(f),
                2: lambda: '(CoFix %d)' % f[0],
                3: lambda: '(Ind %s %d %d)' % ('true' if f[0] else 'false', f[1], f[2]),
                4: lambda: '(Con %d %d %d)' % tuple(f)}[sp.tag]()
    return '(Ref %s %s)' % (uri(u), spec)


def universe(v):
    out = []
    for pair in lst(v):
        alg, u = pair.fields
        out.append('(%s %s)' % (VARIANTS.get(alg, str(alg)), uri(u)))
    return ' '.join(out)


def implicit(v):
    if isinstance(v, int):
        return VARIANTS.get(v, str(v))
    name = VARIANTS.get(v.fields[0], str(v.fields[0]))
    return '(%s %s)' % (name, q(v.fields[1]) if isinstance(v.fields[1], str) else v.fields[1])


def term(v):
    if not isinstance(v, Block):
        raise ValueError('a term is a block (%r)' % (v,))
    f = v.fields
    t = v.tag
    if t == 0:
        return '(Rel %d)' % f[0]
    if t == 1:
        shift, kind = f[1].fields
        k = '(Irl %d)' % kind.fields[0] if kind.tag == 0 else '(Ctx %s)' % ' '.join(term(x) for x in lst(kind.fields[0]))
        return '(Meta %d %d %s)' % (f[0], shift, k)
    if t == 2:
        return '(Appl %s)' % ' '.join(term(x) for x in lst(f[0]))
    if t in (3, 4):
        return '(%s %s %s %s)' % ('Prod' if t == 3 else 'Lambda', q(f[0]), term(f[1]), term(f[2]))
    if t == 5:
        return '(LetIn %s %s %s %s)' % (q(f[0]), term(f[1]), term(f[2]), term(f[3]))
    if t == 6:
        return '(Const %s)' % ref(f[0])
    if t == 7:
        s = f[0]
        if isinstance(s, int):
            return '(Sort Prop)'
        return '(Sort (Type %s))' % universe(s.fields[0])
    if t == 8:
        return '(Implicit %s)' % implicit(f[0])
    if t == 9:
        return '(Match %s %s %s (%s))' % (ref(f[0]), term(f[1]), term(f[2]), ' '.join(term(x) for x in lst(f[3])))
    raise ValueError('unknown term tag %d' % t)


def rel(v):
    return '(' + ' '.join('t' if b else 'f' for b in lst(v)) + ')'


def pragma(v):  # the third component of an attribute: a polymorphic variant
    p = v.fields[2]
    if isinstance(p, int):
        return VARIANTS.get(p, str(p))
    return VARIANTS.get(p.fields[0], str(p.fields[0]))


def kind(v):
    f = v.fields
    if v.tag == 0:  # Constant (relevance, name, body option, type, attr)
        body = 'None' if isinstance(f[2], int) else term(f[2].fields[0])
        return '(Constant %s %s %s %s %s)' % (rel(f[0]), q(f[1]), body, term(f[3]), pragma(f[4]))
    if v.tag == 1:  # Fixpoint (inductive, funs, attr)
        fns = []
        for fn in lst(f[1]):
            r, name, recno, ty, bo = fn.fields
            fns.append('(fn %s %s %d %s %s)' % (rel(r), q(name), recno, term(ty), term(bo)))
        return '(Fixpoint %s %s %s)' % ('true' if f[0] else 'false', pragma(f[2]), ' '.join(fns))
    if v.tag == 2:  # Inductive (inductive, leftno, types, attr)
        tys = []
        for it in lst(f[2]):
            r, name, arity, cons = it.fields
            cs = ' '.join('(con %s %s %s)' % (rel(c.fields[0]), q(c.fields[1]), term(c.fields[2])) for c in lst(cons))
            tys.append('(ty %s %s %s %s)' % (rel(r), q(name), term(arity), cs))
        return '(Inductive %s %d %s)' % ('true' if f[0] else 'false', f[1], ' '.join(tys))
    raise ValueError('unknown obj kind %d' % v.tag)


def dump(path):
    r = Reader(open(path, 'rb').read())
    r.header()
    top = r.value()  # (magic, obj)
    obj = top.fields[1]
    u, height, metasenv, subst, k = obj.fields
    if lst(metasenv) or lst(subst):
        raise ValueError('an object with metavariables')
    return '(Obj %s %d %s)' % (uri(u), height, kind(k))


def files(args):
    for a in args:
        if os.path.isdir(a):
            for root, _dirs, names in sorted(os.walk(a)):
                for n in sorted(names):
                    # the objects (x.con.ng, x.ind.ng, x.def.ng, …), not the files' dumps (x.ng)
                    if n.endswith('.ng') and n.count('.') >= 2:
                        yield os.path.join(root, n)
        else:
            yield a


def main():
    bad = 0
    for path in files(sys.argv[1:]):
        try:
            print(dump(path))
        except Exception as e:  # report, go on
            bad += 1
            print('; %s: %s' % (path, e), file=sys.stderr)
    return 1 if bad else 0


if __name__ == '__main__':
    sys.exit(main())
