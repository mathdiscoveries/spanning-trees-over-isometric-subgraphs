"""Finite checks for the paper. No proof depends on them.

1. The arithmetic of the constants.
2. The two graphs of the proposition on smallest failures: every terminal
   path of the network and every pair of vertices after the contraction.
3. The orthogonal projection onto the gradient space of small diamonds with
   two and three branches, against the values of Dilworth, Kutzarova and
   Ostrovskii, and the matrix in the proof of the lower bound: its
   eigenvectors, its entries and its trace on the gradient space.
4. The nested words: forest, crossing graph and quotient for small h.
"""

from fractions import Fraction
from itertools import combinations

from ouropen_emit import Emitter

K = 4000


def constants(levels):
    """The constants of the proofs, the last ones for all k < levels."""
    top = 48*12  # activated vertices times 12 delta/R
    assert 1 + top*Fraction(19, 4) == 2737 <= K
    assert 2*K + 1 == 8001 and 3*(2*K + 1) == 24003 and 2*(2*K + 1) == 16002
    for k in range(levels):
        assert 1 + 2*16002*24003**k <= 10**(5*(k + 1))
        assert 24003**k <= 10**(5*k)
        assert 16002*24003**(2*k) <= 10**(5*(2*k + 1))
    # 9 + 72(1 + log 8) < 231, since log 8 < 2.0795.
    assert 9 + 72*(1 + Fraction(20795, 10000)) < 231
    return True


def paths(adj, x, y):
    """All simple paths from x to y as tuples of vertices."""
    stack = [(x,)]
    while stack:
        path = stack.pop()
        if path[-1] == y:
            yield path
            continue
        stack += [path + (v,) for v in adj[path[-1]] if v not in path]


def is_clique(adj, verts):
    return all(b in adj[a] for a, b in combinations(verts, 2))


def has_cycle(adj, verts):
    seen = set()
    for root in verts:
        if root in seen:
            continue
        seen.add(root)
        stack = [(root, None)]
        while stack:
            v, parent = stack.pop()
            for w in adj[v]:
                if w not in verts or w == parent:
                    continue
                if w in seen:
                    return True
                seen.add(w)
                stack.append((w, v))
    return False


def small(m):
    """Check the graph with cliques of size m + 2 and return its counts."""
    core = ['a1', 'a2'] + [f'b{i}' for i in range(1, m + 1)]
    edges = {frozenset(e) for e in combinations(core, 2)}
    edges |= {frozenset(e) for e in (('s', 'a1'), ('s', 'a2'), ('s', 't'),
                                     ('t', 'o'))}
    edges |= {frozenset((c, b)) for c in 'to' for b in core[2:]}
    verts = core + ['s', 't', 'o']
    adj = {v: {w for e in edges if v in e for w in e if w != v}
           for v in verts}
    net = {v: set(adj[v]) for v in verts}
    net['s'].discard('t')
    net['t'].discard('s')
    count = 0
    for path in paths(net, 's', 't'):
        count += 1
        rest = set(verts) - set(path)
        if m == 2:
            assert not has_cycle(net, rest)
        else:  # at most four vertices, so a K4 minor would be a K4
            assert len(rest) <= 4
            assert len(rest) < 4 or not is_clique(net, rest)
    # Contract st to z. No common neighbour, so the result is simple.
    assert not net['s'] & net['t']
    low = {v: {('z' if w in 'st' else w) for w in adj[v]}
           for v in verts if v not in 'st'}
    low['z'] = net['s'] | net['t']
    for x, y in combinations(low, 2):
        assert any(is_clique(low, set(low) - {x, u, y})
                   and len(low) - 3 == m + 1
                   for u in low[x] & low[y])
    return len(verts), len(edges), count


def diamond_constant(n, k):
    """Projection constant of the diamond with k branches, unit lengths."""
    c = 2*k - 1
    return (Fraction((2*k - 2)*n, c) + Fraction(4*k*k - 6*k + 3, c*c)
            + Fraction(2*k - 2, c*c)/(2*k)**n)


def branched(n, k, a, b, fresh, out):
    """Edges of the diamond with k branches between a and b."""
    if n == 0:
        out.append((a, b))
        return
    for _ in range(k):
        fresh[0] += 1
        mid = fresh[0]
        branched(n - 1, k, a, mid, fresh, out)
        branched(n - 1, k, mid, b, fresh, out)


def gradient_norm(edges, size):
    """Norm on l_infinity of the orthogonal projection onto gradients."""
    # Solve L X = (incidence matrix) with vertex 0 grounded.
    rows = [[Fraction(0)]*(size - 1 + len(edges)) for _ in range(size - 1)]
    for e, (u, v) in enumerate(edges):
        for x, sign in ((u, -1), (v, 1)):
            if x:
                rows[x - 1][size - 1 + e] += sign
                rows[x - 1][x - 1] += 1
        if u and v:
            rows[u - 1][v - 1] -= 1
            rows[v - 1][u - 1] -= 1
    for c in range(size - 1):
        p = next(i for i in range(c, size - 1) if rows[i][c])
        rows[c], rows[p] = rows[p], rows[c]
        top = rows[c][c]
        rows[c] = [x/top for x in rows[c]]
        for i in range(size - 1):
            if i != c and rows[i][c]:
                f = rows[i][c]
                rows[i] = [x - f*y for x, y in zip(rows[i], rows[c],
                                                   strict=True)]
    zero = [Fraction(0)]*len(edges)
    pot = [zero] + [row[size - 1:] for row in rows]
    return max(sum(abs(y - x) for x, y in zip(pot[u], pot[v], strict=True))
               for u, v in edges)


def halves(n, k, start, out):
    """Branches of all copies as (start, middle, end) in edge order."""
    if n == 0:
        return start + 1
    for _ in range(k):
        mid = halves(n - 1, k, start, out)
        end = halves(n - 1, k, mid, out)
        out.append((start, mid, end))
        start = end
    return start


def lower_bound(n, k):
    """The matrix A of the proof gives the projection constant."""
    split, edges, fresh = [], [], [1]
    size = halves(n, k, 0, split)
    branched(n, k, 0, 1, fresh, edges)
    assert size == len(edges) and len(split) + 1 == fresh[0]
    a = [[1]*size for _ in range(size)]
    vectors = [[1]*size]
    for start, mid, end in split:
        vectors.append([(start <= e < mid) - (mid <= e < end)
                        for e in range(size)])
        for e in range(start, mid):
            for f in range(mid, end):
                a[e][f] = a[f][e] = -1
    trace = 0
    for i, w in enumerate(vectors):
        # A gradient: the potential along the edges is well defined.
        pot = {0: 0}
        for (u, v), x in zip(edges, w, strict=True):
            if u in pot:
                assert pot.setdefault(v, pot[u] + x) == pot[u] + x
        assert all(pot[v] - pot[u] == x
                   for (u, v), x in zip(edges, w, strict=True))
        assert not any(sum(x*y for x, y in zip(w, z, strict=True))
                       for z in vectors[:i])
        image = [sum(x*y for x, y in zip(row, w, strict=True)) for row in a]
        value = Fraction(sum(x*y for x, y in zip(image, w, strict=True)),
                         sum(x*x for x in w))
        assert image == [value*x for x in w]
        trace += value
    return trace/size == diamond_constant(n, k)


def word(h):
    """Protected intervals of the nested word."""
    n, out = 6**h, [(0, 6**h)]
    for t in range(1, h + 1):
        for p in range(0, n, 6**t):
            c = 6**(t - 1)
            out += [(p, p + 4*c), (p + 2*c, p + 6*c)]
    return n, out


def find(up, v):
    while up[v] != v:
        up[v] = up[up[v]]
        v = up[v]
    return v


def theta(t, a, b, fresh, out):
    """Edges of the network with terminals a and b, in atom order."""
    if t == 0:
        out.append((a, b))
        return
    left, right = a, b
    for _ in range(3):
        fresh[0] += 1
        mid = fresh[0]
        theta(t - 1, left, mid, fresh, out)
        theta(t - 1, mid, right, fresh, out)
        left, right = right, left


def nested(h):
    """The forest, the crossing graph and the quotient of the word h."""
    n, prot = word(h)
    up = list(range(n + 1))
    for i, j in prot:
        a, b = find(up, i), find(up, j)
        assert a != b  # a forest
        up[a] = b
    cross = [(p, q) for p, q in combinations(prot, 2)
             if p[0] < q[0] < p[1] < q[1] or q[0] < p[0] < q[1] < p[1]]
    ends = [e for pair in cross for e in pair]
    assert len(cross) == (6**h - 1)//5
    assert sorted(ends) == sorted(prot[1:])  # a perfect matching
    out = []
    theta(h, 0, 0, [0], out)
    quotient = [(find(up, r), find(up, r + 1)) for r in range(n)]
    pairs = {pair for one, two in zip(quotient, out, strict=True)
             for pair in zip(one, two)}
    assert len(pairs) == len({x for x, _ in pairs})
    assert len(pairs) == len({y for _, y in pairs})  # an isomorphism
    return True


def main():
    out = Emitter()
    out.check('constants of the proofs, levels 0 to 199', constants(200))
    out.check('graph on 7 vertices', small(2) == (7, 14, 48))
    out.check('graph on 8 vertices', small(3) == (8, 20, 288))
    for n, k in ((1, 2), (2, 2), (1, 3), (2, 3)):
        edges, fresh = [], [1]
        branched(n, k, 0, 1, fresh, edges)
        out.check(f'projection for height {n} and {k} branches',
                  gradient_norm(edges, fresh[0] + 1)
                  == diamond_constant(n, k))
    for k in (2, 3):
        out.check(f'lower bound with {k} branches, heights 0 to 3',
                  all(lower_bound(n, k) for n in range(4)))
    for h in (1, 2, 3):
        out.check(f'nested word of height {h}: forest, crossing graph and '
                  'quotient', nested(h))
    out.save()


if __name__ == '__main__':
    main()
