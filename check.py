"""Exact checks for shortest feedback from rest. Python 3.9+, standard library."""
from fractions import Fraction as Q
from itertools import permutations, product
from math import prod
import sys

if not __debug__:
    sys.exit("Enable assertions (omit -O and unset PYTHONOPTIMIZE).")


class Poly(tuple):
    """Integer polynomial in x = a - 20, constant first."""

    def __new__(cls, terms):
        if isinstance(terms, int):
            terms = [terms]
        t = list(terms)
        while len(t) > 1 and not t[-1]:
            t.pop()
        return tuple.__new__(cls, t)

    def __add__(self, other):
        b = Poly(other)
        out = [0] * max(len(self), len(b))
        for t in (self, b):
            for i, v in enumerate(t):
                out[i] += v
        return Poly(out)

    __radd__ = __add__

    def __neg__(self):
        return Poly(-a for a in self)

    def __sub__(self, other):
        return self + -other

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        b = Poly(other)
        out = [0] * (len(self) + len(b) - 1)
        for i, v in enumerate(self):
            for j, w in enumerate(b):
                out[i+j] += v*w
        return Poly(out)

    __rmul__ = __mul__

    def __pow__(self, n):
        return prod([self]*n, start=Poly(1))

    def positive(self):
        assert self[0] > 0 and min(self) >= 0, self


def determinant(columns):
    total = Poly(0)
    for p in permutations(range(len(columns))):
        inv = sum(x > y for j, y in enumerate(p) for x in p[:j])
        total += (-1)**inv * prod(columns[i][j] for j, i in enumerate(p))
    return total


def four(nodes):
    # Cramer's rule on the four raw moments, no interpolation formula.
    columns = [[j**k for k in range(4)] for j in nodes]
    den = determinant(columns)
    den.positive()
    signed = []
    for i in range(4):
        num = determinant(columns[:i] + [[1, 0, 0, 0]] + columns[i+1:])
        ((-1)**i * num).positive()
        signed.append(num)
    return den, signed


def cubic(L, k):
    # L=4a+k. Second alternating node is a+1 for -1..2, a+2 for 3.
    j = Poly([21 + (k == 3), 1])
    den, (c, neg, u, last) = four([1, j, L+1-j, L])
    n = L-1
    t = L+1-2*j
    assert len(2*t-n) == 1 and abs((2*t-n)[0]) <= 2
    norm = c-neg+u-last
    z = n+2
    assert norm*n*t*(n-t) == den*(z**3-(n*n-n*t+t*t)*z)
    return norm, den


def certify_four():
    a = Poly([20, 1])
    limits = []
    print("k   degrees (lower, upper)   limits of a^3 times gains")
    for k in (-1, 0, 1, 2):
        L = 4*a+k
        M, V = cubic(L, k)
        M1, V1 = cubic(L+1, k+1)
        b = a+(k == 2)
        f = 3*b+(k == 1)
        d, h = four([1, b, f, L])
        g, j = four([1, b+1, f, L])
        W = 5*d*g
        h.insert(2, Poly(0))
        j.insert(1, Poly(0))
        signed = [3*g*y + 2*d*z for y, z in zip(h, j)]
        for power in range(4):
            value = sum(y*t**power for y, t in zip(signed, [1, b, b+1, f, L]))
            assert value == (W if power == 0 else Poly(0))
        c, np, ns, u, nv = signed
        p, s, v = -np, -ns, -nv
        H = c+p+s+u+v
        t = s if k == 1 else p
        for positive in (W, c-W, 2*W-c, p, s, u, v):
            positive.positive()
        degrees, row = [], []
        # Both proposed increments written as num/(W*D).
        for num, D in [(2*s*p*(c-W), c*(p+W)+s*p),
                       (2*p*p*t*u, (p*p+p*W+W*W)*u+p*p*t)]:
            D.positive()
            adjusted = H*D-num
            top = M*W*D - V*adjusted
            bottom = V*W*D
            lower = 4*a**3*top-bottom
            upper = V1*adjusted-M1*W*D
            lower.positive()
            upper.positive()
            degrees.append((len(lower)-1, len(upper)-1))
            assert len(top)+3 == len(bottom)
            row.append(Q(top[-1], bottom[-1]))
        limits.append(row)
        print(f"{k:2}  {degrees}    {row[0]}, {row[1]}")
    assert limits == [[Q(76,25), Q(432,125)], [Q(107,50), Q(639,250)],
                      [Q(31,25), Q(63,125)], [Q(47,50), Q(339,250)]]
    n = 78
    assert (Q(9,2)*n*n+12*n+8)/(n*(n*n//4-1)) < Q(6,25)
    assert Q(18*n, n*n-4) < Q(7,25)
    assert Q(31,25)*Q(6,25)+Q(6,13) < Q(19,25)


def interpolate(nodes):
    """Propagate unit vectors by Neville interpolation evaluated at zero."""
    rows = [[Q(i == j) for i in nodes] for j in nodes]
    for gap in range(1, len(nodes)):
        rows = [[(b*u-a*v)/(b-a) for u, v in zip(left, right)]
                for left, right, a, b in zip(rows, rows[1:], nodes, nodes[gap:])]
    return dict(zip(nodes, rows[0]))


def mix(nodes, b, ratio):
    first = interpolate(nodes)
    second = interpolate([j+(j == b) for j in nodes])
    h = {j: ratio*first.get(j, 0)+(1-ratio)*second.get(j, 0)
         for j in sorted(first.keys() | second.keys())}
    for k in range(len(nodes)):
        assert sum(v*j**k for j, v in h.items()) == (k == 0)
    return h


def norm(h):
    return sum(map(abs, h.values()))


def design(L):
    """Return the proven four-tap maximum, a five-tap safe peak and weights."""
    if not isinstance(L, int) or L < 79:
        raise ValueError("Expected an integer delay of at least 79")
    a = (L+1)//4
    k = L-4*a
    b = a+(k == 2)
    f = 3*b+(k == 1)
    h = mix([1, b, f, L], b, Q(3,5))
    c, p, s, u, v = map(abs, h.values())
    t = p if f == 3*b else s
    delta = min(2*s*(c-1)/(c*(1+1/p)+s), 2/((1+1/p+1/p**2)/t+1/u))
    A = 2-norm(h)+delta
    # Direct recursion of maximal deficits, using the two bit tests.
    E = delta
    for _ in range(2):
        assert E < s and c*(1-E/s)-(norm(h)-c) >= A
        E = norm(h)-(2-E/p-A)
    assert 1-delta/u >= -1+E/t
    return 2-norm(interpolate([1, a+1, L-a, L])), A, h


def examples():
    for L in range(79, 131):
        base, peak, h = design(L)
        assert base+Q(1, 4*((L+1)//4)**3) < peak < design(L+1)[0]
        if L == 79:
            assert base == Q(188,247) and peak == Q(18086351316,23750444315)
            print("Order 4, delay 79:", base, peak, "gain", peak-base)
            print("  " + ", ".join(f"h[{j}]={v}" for j, v in h.items()))
    L, b = 40000, 10000
    h = mix([1, 2680, b, 2*b, 3*b, 37321, L], b, Q(11,16))
    z = 1+Q(2,L)
    T = 2*(4*z**3-3*z)**2-1
    A = 2-T+Q(10,L**2)
    assert A == Q(1996398962387994599879999, 2000000000000000000000000)
    H = norm(h)
    c, p, s, u, v = h[1], h[b], h[b+1], -h[2*b], h[3*b]
    delta = H+A-2
    assert c > 1 and 0 < delta < min(p, s, u, v)
    assert c*(1-delta/s)-(H-c) > A
    max_feedback = H-p*(2-delta/u)-u*(2-delta/v)
    assert A+max_feedback-1 < 1-delta/p
    e = 1-A
    assert 0 < e < Q(6,25) and Q(72,L) < Q(7,25) and T > 1+e
    assert 1+e+2*e*e/(1-2*e) < 1+Q(144,L)
    assert norm(interpolate([1, 2681, 10001, 20002, 30002, 37322, L+2])) <= 1+e
    print("Order 7, delays 40000 and 40002:", A)


def reset():
    # Realize the two-tap-front test from rest. At ties both bits are allowed.
    l = 101
    t = Q(1, l-1)
    A = Q(981, 1000)
    e = 1-A
    for w in (Q(1, 10**4), Q(1, 10**60), Q(1, 12)):
        h = {1: 1+t-(1-t)*w, 2: w, l: -t*(1+w)}
        assert sum(h.values()) == 1 and sum(j*a for j, a in h.items()) == 0
        v = {}

        def feedback(k):
            return sum(a*v.get(k+j, 0) for j, a in h.items())

        targets = {2*l: 1, l+1: 1-2*t, l: -1, 2: 1-2*t, 1: 1}
        for k in range(2*l, 0, -1):
            f = feedback(k)
            y = targets.get(k, -e if f >= 0 else e)
            bit = 1 if f >= y else -1
            x = y+bit-f
            assert abs(x) <= A and bit*(x+f) >= 0
            assert abs(y) <= 1 and x+f-bit == y
            v[k] = y
        assert feedback(0) == 1+2*t > 2-A
    print("Order 2 reset from zero: 3 exact paths")


def blocks():
    # Off-centre weight can be arbitrarily close to zero. Test all offsets
    # modulo the period of centre differences, including capped widths.
    for nu in (-1, 0):
        m = 101
        l = 2*m+nu
        other = m+(1 if nu == -1 else -1)
        eta = int(l % 2 == 0)

        def slack(j):
            return Q(2*((2*j-l-1)**2-eta), (l-1)**2-eta)

        assert slack(m) == 0 and slack(other) >= Q(8, l*l)
        for k in range(1, 13):
            center = k*l//2
            radius = min(10, k+2)
            for j in range(center-radius, center+radius):
                assert abs(j+l-(k+2)*l//2) <= min(10, k+4)
                assert abs(j+m-(k+1)*l//2) <= min(10, k+3)
                if k < 8:
                    assert abs(j+other-(k+1)*l//2) <= k+3
    print("Order 3 block offsets and quadratic slack: both cases")


def ramanujan(n):
    # Sum over primitive n-th roots of their t-th powers by removing
    # the sums over roots of all proper divisor orders.
    rows = {}
    for m in range(1, n+1):
        if n % m == 0:
            rows[m] = [m*(t % m == 0)-sum(row[t] for r, row in rows.items()
                                         if m % r == 0) for t in range(n)]
    return rows[n]


def overlaps():
    # Test vanishing by the trace of the square. Include the identity
    # embedding, so zero trace of a real square forces actual equality.
    found = 0
    for d in range(1, 37):
        r = ramanujan(2*d)
        gram = [[2*(r[(i+j) % (2*d)]+r[i-j]) for j in range(d+1)]
                for i in range(d+1)]
        actual = set()
        for i in range(1, d):
            for j in range(i, d):
                for k in range(j+1, d+1):
                    # X_i + X_j - X_k - X_0 where X_j is twice cosine.
                    tr = (gram[i][i]+gram[j][j]+gram[k][k]+gram[0][0]
                          + 2*(gram[i][j]+gram[k][0]-gram[i][k]-gram[j][k]
                               -gram[i][0]-gram[j][0]))
                    assert tr >= 0
                    if tr == 0:
                        actual.add((i,j,k))
        expected = {(i,d-i,d) for i in range(1, d//2+1)}
        for den, nums in [(6, (2,2,3)), (15, (5,3,9))]:
            if d % den == 0:
                expected.update((i*d//den,j*d//den,d-k*d//den)
                                for i,j,k in permutations(nums) if i <= j)
        assert actual == expected
        assert any((i+j-k) % 2 for i,j,k in actual) == (d % 12 == 6)
        found += len(actual)
    C = Q(73,3)
    for r in (0, Q(8,3)):
        assert min(2*Q(11,2)*Q(19,2), 5*(C+r)) == Q(209,2)
        assert max(2*6*10, 4*(C+r)) <= 120
        assert max(2*7*7, 2*(C+r)) <= 98
    assert 2*7*11 == 154 < 2*Q(2*18**2+1,3)
    print(f"Degrees 1 to 36: {found} unordered overlap triples")


def close(signs, period):
    """Check consistency of the signed rules on a cycle."""
    labels = {}
    todo = list(signs.items())
    while todo:
        j, sign = todo.pop()
        j %= period
        if j in labels:
            if labels[j] != sign:
                return False
            continue
        labels[j] = sign
        for i in (j-1, j+1):
            neighbor = labels.get(i % period)
            if neighbor is not None:
                if sign != neighbor:
                    return False
                todo.extend((min(i,j)+t, sign*v) for t, v in signs.items())
    return True


def improves_norm(h):
    """Decide strict improvement over this filter's own threshold."""
    if not h or any(type(j) is not int or j < 1 or not v or
                    not isinstance(v, (int, Q)) for j, v in h.items()):
        raise ValueError("Use positive integer lags and nonzero exact weights")
    if h.get(1, 0) <= 1 or sum(h.values()) != 1 or norm(h) >= Q(31,25):
        raise ValueError("Need h[1]>1, sum(h)=1 and norm(h)<1.24")
    a = min((j for j in h if j+1 in h), default=None)
    return a is not None and not close({j: 1 if v>0 else -1 for j,v in h.items()},
                                       period=2*a)


def closure_tests():
    counts = [0, 0]
    for rest in product((0, 1, -1), repeat=7):
        if -1 not in rest:
            continue
        seeds = {j: s for j,s in enumerate((1,)+rest, 1) if s}
        # A second implementation: scan absolute positions in increasing
        # order. All new targets are strictly later than the trigger.
        row = [seeds.get(j, 0) for j in range(129)]
        conflict = False
        for j in range(1, 128):
            if row[j] and row[j+1]:
                for lag, s in seeds.items():
                    t = j+lag
                    if t < len(row):
                        new = row[j]*s
                        conflict |= row[t] == -new
                        row[t] = new
            if conflict:
                break
        counts[conflict] += 1
        # Realize each sign pattern by exact weights inside the domain.
        h = {j: Q(s, 1000) if s > 0 else Q(-1, 100)
             for j, s in seeds.items() if j > 1}
        h[1] = 1-sum(h.values())
        assert improves_norm(h) == conflict
        for a in seeds:
            if a+1 in seeds:
                assert close(seeds, period=2*a) == (not conflict)
    assert counts == [104, 1955]
    assert improves_norm(design(79)[2])
    assert not improves_norm(interpolate([1, 21, 59, 79]))
    print("Signed supports through lag 8:", counts[1], "conflicts,", counts[0],
          "consistent")


if __name__ == "__main__":
    certify_four()
    examples()
    reset()
    blocks()
    overlaps()
    closure_tests()
    print("All checks passed.")
