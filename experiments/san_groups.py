"""Small-family SAN solver. Zero-based coordinate sets, squared rational budgets."""
from dataclasses import dataclass
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations
from math import comb, sqrt
import numpy as np
if __package__:
    from .edge_cover import certificate
else:
    from edge_cover import certificate


@dataclass
class Group:
    lo: F
    hi: F
    reason: str
    keep: np.ndarray  # orthonormal retained modes in node coordinates
    dual: tuple = ()


def group(z, edges, m, limit=3000):
    """One group. Caller supplies centered orthonormal z and validated indices."""
    active = sorted(set().union(*edges))
    q = len(active)
    b = z[:, active]
    if q < m:
        return Group(F(0), F(0), 'exact', b)
    if max(map(len, edges)) >= m:
        return Group(F(1), F(1), 'rank', b[:, :0])
    s = q + 1 - m
    lo, dual = F(s, q), ()
    sets = sorted({tuple(sorted(e)) for e in edges if e})
    # If k tasks already span m modes, some unit vector in their union
    # is invisible to the template. At least one task sees energy >= 1/k.
    if len(sets) <= 12:
        for k in range(2,len(sets)+1):
            if any(len(set().union(*part)) >= m for part in combinations(sets,k)):
                lo = max(lo, F(1,k))
                break
    if s == 1:
        # Uniform deleted direction always gives an upper bound.
        hi = F(max(map(len, sets)), q)
        w = np.ones((q, 1))/sqrt(q)
        if comb(q+len(sets), q) <= limit:
            try:
                _, x, y, rho = certificate(sets)
            except (ValueError, np.linalg.LinAlgError):
                pass  # retain the certified uniform witness
            else:
                if (min(x+y) >= 0 and sum(x) == sum(y) == rho > 0
                    and all(sum(v for j,v in zip(active,x) if j in e) <= 1 for e in sets)
                    and all(sum(v for e,v in zip(sets,y) if j in e) >= 1 for j in active)):
                    lo = hi = 1/rho
                    dual = (active, sets, x, y)
                    w = np.sqrt([float(v/rho) for v in x])[:, None]
        return Group(lo, hi, 'cover' if dual else 'uniform',
                     b @ np.linalg.svd(w.T, full_matrices=True)[2][1:].T, dual)

    # Greedy vertex-disjoint triangles. Each costs one unit of trace capacity.
    adj = {j:set() for j in active}
    for e in sets:
        for i,j in combinations(e, 2):
            adj[i].add(j)
            adj[j].add(i)
    if s == 2:
        used = set()
        for i,j,k in combinations(active, 3):
            if not used.intersection((i,j,k)) and j in adj[i] and {i,j} <= adj[k]:
                used.update((i,j,k))
        lo = max(lo, F(2, q-len(used)//3))

    if m == 2:  # singleton tasks, retain the uniform line
        return Group(lo, F(q-1,q), 'singletons', b @ (np.ones((q,1))/sqrt(q)))
    if m == 3 and all(len(e)==2 for e in sets):
        # For every pair, the 2x2 retained Gram matrix dominates (1-t)I.
        # Each triangle therefore requires >= 6(1-t) retained trace.
        packed = set()
        triangles = []
        for i,j,k in combinations(active,3):
            if not packed.intersection((i,j,k)) and j in adj[i] and {i,j} <= adj[k]:
                packed.update((i,j,k))
                triangles.append((i,j,k))
        # Perpendicular to the center row, every neighbor and every
        # additional disjoint edge consumes at least 1-t of unit energy.
        degree = 0
        for j in active:
            used = adj[j] | {j}
            count = len(adj[j])
            for e in sets:
                if used.isdisjoint(e):
                    used.update(e)
                    count += 1
            degree = max(degree, count)
        lo = max(lo, 1-F(2,q+3*len(triangles)), 1-F(1,degree))
        h = np.zeros((q,2))
        if len(packed)==q:
            for tri in triangles:
                h[[active.index(j) for j in tri]] = np.array(
                    [[1,0],[-.5,sqrt(3)/2],[-.5,-sqrt(3)/2]])*sqrt(2/q)
            return Group(lo, 1-F(1,q), 'triangle frame', b@h)
        sides = {}
        for root in active:
            if root in sides:
                continue
            sides[root] = 0
            stack = [root]
            while stack:
                j = stack.pop()
                for k in sorted(adj[j]):
                    if k not in sides:
                        sides[k] = 1-sides[j]
                        stack.append(k)
        if all(sides[i]!=sides[j] for i,j in sets):
            counts = [list(sides.values()).count(c) for c in (0,1)]
            for i,j in enumerate(active):
                c = sides[j]
                h[i,c] = 1/sqrt(counts[c])
            return Group(lo,1-F(1,max(counts)), 'two lines', b@h)
        if q==5 and all(len(v)==2 for v in adj.values()):
            # C5. Rational enclosure of (5+sqrt(5))/10.
            order = [active[0]]
            while len(order)<5:
                order.append(min(adj[order[-1]]-set(order)))
            for i,j in enumerate(order):
                angle = 2*np.pi*i/5
                h[active.index(j)] = np.array([np.cos(angle),np.sin(angle)])*sqrt(2/5)
            from math import isqrt
            d = 10**12
            a = isqrt(5*d*d)
            return Group(F(5*d+a,10*d), F(5*d+a+1,10*d), 'pentagon', b@h)

    # Balanced independent color classes realize the trace bound.
    # A zero row per disjoint triangle also permits the sharp triangle bound.
    if q <= 10 and s <= 4:
        def color(vertices, cap, classes):
            if not vertices:
                return classes
            j, *rest = vertices
            for c in range(min(len(classes)+1,s)):
                row = classes[c] if c < len(classes) else ()
                if len(row) < cap and adj[j].isdisjoint(row):
                    out = color(rest, cap, classes[:c]+[row+(j,)]+classes[c+1:])
                    if out:
                        return out
        for cap in range(q//s, 0, -1):
            for vertices in combinations(active, cap*s):
                classes = color(vertices, cap, [])
                if classes:
                    w = np.zeros((q,s))
                    for c,row in enumerate(classes):
                        w[[active.index(j) for j in row], c] = 1/sqrt(cap)
                    h = b @ np.linalg.svd(w.T, full_matrices=True)[2][s:].T
                    return Group(lo, F(1,cap), 'color', h, tuple(classes))
    return Group(lo, F(1), 'zero', b[:, :0])


def realize(h, targets):
    """Projector targets. Return positive assignment, normalized read and cores."""
    delta = np.column_stack((h, -h.sum(axis=1)))
    p = (1 + delta/(2*max(1., abs(delta).max()))) / delta.shape[1]
    a = p.T / p.sum(axis=0)[:,None]
    left, right = np.linalg.pinv(p), np.linalg.pinv(a)
    # Project onto the image of each target in the retained subspace.
    cores = {}
    for i,t in targets.items():
        u,d,_ = np.linalg.svd(h.T @ t, full_matrices=False)
        r = h @ u[:, d > 1e-10]
        cores[i] = left @ (r @ r.T) @ right
    return p, a, cores


def indices(mask):
    return [j for j in range(mask.bit_length()) if mask >> j & 1]


def partition(groups, k, L, side):
    """Minimax partition over at most L blocks. Anchor the first remaining bit."""
    @lru_cache(None)
    def dp(mask, left):
        best = getattr(groups[mask],side), (mask,)
        if left > 1 and best[0]:
            anchor = mask & -mask
            sub = (mask-1) & mask
            while sub:
                if sub & anchor and getattr(groups[sub],side) < best[0]:
                    other, path = dp(mask ^ sub, left-1)
                    best = min(best, (max(getattr(groups[sub],side),other), (sub,)+path))
                sub = (sub-1) & mask
        return best
    return dp((1<<k)-1, min(L,k))


class Family:
    def __init__(self,z,edges,m,limit=3000):
        z = np.asarray(z, dtype=float)
        self.edges = [frozenset(e) for e in edges]
        if (not self.edges or not isinstance(m,(int,np.integer)) or m < 1
            or z.ndim != 2 or not len(z)
            or not np.allclose(z.sum(0),0,atol=1e-10)
            or not np.allclose(z.T@z,np.eye(z.shape[1]),atol=1e-10,rtol=0)
            or any(not isinstance(j,(int,np.integer)) or not 0<=j<z.shape[1]
                   for e in self.edges for j in e)):
            raise ValueError('Expected centered orthonormal modes, valid tasks and positive width')
        self.m, self.k = m, len(self.edges)
        self.targets = [z[:,sorted(e)] @ z[:,sorted(e)].T for e in self.edges]
        self.groups = {mask:group(z,[self.edges[j] for j in indices(mask)],m,limit)
                       for mask in range(1,1<<self.k)}
        if any(not 0 <= g.lo <= g.hi <= 1 for g in self.groups.values()):
            raise ArithmeticError('inconsistent bounds')

    def solve(self,L,eps2):
        """Use Fraction for thresholds such as 1/3. Do not round sqrt(1/3)."""
        eps2 = F(eps2)
        if not isinstance(L,(int,np.integer)) or L < 1 or eps2 < 0:
            raise ValueError('positive template count and nonnegative squared tolerance required')
        lo, lower_path = partition(self.groups,self.k,L,'lo')
        hi, path = partition(self.groups,self.k,L,'hi')
        plan = []
        for mask in path:
            tasks = {j:self.targets[j] for j in indices(mask)}
            p,a,c = realize(self.groups[mask].keep, tasks)
            loss = max(np.linalg.norm(t-p@c[j]@a,2) for j,t in tasks.items())
            if (not np.isfinite(loss) or loss > sqrt(self.groups[mask].hi)+1e-8
                or p.min() <= 0 or not np.allclose(p.sum(1),1) or p.shape[1]>self.m):
                raise ArithmeticError('numerical witness failed verification')
            plan.append((p,a,c,float(loss)))
        status = 'yes' if hi <= eps2 else 'no' if lo > eps2 else 'unknown'
        return lo,hi,status,plan,lower_path


def transfer(lo,hi,delta,eps):
    """Squared reference bounds, unsquared perturbation and tolerance."""
    if not (0 <= lo <= hi and delta >= 0 and eps >= 0):
        raise ValueError('invalid bounds')
    a,b = max(0., sqrt(lo)-delta), sqrt(hi)+delta
    return a,b,'yes' if b <= eps else 'no' if a > eps else 'unknown'
