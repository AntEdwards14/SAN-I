"""B4: exact rational LP certificates and numerical recovery of positive SANs.
Run python3 experiments/edge_cover.py (NumPy). Vertex enumeration is for small tests only.
"""
from fractions import Fraction as F
from itertools import combinations
import numpy as np


def maximize(a, b, sign):
    """Enumerate bases numerically, accept only exact rational feasible vertices."""
    d = a.shape[1]
    best = None
    for subset in combinations(range(len(b)), d):
        try:
            trial = np.linalg.solve(a[list(subset)], b[list(subset)])
        except np.linalg.LinAlgError:
            continue
        if not np.isfinite(trial).all() or (a @ trial > b + 1e-8).any():
            continue
        if best is not None and sign * trial.sum() < float(sign * sum(best)) + 1e-9:
            continue
        x = [F(float(t)).limit_denominator(100000) for t in trial]
        if all(sum(int(c)*v for c, v in zip(row, x)) <= int(rhs) for row, rhs in zip(a, b)):
            best = x
    if best is None:
        raise ValueError("No certificate recovered")
    return best


def certificate(edges):
    # Index the union only. Repetitions and empty tasks are allowed.
    active = sorted(set().union(*edges))
    if not active:
        raise ValueError("q=0: no active coordinate to discard")
    m = np.array([[int(j in edge) for j in active] for edge in edges], dtype=int)
    n, q = m.shape
    x = maximize(np.vstack([m, -np.eye(q)]), np.r_[np.ones(n), np.zeros(q)], 1)
    y = maximize(np.vstack([-m.T, -np.eye(n)]), np.r_[-np.ones(q), np.zeros(n)], -1)
    rho = sum(x)
    assert rho == sum(y) > 0 and min(x+y) >= 0
    assert all(sum(t for j, t in zip(active, x) if j in e) <= 1 for e in edges)
    assert all(sum(t for e, t in zip(edges, y) if j in e) >= 1 for j in active)
    return m, x, y, rho


def verify(edges, rng):
    m, x, _, rho = certificate(edges)
    q = len(x)
    n = q + 3  # ambient space includes unused directions
    z = np.linalg.qr(np.column_stack([np.ones(n), rng.normal(size=(n, q))]))[0][:, 1:]
    w = np.sqrt([float(t/rho) for t in x])
    h = z @ np.linalg.svd(w[None, :], full_matrices=True)[2][1:].T
    delta = np.column_stack([h, -h.sum(axis=1)])
    p = (1 + delta / (2 * max(1., np.abs(delta).max()))) / q
    assert p.min() > 0 and np.allclose(p.sum(axis=1), 1)
    read = p.T / p.sum(axis=0)[:, None]
    left, right = np.linalg.pinv(p), np.linalg.pinv(read)
    losses = []
    for row in m:
        v = row*w
        a = v @ v
        correction = np.outer(v, w) + np.outer(w, v) - a*np.eye(q)
        t = z @ np.diag(row) @ z.T
        target = t - z @ correction @ z.T
        core = left @ target @ right
        actual = p @ core @ read
        assert np.max(np.abs(actual-target)) < 1e-10
        loss = np.linalg.norm(t-actual, 2)
        assert abs(loss**2-a) < 1e-10
        losses.append(loss)
    gap = abs(max(losses)**2 - float(1/rho))
    assert gap < 1e-10
    return q, rho, max(losses), gap


def main():
    rng = np.random.default_rng(314159)
    examples = {
        'triangle': '12 23 31', 'path': '12 23 34', 'star': '12 13 14',
        'pentagon': '12 23 34 45 51', 'cyclic triples': '123 234 345 145 125',
        'one mode': '1', 'single full task': '1234', 'singletons': '1 2 3 4',
        'duplicate': '12 12 23 34', 'gapped labels': '19 97 78',
        'empty task': '- 12 23 34',
    }
    gaps = []
    for name, raw in examples.items():
        q, rho, loss, gap = verify([set(e) if e != '-' else set() for e in raw.split()], rng)
        gaps.append(gap)
        print(f'{name:18s} q={q} rho={str(rho):4s} error={loss:.9f}')
    for _ in range(40):
        q, k = rng.integers(1, 6, size=2)
        edges = [set(np.flatnonzero(rng.random(q) < .45)) for _ in range(k)]
        for j in range(q):
            edges[rng.integers(k)].add(j)
        gaps.append(verify(edges, rng)[-1])
    try:
        certificate([set()])
    except ValueError as exc:
        assert 'q=0' in str(exc)
    else:
        raise AssertionError('empty union should be excluded')
    print(f'seed=314159, {len(gaps)} cases, max squared error gap={max(gaps):.3e}')


if __name__ == '__main__':
    main()
