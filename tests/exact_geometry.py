"""Independent exact stress tests for the oriented numerical envelope."""
from collections import Counter
from fractions import Fraction as Q
from random import Random

BETA = Q(49, 72)
VERTICES = (
    (Q(1, 6), Q(1, 6), Q(1, 6), Q(1, 2)),
    (Q(1, 6), Q(1, 6), Q(1, 2), Q(1, 6)),
    (Q(1, 4),) * 4,
    (Q(1, 3), Q(0), Q(0), Q(2, 3)),
    (Q(1, 3), Q(0), Q(1, 3), Q(1, 3)),
    (Q(1, 2), Q(0), Q(0), Q(1, 2)),
)


def balanced(shape):
    a, b, e, c = shape
    d = sum(shape)
    return min(shape) >= 0 and d > 0 and d <= 3 * (a + b) <= 2 * d and d <= 3 * (a + e) <= 2 * d


def orientation(shape):
    a, b, e, c = shape
    flip_first = (e, c, a, b)
    flip_second = (b, a, c, e)
    exchange = (a, e, b, c)
    a, b, e, c = min((shape, flip_first, flip_second, exchange), key=lambda v: v[1])
    return (a, b, e, c) if a <= c else (c, b, e, a)


def upper(c, e, b):
    if b * (c + e) <= c * e:
        return c + e
    assert min(c, e, b) > 0
    return Q((c * e + c * b + e * b) ** 2, 4 * c * e * b)


def check_chain(shape):
    a, b, e, c = shape
    d = sum(shape)
    r = a + b
    assert balanced(shape) and b <= a <= c and b <= e and d <= 3 * r and 2 * r <= d
    assert d - r - b > 0 and 2 * d - 3 * r > 0
    assert (BETA * d - (d - r)) * (16 * d - 24 * r) - r**2 == (
        r - Q(d, 3)
    ) * (46 * Q(d, 3) - 25 * r)
    assert upper(c, e, b) <= d - r + Q(b * b, 4 * (d - r - b))
    assert d - r + Q(b * b, 4 * (d - r - b)) <= d - r + Q(r * r, 16 * d - 24 * r)
    assert d - r + Q(r * r, 16 * d - 24 * r) <= BETA * d


def recover_weights(shape):
    a, b, e, c = shape
    r = a + b
    rho = 6 * r - 2
    t = 2 * b / r
    u = (e - b) / (1 - 2 * r) if r < Q(1, 2) else Q(0)
    return ((1 - rho) * t * (1 - u), (1 - rho) * t * u, rho * t,
            (1 - rho) * (1 - t) * (1 - u), (1 - rho) * (1 - t) * u, rho * (1 - t))


def mix(weights):
    return tuple(sum(w * v[i] for w, v in zip(weights, VERTICES)) for i in range(4))


if __name__ == "__main__":
    values = [upper(c, e, b) for a, b, e, c in VERTICES]
    assert values == [BETA, BETA, Q(9, 16), Q(2, 3), Q(2, 3), Q(1, 2)]
    assert all(recover_weights(v)[i] == 1 for i, v in enumerate(VERTICES))
    print("Six exact vertex values:", ", ".join(map(str, values)))

    counts = Counter()
    for d in range(2, 33):
        for a in range(d + 1):
            for b in range(d - a + 1):
                for e in range(d - a - b + 1):
                    shape = (a, b, e, d - a - b - e)
                    if not balanced(shape):
                        continue
                    oriented = orientation(shape)
                    check_chain(oriented)
                    aa, bb, ee, cc = oriented
                    delta = bb * (cc + ee) - cc * ee
                    counts["boundary" if delta == 0 else "first" if delta < 0 else "second"] += 1
                    counts["already oriented"] += int(oriented == shape)
                    counts["has empty region"] += int(min(oriented) == 0)
    assert all(counts[k] for k in ("first", "second", "boundary", "has empty region"))
    assert not balanced((1, 1, 1, 9))
    assert orientation((3, 1, 1, 1)) == (1, 1, 1, 3)
    print("Balanced integer shapes by case, degrees 2–32:", dict(counts))

    rng = Random(2026120114)
    for i in range(300):
        a = [rng.randrange(30) for _ in VERTICES]
        a[i % len(a)] += 1
        p = mix([Q(x, sum(a)) for x in a])
        recovered = recover_weights(p)
        assert min(recovered) >= 0 and sum(recovered) == 1 and mix(recovered) == p
        check_chain(p)
    print("300 exact rational convex combinations reconstructed and audited.")
