"""Numerical example and counts of matching theorems.

The example uses double precision and illustrates the theorems. No proof
uses it. The counts come from the two match columns of lean-overlap.csv.
"""
import csv
from math import ceil, erfc, exp, log, sqrt

from ouropen_emit import Emitter

LENGTH = 100
DOSES = (1, 10, 100, 1000)
SAMPLE = 0.4
FINER = SAMPLE / 4


def total_law(u):
    """Total quasi-steady-state law for k_on = k_cat = E = 1, k_off = 0."""
    return 2 * u / (2 + u + sqrt(4 + u * u))


def full_product(length, dose, end, sample=SAMPLE):
    """Final product / dose of the full pathway at multiples of `sample`.

    Constants k_on = k_cat = E = 1 and k_off = 0. The variables are the
    totals u_i = S_{i-1} + C_i and the complexes C_i. The first enzyme sees
    the whole dose and gets shorter substeps. It does not depend on the rest.
    """
    parts = max(4, ceil(sample * (4 + min(dose, sqrt(2 * end))) / 2.4))
    step = sample / parts
    fine = 2 * ceil(step * (dose + 4) / 4)
    small = step / fine
    total = [0.0] * length
    bound = [0.0] * length
    total[0], out, curve = float(dose), 0.0, [0.0]

    def first(u, b):
        return -b, (u - b) * (1 - b) - b

    def slope(u, b, feed):
        du, db = [], []
        for x, y in zip(u, b):
            du.append(feed - y)
            db.append((x - y) * (1 - y) - y)
            feed = y
        return du, db

    for _ in range(round(end / sample)):
        for _ in range(parts):
            u, b, feeds = total[0], bound[0], [bound[0]]
            for j in range(fine):
                a1, b1 = first(u, b)
                a2, b2 = first(u + small / 2 * a1, b + small / 2 * b1)
                a3, b3 = first(u + small / 2 * a2, b + small / 2 * b2)
                a4, b4 = first(u + small * a3, b + small * b3)
                u += small / 6 * (a1 + 2 * a2 + 2 * a3 + a4)
                b += small / 6 * (b1 + 2 * b2 + 2 * b3 + b4)
                if j + 1 in (fine // 2, fine):
                    feeds.append(b)
            if length == 1:
                # The rest of the dose is final product.
                total, bound, out = [u], [b], dose - u
                continue
            us, bs = total[1:], bound[1:]
            p1, q1 = slope(us, bs, feeds[0])
            y1 = [x + step / 2 * k for x, k in zip(us, p1)]
            z1 = [x + step / 2 * k for x, k in zip(bs, q1)]
            p2, q2 = slope(y1, z1, feeds[1])
            y2 = [x + step / 2 * k for x, k in zip(us, p2)]
            z2 = [x + step / 2 * k for x, k in zip(bs, q2)]
            p3, q3 = slope(y2, z2, feeds[1])
            y3 = [x + step * k for x, k in zip(us, p3)]
            z3 = [x + step * k for x, k in zip(bs, q3)]
            p4, q4 = slope(y3, z3, feeds[2])
            out += step / 6 * (bs[-1] + 2 * z1[-1] + 2 * z2[-1] + z3[-1])
            total = [u] + [x + step / 6 * (i + 2 * j + 2 * k + m)
                           for x, i, j, k, m in zip(us, p1, p2, p3, p4)]
            bound = [b] + [x + step / 6 * (i + 2 * j + 2 * k + m)
                           for x, i, j, k, m in zip(bs, q1, q2, q3, q4)]
        curve.append(out / dose)
    return curve


def chain_product(law, stages, dose, end, sample=SAMPLE):
    """Final product / dose of a reduced chain at multiples of `sample`."""
    x, out, curve, h = [float(dose)] + [0.0] * (stages - 1), 0.0, [0.0], sample

    def slope(y):
        rates = [law(v) for v in y]
        return [a - b for a, b in zip([0.0] + rates, rates)], rates[-1]

    for _ in range(round(end / sample)):
        k1, r1 = slope(x)
        k2, r2 = slope([a + h / 2 * k for a, k in zip(x, k1)])
        k3, r3 = slope([a + h / 2 * k for a, k in zip(x, k2)])
        k4, r4 = slope([a + h * k for a, k in zip(x, k3)])
        x = [a + h / 6 * (i + 2 * j + 2 * k + m)
             for a, i, j, k, m in zip(x, k1, k2, k3, k4)]
        out += h / 6 * (r1 + 2 * r2 + 2 * r3 + r4)
        curve.append(out / dose)
    return curve


def designs(length, lam):
    """The four reduced chains: name, law, number of stages."""
    return (('exact', lambda u: total_law(2 * u), 2 * length),
            ('curved', lambda u: 2 * u / (2 + u), 2 * length),
            ('plain', total_law, length),
            ('best', lambda u: total_law(lam * u) / lam, length))


def horizon(length, dose):
    """Heuristic end time for the examples at length 100.

    Check the delivered fractions for other inputs.
    """
    return 4.0 * length + 2.0 * dose


def greatest_gap(first, second):
    """Greatest difference of two curves over their common grid of times."""
    return max(abs(a - b) for a, b in zip(first, second))


def integrate(dose, sample, lam):
    """The pathway and the four chains at one dose and one grid of times.

    Returns the last value of the pathway and, for each chain, its last value
    and its greatest difference from the pathway.
    """
    end = horizon(LENGTH, dose)
    truth = full_product(LENGTH, dose, end, sample)
    rows = {}
    for name, law, stages in designs(LENGTH, lam):
        run = chain_product(law, stages, dose, end, sample)
        rows[name] = run[-1], greatest_gap(truth, run)
    return truth[-1], rows


def normal(z):
    return erfc(-z / sqrt(2)) / 2


def profile(z, q):
    """Approximate P(z, q) for positive q, using its q = 0 limit for q < 1e-9.

    Extreme tails can underflow.
    """
    if q < 1e-9:
        return normal(z)
    return 1 + log(normal(z) + exp(-q) * normal(-z)) / q


def largest(n, lam, sign=1.0):
    """Best signed profile gap found by grid search and local refinement.

    The search in z and log R can miss the supremum, especially when the
    gap approaches it only at infinity.
    """
    def gap(z, w):
        return sign * (profile(z, exp(w))
                       - profile(z / sqrt(n), lam * exp(w) / n))
    z, w, dz, dw = 0.0, 0.0, 0.5, 0.5
    points = [(gap(i * dz, j * dw), i * dz, j * dw)
              for i in range(-16, 9) for j in range(-12, 9)]
    best, z, w = max(points)
    while dz > 1e-6:
        points = [(gap(z + i * dz, w + j * dw), z + i * dz, w + j * dw)
                  for i in (-1, 0, 1) for j in (-1, 0, 1)]
        top = max(points)
        if top[0] > best:
            best, z, w = top
        else:
            dz, dw = dz / 2, dw / 2
    return best


def balance(n):
    """Estimate lambda for the example values of n > 1.

    Bisect [1, 2] using the approximate forward gap returned by largest.
    """
    low, high = 1.0, 2.0
    for _ in range(36):
        mid = (low + high) / 2
        if largest(n, mid) > 1 - 1 / mid:
            low = mid
        else:
            high = mid
    return (low + high) / 2


if __name__ == '__main__':
    out = Emitter()
    with open('lean-overlap.csv', encoding='utf-8', newline='') as data:
        matches = [(bool(row['DoseBlindRateLawMinimaxAccuracy']),
                    bool(row['TwoSharpStageCountThresholdsDoseBlind']))
                   for row in csv.DictReader(data)]
    out.emit('fixedMatches', sum(first for first, second in matches))
    out.emit('stageMatches', sum(second for first, second in matches))
    out.emit('sharedMatches', sum(first and second for first, second in matches))
    lam = balance(2.0)
    for n, key in ((1.1, 'wa'), (1.5, 'wb'), (2.0, 'wtwo'), (5.0, 'wfive'),
                   (10.0, 'wten')):
        out.emit(key, f'{100 * (1 - 1 / balance(n)):.1f}')
    out.emit('lamtwo', f'{lam:.3f}')
    plain = max(largest(2.0, 1.0), largest(2.0, 1.0, -1.0))
    out.emit('limplain', f'{100 * plain:.1f}')
    out.check('least error is below that of the unscaled law',
              1 - 1 / lam < plain)
    errors = {}
    for dose in DOSES:
        delivered, rows = integrate(dose, SAMPLE, lam)
        finer = integrate(dose, FINER, lam)[1]
        out.check(f'pathway has delivered the dose {dose}', delivered > 0.999)
        for name, (last, error) in rows.items():
            errors[name, dose] = error
            again = finer[name][1]
            out.emit(f'{name}{dose}', f'{100 * error:.1f}')
            out.check(f'{name} chain has delivered the dose {dose}',
                      last > 0.99)
            out.check(f'{name} entry at the dose {dose} has the same digits '
                      'on a grid four times as fine',
                      f'{100 * again:.1f}' == f'{100 * error:.1f}',
                      f'{100 * again:.3f} against {100 * error:.3f}')
    out.check('law with matched derivatives gets worse with the dose',
              all(errors['curved', a] < errors['curved', b]
                  for a, b in zip(DOSES, DOSES[1:])))
    worst = {name: max(errors[name, dose] for dose in DOSES)
             for name, _, _ in designs(LENGTH, lam)}
    out.check('exact chain has the smallest worst entry of the table',
              all(worst['exact'] < worst[name]
                  for name in ('curved', 'plain', 'best')))
    out.save()
