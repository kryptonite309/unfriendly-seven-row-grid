"""Recover a candidate denominator; only exact integer verification certifies the result."""

import json
from math import isqrt
from pathlib import Path
from grid_model import make_model, sequence


def modular_recurrence(values, p):
    current, previous = [1], [1]
    degree, shift, last_discrepancy = 0, 1, 1
    for i, value in enumerate(values):
        discrepancy = (value + sum(current[j] * values[i - j] for j in range(1, degree + 1))) % p
        if not discrepancy:
            shift += 1
            continue
        factor = discrepancy * pow(last_discrepancy, -1, p) % p
        saved = current[:]
        target = len(previous) + shift
        if len(current) < target:
            current.extend([0] * (target - len(current)))
        for j, v in enumerate(previous):
            current[j + shift] = (current[j + shift] - factor * v) % p
        if 2 * degree <= i:
            degree = i + 1 - degree
            previous, last_discrepancy, shift = saved, discrepancy, 1
        else:
            shift += 1
    return current[:degree + 1]


def primes():
    k = 1_000_000_007
    while True:
        if all(k % i for i in range(3, isqrt(k) + 1, 2)):
            yield k
        k += 2


def residual(values, q, n):
    return sum(q[j] * values[n-j] for j in range(min(n, len(q)-1) + 1))


def discover(height):
    model = make_model(height)
    dimension = len(model[2])
    print(f'Width {height}: {model[-1]} raw states, {dimension} orbits', flush=True)
    start = 16
    values = sequence(model, start + 2 * dimension + 4)
    print('First terms:', values[1:9], flush=True)
    partial, modulus, degree = [], 1, -1
    for p in primes():
        q_mod = modular_recurrence([a % p for a in values[start:]], p)
        if len(q_mod) - 1 < degree:
            continue
        if len(q_mod) - 1 > degree:
            degree = len(q_mod) - 1
            partial, modulus = [0] * (degree + 1), 1
        inverse = pow(modulus, -1, p)
        partial = [a + modulus * ((b - a) * inverse % p) for a, b in zip(partial, q_mod)]
        modulus *= p
        q = [a if 2 * a <= modulus else a - modulus for a in partial]
        if not residual(values, q, start + degree) and all(
            residual(values, q, n) == 0 for n in range(start + degree, start + degree + dimension)
        ):
            break
    while len(q) > 1 and not q[-1]:
        q.pop()
    numerator = [residual(values, q, n) for n in range(start + degree)]
    while numerator and not numerator[-1]:
        numerator.pop()
    data = {
        'height': height, 'sequence': f'A{183301 + height}', 'indexing': 'ascending powers of x; a(0)=0',
        'numerator': numerator, 'denominator': q,
    }
    print('degrees N, Q:', len(numerator)-1, len(q)-1, 'largest |q| digits:',
          len(str(max(map(abs, q)))), 'first q:', q[:7], 'last q:', q[-1], flush=True)
    return data


if __name__ == '__main__':
    reconstructed = [discover(height) for height in (3, 4, 5, 6, 7)]
    expected = json.loads(Path(__file__).with_name('recurrences.json').read_text(encoding='utf-8'))
    if reconstructed != expected:
        raise ValueError('Independent reconstruction differs from the saved polynomials')
    print('All five numerator/denominator pairs reproduced exactly.')
