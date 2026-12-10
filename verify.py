"""Verify all rational generating functions and the seven-row parity theorem offline.

Run with Python 3.9+ in the extracted directory. No external packages are required.
Coefficients in recurrences.json are exact integers in ascending powers of x.
"""

import json
from pathlib import Path

from grid_model import direct_count, make_model, sequence


def require(condition, message):
    if not condition:
        raise ValueError(message)


def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def remainder(a, b, prime):
    """Polynomial remainder over the prime field; coefficients run low to high."""
    a = trim([c % prime for c in a])
    inv = pow(b[-1], -1, prime)
    while len(a) >= len(b):
        shift = len(a) - len(b)
        scale = a[-1] * inv % prime
        for j, c in enumerate(b):
            a[shift+j] = (a[shift+j] - scale * c) % prime
        trim(a)
    return a


def gcd_degree(a, b, prime):
    a, b = (trim([x % prime for x in p]) for p in (a, b))
    while b:
        a, b = b, remainder(a, b, prime)
    return len(a) - 1


def apply_matrix(rows, vector):
    return [sum(vector[j] for j in row) for row in rows]


def numerator_coefficient(values, denominator, n):
    return sum(q * values[n-j] for j, q in enumerate(denominator[:n+1]))


def binary_polynomial(coefficients):
    return sum((c % 2) << i for i, c in enumerate(coefficients))


def binary_divmod(a, b):
    """Bit i is the coefficient of x^i in F_2[x]."""
    if not b:
        raise ZeroDivisionError()
    quotient = 0
    while a and a.bit_length() >= b.bit_length():
        shift = a.bit_length() - b.bit_length()
        quotient ^= 1 << shift
        a ^= b << shift
    return quotient, a


def parity_check(numerator, denominator):
    a, b = binary_polynomial(numerator), binary_polynomial(denominator)
    g, r = a, b
    while r:
        g, r = r, binary_divmod(g, r)[1]
    p, q = binary_divmod(a, g)[0], binary_divmod(b, g)[0]
    require((p, q) == (0x2EEB8, 0x1DAE3), 'Reduced parity polynomials differ')
    require(binary_divmod(p, q) == (0x3, 0x819D), 'Parity polynomial part differs')
    period = 3066
    factors = (2, 3, 7, 73)  # The distinct primes dividing 3066.
    require(binary_divmod((1 << period) ^ 1, q)[1] == 0, 'Proposed parity period fails')
    remainders = [binary_divmod((1 << (period // prime)) ^ 1, q)[1] for prime in factors]
    require(remainders == [0x454D, 0x6ABC, 0x18C8, 0x07A1], 'Parity period is not certified minimal')
    parity = []
    for n in range(period + 2):
        bit = (p >> n) & 1
        for j in range(1, min(n + 1, q.bit_length())):
            if (q >> j) & 1:
                bit ^= parity[n-j]
        parity.append(bit)
    require((parity[1], parity[3067]) == (0, 1), 'Incorrect first periodic index')
    require(sum(parity[2:]) == 1556, 'Incorrect number of odd terms per period')
    print('Parity: least period 3066 from n=2; 1556 odd entries in each period.')


def verify_case(case):
    h = case['height']
    numerator, denominator = case['numerator'], case['denominator']
    m, d = len(numerator) - 1, len(denominator) - 1
    require(denominator[0] == 1 and numerator[-1] and denominator[-1], 'Invalid normalization')
    model = make_model(h)
    _, left, rows, right, nstates = model
    dim = len(rows)
    # For n >= d+2 the residual is a scalar matrix-power sequence of dimension dim.
    begin = max(m + 1, d + 2)
    values = sequence(model, begin + dim - 1)
    for n in range(len(values)):
        expected = numerator[n] if n <= m else 0
        require(numerator_coefficient(values, denominator, n) == expected,
                f'Wrong coefficient at height {h}, index {n}')
    # The leading degree is retained modulo 101; coprimality in F_101 implies it over Q.
    require(denominator[-1] % 101 and gcd_degree(numerator, denominator, 101) == 0,
            f'Minimal denominator not verified, height {h}')
    require(direct_count(h, 2) == values[2], f'Independent two-column count failed, height {h}')
    if h == 7:
        require((nstates, dim, m, d) == (2344, 603, 249, 248), 'Unexpected seven-row sizes')
        require(numerator[-1] == -327680, 'Incorrect last nonzero residual')
        w = right[:]
        for coefficient in denominator[1:]:
            w = [u + coefficient * v for u, v in zip(apply_matrix(rows, w), right)]
        require(sum(entry != 0 for entry in w) == 70, 'Unexpected support of the witness')
        require(sum(l * s for l, s in zip(left, w)) == 0, 'Left boundary failed')
        require(not any(apply_matrix(rows, w)), 'Integer vector certificate failed')
        parity_check(numerator, denominator)
    print(f'h={h}: states {nstates}, orbits {dim}, degrees (N,Q)=({m},{d}), '
          f'recurrence from n={m+1}, gcd mod 101 has degree zero.')


if __name__ == '__main__':
    cases = json.loads(Path(__file__).with_name('recurrences.json').read_text(encoding='utf-8'))
    require([entry['height'] for entry in cases] == [3, 4, 5, 6, 7], 'Wrong set of widths')
    for case in cases:
        verify_case(case)
    print('All exact certificates passed.')
