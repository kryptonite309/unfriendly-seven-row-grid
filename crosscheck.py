"""Second implementation: scan raw column pairs using bit-parallel majority tests.

Optional command-line argument: a local OEIS b183308.txt table, with its 200 entries.
This program does not use the states, transitions or counting code in grid_model.py.
"""

import argparse
import hashlib
import json
from functools import lru_cache
from pathlib import Path


def raw_counts(height, last, symmetric_only=False):
    mask = (1 << height) - 1
    edge = 1 | (1 << (height - 1))
    columns = range(mask + 1)
    if symmetric_only:
        columns = [v for v in columns if f'{v:0{height}b}' == f'{v:0{height}b}'[::-1]]
    # Each mask marks rows whose neighbour in this direction is present and equal.
    up = [~(v ^ (v << 1)) & (mask ^ 1) for v in range(mask + 1)]
    down = [~(v ^ (v >> 1)) & (mask >> 1) for v in range(mask + 1)]

    def valid_end(b, a):
        side = mask ^ (a ^ b)
        return not ((up[b] & down[b]) | (side & (up[b] | down[b])))

    @lru_cache(None)
    def next_pairs(a, b):
        upper, lower = up[b], down[b]
        left = mask ^ (a ^ b)
        out = []
        for c in columns:
            right = mask ^ (b ^ c)
            two = (upper & lower) | (left & right) | ((upper | lower) & (left | right))
            three = ((upper & lower) & (left | right)) | ((left & right) & (upper | lower))
            if not ((two & edge) | three):
                out.append((b, c))
        return out

    first = sum(1 for b in columns if not (b & 1) and not (up[b] & down[b])
                and not ((up[b] | down[b]) & edge))
    values = [0, first % 2 if symmetric_only else first]
    counts = {(a, b): 1 for a in columns if a & 1 == 0 for b in columns if valid_end(a, b)}
    ends = {(a, b) for a in columns for b in columns if valid_end(b, a)}
    for n in range(2, last + 1):
        total = sum(counts.get(pair, 0) for pair in ends)
        values.append(total % 2 if symmetric_only else total)
        if n == last:
            break
        after = {}
        for pair, ways in counts.items():
            for other in next_pairs(*pair):
                after[other] = after.get(other, 0) + ways
        counts = ({pair: 1 for pair, ways in after.items() if ways % 2} if symmetric_only else after)
    return values


def series(numerator, denominator, last, modulus=None):
    values = []
    for n in range(last + 1):
        term = numerator[n] if n < len(numerator) else 0
        term -= sum(denominator[j] * values[n-j] for j in range(1, min(n+1, len(denominator))))
        values.append(term if modulus is None else term % modulus)
    return values


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--oeis-table', type=Path)
    args = parser.parse_args()
    cases = json.loads(Path(__file__).with_name('recurrences.json').read_text(encoding='utf-8'))
    case = next(entry for entry in cases if entry['height'] == 7)
    p, q = case['numerator'], case['denominator']
    end = 270
    exact = raw_counts(7, end)
    if exact != series(p, q, end):
        raise ValueError('Raw transfer disagrees with the certified generating function')
    print(f'Independent full-state count agrees at n=1..{end}.')
    if args.oeis_table:
        pairs = [line.split() for line in args.oeis_table.read_text(encoding='utf-8-sig').splitlines()
                 if line.strip() and not line.lstrip().startswith('#')]
        table = {int(index): int(value) for index, value in pairs}
        if table != dict(enumerate(exact[1:201], 1)):
            raise ValueError('OEIS data or index set differs')
        print('Hardin table agrees at all 200 indices. SHA256:',
              hashlib.sha256(args.oeis_table.read_bytes()).hexdigest())
    # On complement-classes a row reflection fixes precisely the symmetric boards:
    # equality to one's reflected complement is impossible on the middle row.
    end = 2 * 3066 + 1
    symmetric = raw_counts(7, end, symmetric_only=True)
    if symmetric != series([v % 2 for v in p], [v % 2 for v in q], end, 2):
        raise ValueError('Reflection-only counts disagree with the predicted parity')
    print(f'Independent reflection count agrees with parity at n=1..{end}.')
