"""Exact transfer matrix for two-colour rectangular grids with a local majority rule."""

from collections import defaultdict


def make_model(height):
    """Return the one-column count, left vector, outgoing orbit indices and right vector."""
    columns = range(1 << height)
    full_mask = (1 << height) - 1
    bits = [tuple((col >> row) & 1 for row in range(height)) for col in columns]
    reverse = [sum(bit << (height - 1 - row) for row, bit in enumerate(col)) for col in bits]
    vertical = [
        [tuple(col[j] for j in (i - 1, i + 1) if 0 <= j < height) for i in range(height)]
        for col in bits
    ]

    def valid(left, middle, right):
        for i, colour in enumerate(bits[middle]):
            neighbours = vertical[middle][i]
            equal = neighbours.count(colour)
            degree = len(neighbours)
            if left is not None:
                equal += bits[left][i] == colour
                degree += 1
            if right is not None:
                equal += bits[right][i] == colour
                degree += 1
            if 2 * equal > degree:
                return False
        return True

    def representative(a, b):
        ra, rb = reverse[a], reverse[b]
        return min((a, b), (a ^ full_mask, b ^ full_mask),
                   (ra, rb), (ra ^ full_mask, rb ^ full_mask))

    groups = defaultdict(list)
    for a in columns:
        for b in columns:
            if valid(a ^ full_mask, a, b) and valid(a, b, b ^ full_mask):
                groups[representative(a, b)].append((a, b))

    state_index = {pair: index for index, group in enumerate(groups.values()) for pair in group}
    left_vector = []
    right_vector = []
    transitions = []
    for (a, b), group in groups.items():
        left_vector.append(sum(valid(None, l, r) for l, r in group if l & 1 == 0))
        right_vector.append(int(valid(a, b, None)))
        # The multiplicity of an orbit is its number of *individual* next columns.
        row = [state_index[b, c] for c in columns if (b, c) in state_index and valid(a, b, c)]
        transitions.append(row)
    first = sum(valid(None, c, None) for c in columns if c & 1 == 0)
    return first, left_vector, transitions, right_vector, len(state_index)


def sequence(model, last_index):
    """Index zero is a formal zero, and the positive indices count arrays."""
    first, left, rows, vector, _ = model
    values = [0, first]
    nonzero_left = [(i, v) for i, v in enumerate(left) if v]
    for n in range(2, last_index + 1):
        values.append(sum(weight * vector[i] for i, weight in nonzero_left))
        if n < last_index:
            vector = [sum(vector[j] for j in row) for row in rows]
    return values


def direct_count(height, length):
    """Independent exhaustive check from the grid definition, fixing square zero."""
    neighbours = []
    for i in range(height):
        for j in range(length):
            neighbours.append([
                r * length + c for r, c in ((i - 1, j), (i + 1, j), (i, j - 1), (i, j + 1))
                if 0 <= r < height and 0 <= c < length
            ])
    count = 0
    for board in range(0, 1 << (height * length), 2):
        for cell, adjacent in enumerate(neighbours):
            colour = (board >> cell) & 1
            equal = sum(((board >> nb) & 1) == colour for nb in adjacent)
            if 2 * equal > len(adjacent):
                break
        else:
            count += 1
    return count
