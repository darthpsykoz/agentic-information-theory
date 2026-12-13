"""Exact finite checks for the signed hard-core strip correction."""

from fractions import Fraction
from itertools import combinations, product
from math import prod


def bipartition(size, edges):
    colors = {0: 0}
    while True:
        old_size = len(colors)
        for a, b in edges:
            if a in colors:
                colors.setdefault(b, 1 - colors[a])
            if b in colors:
                colors.setdefault(a, 1 - colors[b])
        if len(colors) == old_size:
            break
    if len(colors) == size and all(colors[a] != colors[b] for a, b in edges):
        return sum(1 << vertex for vertex, color in colors.items() if color)
    return None


def transfer(size, edges, activities):
    edge_masks = [(1 << a) | (1 << b) for a, b in edges]
    states = [
        state for state in range(1 << size)
        if all(state & edge != edge for edge in edge_masks)
    ]
    weights = [
        prod(activity for i, activity in enumerate(activities) if state & (1 << i))
        for state in states
    ]
    matrix = [
        [0 if a & b else weight for b, weight in zip(states, weights)]
        for a in states
    ]
    return states, matrix


def multiply(matrix, vector):
    return [sum(a * b for a, b in zip(row, vector)) for row in matrix]


def check_coupling(size, edges, right, activities, columns):
    states, matrix = transfer(size, edges, activities)
    gauge = [state ^ right for state in states]
    covers = [
        (i, j) for i, a in enumerate(gauge) for j, b in enumerate(gauge)
        if (a & b) == a and (a ^ b).bit_count() == 1
    ]
    singleton = [states.index(1 << v) for v in range(size)]
    tail = [1] * len(states)
    for _ in range(columns - 1):
        tail = multiply(matrix, tail)
    totals = multiply(matrix, tail)
    kernel = [
        [Fraction(weight * count, total) for weight, count in zip(row, tail)]
        for row, total in zip(matrix, totals)
    ]
    eta = min(Fraction(1, 1 + activity) for activity in activities)
    comparisons = 0
    for indicator in range(1, (1 << len(states)) - 1):
        f = [(indicator >> i) & 1 for i in range(len(states))]
        if any(f[i] > f[j] for i, j in covers):
            continue
        assert f[gauge.index((1 << size) - 1)] - f[gauge.index(0)] == 1
        kf = [-value for value in multiply(kernel, f)]
        bf = [-value for value in multiply(kernel, kf)]
        for i, j in covers:
            vertex = (gauge[i] ^ gauge[j]).bit_length() - 1
            assert kf[j] - kf[i] >= eta**(size + 2) * abs(f[singleton[vertex]] - f[0])
            assert bf[j] - bf[i] >= eta**(5 * size + 1)
        for index in singleton:
            assert abs(kf[index] - kf[0]) >= eta**(4 * size - 1)
        comparisons += 2 * len(covers) + size
    return comparisons


def check_traces(size, edges, activities, seam):
    states, matrix = transfer(size, edges, activities)
    count = len(states)
    permutation = [
        states.index(sum(1 << seam[i] for i in range(size) if state & (1 << i)))
        for state in states
    ]
    right = bipartition(size, edges)
    assert right is not None
    permuted_right = sum(1 << seam[i] for i in range(size) if right & (1 << i))
    assert permuted_right in (right, ((1 << size) - 1) ^ right)
    sign = 1 if permuted_right == right else -1

    # Coordinate ratios enclose the Perron root without floating point.
    vector = [1] * count
    for _ in range(160):
        vector = multiply(matrix, vector)
    ratios = [Fraction(a, b) for a, b in zip(multiply(matrix, vector), vector)]
    lower, upper = min(ratios), max(ratios)

    vectors = [[int(i == start) for i in range(count)] for start in range(count)]
    for n in range(1, 13):
        vectors = [multiply(matrix, vector) for vector in vectors]
        if n < 3:
            continue
        trace = sum(vectors[permutation[i]][i] for i in range(count))
        if n == 3:
            weights = matrix[0]
            enumerated = sum(
                weights[a] * weights[b] * weights[c]
                for a, b, c in product(range(count), repeat=3)
                if not (states[a] & states[b] or states[b] & states[c]
                        or states[c] & states[permutation[a]])
            )
            assert trace == enumerated
        if sign * (-1)**n > 0:
            assert upper**n < trace
        else:
            assert trace < lower**n
    return 10


def main():
    coupling_checks = trace_checks = 0
    for size in range(1, 5):
        possible_edges = list(combinations(range(size), 2))
        for mask in range(1 << len(possible_edges)):
            edges = [edge for j, edge in enumerate(possible_edges) if mask & (1 << j)]
            right = bipartition(size, edges)
            if right is None:
                continue
            for activities in ([1] * size, list(range(2, size + 2))):
                for columns in (2, 5):
                    coupling_checks += check_coupling(size, edges, right, activities, columns)

    for size in range(1, 7):
        path = [(i, i + 1) for i in range(size - 1)]
        identity = tuple(range(size))
        reflection = tuple(reversed(identity))
        for seam in {identity, reflection}:
            trace_checks += check_traces(size, path, [1] * size, seam)
        trace_checks += check_traces(size, path, list(range(2, size + 2)), identity)
        if size in (4, 6):
            cycle = path + [(0, size - 1)]
            shift = tuple((i + 1) % size for i in range(size))
            for seam in (identity, shift):
                trace_checks += check_traces(size, cycle, [1] * size, seam)

    print(f"{coupling_checks} rational coupling inequalities passed.")
    print(f"{trace_checks} exact twisted or ordinary trace signs passed.")


if __name__ == "__main__":
    main()
