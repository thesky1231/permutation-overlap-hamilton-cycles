"""Compute small overlap-graph Hamiltonian counts with integer arithmetic."""

from itertools import permutations
from math import factorial


def pattern(values):
    """Return the indices in increasing order of their values."""
    return tuple(sorted(range(len(values)), key=values.__getitem__))


def determinant(matrix):
    """Bareiss fraction-free elimination on a copy of the input matrix."""
    if not matrix:
        return 1
    rows = [row[:] for row in matrix]
    size = len(rows)
    previous = 1
    sign = 1
    for pivot in range(size - 1):
        if rows[pivot][pivot] == 0:
            other = next((i for i in range(pivot + 1, size) if rows[i][pivot]), None)
            if other is None:
                return 0
            rows[pivot], rows[other] = rows[other], rows[pivot]
            sign = -sign
        diagonal = rows[pivot][pivot]
        for i in range(pivot + 1, size):
            for j in range(pivot + 1, size):
                numerator = rows[i][j] * diagonal - rows[i][pivot] * rows[pivot][j]
                rows[i][j], remainder = divmod(numerator, previous)
                assert remainder == 0
            rows[i][pivot] = 0
        previous = diagonal
    return sign * rows[-1][-1]


def adjacency(n):
    indices = {order: i for i, order in enumerate(permutations(range(n - 1)))}
    matrix = [[0] * len(indices) for _ in indices]
    for order in permutations(range(n)):
        source = indices[pattern(order[:-1])]
        target = indices[pattern(order[1:])]
        matrix[source][target] += 1
    assert all(sum(row) == n for row in matrix)
    assert all(sum(column) == n for column in zip(*matrix))
    return matrix


def counts(n):
    matrix = adjacency(n)
    size = factorial(n - 1)
    cofactors = []
    for root in range(size):
        laplacian_minor = [
            [n * (i == j) - matrix[i][j] for j in range(size) if j != root]
            for i in range(size) if i != root
        ]
        cofactors.append(determinant(laplacian_minor))
    assert all(trees == cofactors[0] for trees in cofactors)
    trees = cofactors[0]
    return trees, trees * size**size


def brute_cycles(n):
    """Direct fixed-start Hamiltonian count, independent of matrix-tree and BEST."""
    vertices = list(permutations(range(n)))
    next_vertices = {
        vertex: [other for other in vertices if pattern(vertex[1:]) == pattern(other[:-1])]
        for vertex in vertices
    }
    first = vertices[0]

    def extend(last, visited):
        if len(visited) == len(vertices):
            return int(first in next_vertices[last])
        return sum(extend(vertex, visited | {vertex}) for vertex in next_vertices[last]
                   if vertex not in visited)

    return extend(first, {first})


if __name__ == "__main__":
    assert adjacency(3) == [[1, 2], [2, 1]]
    expected = {2: (1, 1), 3: (2, 8), 4: (280, 13_063_680)}
    # Richard Stanley, comments on MathOverflow question 203562.
    expected[5] = (t := 2**11 * 3**5 * 5**6 * 13**2 * 17 * 47, t * factorial(4)**24)
    for n in range(2, 6):
        trees, cycles = counts(n)
        if n in expected:
            assert (trees, cycles) == expected[n]
        if n <= 3:
            assert cycles == brute_cycles(n)
        print(f"n={n}: arborescences={trees}, Hamiltonian cycles={cycles}")
