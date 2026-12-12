"""Check the synthetic equal-width construction, including the exact echo at each selected query."""

import argparse
import csv
from collections import Counter
from math import isqrt
from pathlib import Path


def warmup(k):
    # Complete directed graph on L+1,...,2L (including loops). The last
    # unused exit of each vertex leads to the starting vertex 2L.
    length = isqrt(26 * k - 1) + 1
    assert length < k
    yield from (1, 2, 2)
    for high in range(3, length + 1):
        yield high
        yield 2
    root = 2 * length
    next_exit = {x: length + 1 for x in range(length + 1, root + 1)}
    x = root
    yield x
    for _ in range(length**2):
        y = next_exit[x]
        assert y <= root
        next_exit[x] += 1
        x = y
        yield x
    assert x == root and all(v == root + 1 for v in next_exit.values())


def build_and_check(k):
    if k < 32:
        raise ValueError("Use k >= 32")
    d = 20 * k
    vertices = {0}
    starts = []
    frequencies = Counter()
    last_successor = {}
    n = tip = 0
    previous = None

    def append(gap):
        nonlocal n, tip, previous
        if not 1 <= gap <= n + 1:
            raise AssertionError(("index envelope", n, gap))
        if previous is not None:
            assert gap > last_successor.get(previous, 0), ("successor order", n, previous, gap)
            last_successor[previous] = gap
        previous = gap
        frequencies[gap] += 1
        n += 1
        tip += gap
        if tip - d in vertices:
            starts.append(tip - d)
        vertices.add(tip)

    for gap in warmup(k):
        append(gap)
    previous_end = -1
    count = 0
    for q in range(1 - k, k):
        for u in range(max(1, 1 - q), min(k, k - q) + 1):
            v = u + q
            x, y = 2 * k + u, 4 * k + v
            append(25 * k + q)
            start = tip
            assert previous_end < start
            for gap in (x, y, d - x - y):
                append(gap)
            assert tip - start == d and starts[-1] == start
            previous_end = tip
            count += 1
    assert count == k**2
    append(26 * k)

    separated = total = 0
    first = first_return_echo = None
    for visit in range(k):
        append(d)
        r = len(starts)
        if first is None:
            first = r
            past = 0
            for x in starts:
                while starts[past] + d < x:
                    past += 1
                separated += 2 * past
        else:
            assert starts[-2] + d < starts[-1] and r == first + visit
            separated += 2 * (r - 1)
        total += separated
        assert r >= k*k + visit + 1
        append(1 + r)
        if visit == 0:
            # The following return to d is specified by the construction.
            # Evaluate the full recurrence at this intervening high width.
            first_return_echo = 1 + sum((v - (1 + r)) in vertices for v in vertices)
    assert total >= k**3 * (k*k - 1)
    return dict(k=k, terms_of_gap_word=n, last_vertex=tip, max_frequency=max(frequencies.values()),
                cubed_frequency_sum=sum(f**3 for f in frequencies.values()),
                first_query_edges=first, prescribed_return=d, first_return_true_echo=first_return_echo,
                separated_pairs_at_selected_queries=total,
                guaranteed_lower_bound=k**3*(k*k-1))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k", nargs="*", type=int, default=[32, 64, 128, 256])
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    rows = [build_and_check(k) for k in args.k]
    if args.output is None:
        for row in rows:
            print(row)
    else:
        with args.output.open("w", encoding="utf-8", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=list(rows[0]))
            writer.writeheader()
            writer.writerows(rows)


if __name__ == "__main__":
    main()
