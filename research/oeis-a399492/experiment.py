"""Exact counts of ordered pairs of equal-width edges in OEIS A399492.

For i=0,...,N-1 let g_i=a(i+1)-a(i). E_i contains (l,j) with
l<j<=i+1 and a(j)-a(l)=g_i. Counts include both orders and the diagonal.
Run with Python 3.10+; --bfile accepts a local copy of the official b-file.
"""

import argparse
from bisect import bisect_left
import csv
import hashlib
from pathlib import Path
from typing import NamedTuple
from urllib.request import Request, urlopen


BFILE = "https://oeis.org/A399492/b399492.txt"
SIZES = (64, 128, 256, 512, 1024, 2048, 4096, 8192, 9999)


class Counts(NamedTuple):
    separated: int
    interleaved: int
    shared: int


def classify_sorted(starts, width):
    """Classify ordered pairs from sorted left endpoints; all edges have the same width."""
    separated = interleaved = touching = past = 0
    for index, right_start in enumerate(starts):
        while past < index and starts[past] + width < right_start:
            past += 1
        meets = int(past < index and starts[past] + width == right_start)
        separated += past
        touching += meets
        interleaved += index - past - meets
    return Counts(2 * separated, 2 * interleaved, len(starts) + 2 * touching)


def brute_prefix(limit):
    """Independent recurrence and classification from vertex indices and Cartesian products."""
    values = [0, 1]
    checks = []
    for i in range(limit):
        gap = values[i + 1] - values[i]
        edges = [(left, right) for right in range(1, i + 2) for left in range(right)
                 if values[right] - values[left] == gap]
        separated = interleaved = shared = 0
        for a, b in edges:
            for c, d in edges:
                if a == c or a == d or b == c or b == d:
                    shared += 1
                elif b < c or d < a:
                    separated += 1
                elif a < c < b < d or c < a < d < b:
                    interleaved += 1
                else:
                    raise AssertionError((a, b, c, d))
        checks.append((len(edges), Counts(separated, interleaved, shared)))
        values.append(values[-1] + 1 + len(edges))
    return values, checks


def reference_values(source):
    if source is None:
        request = Request(BFILE, headers={"User-Agent": "A399492-local-verification/1.0"})
        with urlopen(request, timeout=30) as response:
            raw = response.read()
    else:
        raw = source.read_bytes()
    reference = []
    for line in raw.decode("utf-8-sig").splitlines():
        line = line.partition("#")[0].strip()
        if line:
            index, value = map(int, line.split())
            if index != len(reference):
                raise ValueError(f"Expected b-file index {len(reference)}, found {index}")
            reference.append(value)
    return reference, hashlib.sha256(raw).hexdigest()


def measure(sizes, reference, brute_limit=64):
    limit = max(sizes)
    if len(reference) <= limit:
        raise ValueError(f"b-file ends at {len(reference)-1}, need index {limit}")
    brute_values, brute_counts = brute_prefix(min(brute_limit, limit))
    values = [0, 1]
    # g_i <= i+1 since each right endpoint admits at most one left endpoint.
    # Thus differences larger than limit cannot be queried at these sizes.
    starts_by_width = [[] for _ in range(limit + 1)]
    separated = interleaved = shared = sum_edges = sum_squares = 0
    results = []
    for n in range(1, limit + 1):
        tip = values[n]
        first = bisect_left(values, tip - limit, hi=n)
        for left in range(first, n):
            width = tip - values[left]
            starts_by_width[width].append(values[left])
        gap = tip - values[n - 1]
        starts = starts_by_width[gap]
        r = len(starts)
        counts = classify_sorted(starts, gap)
        if sum(counts) != r * r or counts.shared > 3 * r:
            raise AssertionError((n, r, counts))
        if 5 * counts.interleaved > (4 * gap + 40) * r:
            raise AssertionError(f"Local overlap bound failed at i={n-1}")
        if n <= len(brute_counts) and (r, counts) != brute_counts[n - 1]:
            raise AssertionError(f"Exhaustive check differs at i={n-1}")
        separated += counts.separated
        interleaved += counts.interleaved
        shared += counts.shared
        sum_edges += r
        sum_squares += r * r
        if sum_squares > 5 * separated + 59 * sum_edges:
            raise AssertionError(f"Separated-pair estimate failed at N={n}")
        if sum_squares > 10 * separated + 3481 * n:
            raise AssertionError(f"Separated-pair absorption failed at N={n}")
        if n in sizes:
            row = dict(N=n, a_N=tip, sum_edge_counts=sum_edges,
                       sum_edge_counts_squared=sum_squares, separated=separated,
                       interleaved=interleaved, shared_endpoints=shared)
            for key in ("separated", "interleaved", "shared_endpoints", "sum_edge_counts_squared"):
                row[key + "_over_N2"] = format(row[key] / (n * n), ".12f")
            results.append(row)
        values.append(tip + 1 + r)
    if values[:len(brute_values)] != brute_values:
        raise AssertionError("The two independently computed sequences disagree")
    if values[:limit + 1] != reference[:limit + 1]:
        index = next(j for j in range(limit + 1) if values[j] != reference[j])
        raise AssertionError(f"a({index})={values[index]}, b-file gives {reference[index]}")
    return results


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bfile", type=Path)
    parser.add_argument("--output", type=Path, default=Path(__file__).with_name("counts.csv"))
    args = parser.parse_args()
    reference, digest = reference_values(args.bfile)
    results = measure(SIZES, reference)
    with args.output.open("w", newline="", encoding="utf-8") as output:
        writer = csv.DictWriter(output, fieldnames=list(results[0]))
        writer.writeheader()
        writer.writerows(results)
    print(f"Verified a(0)..a({max(SIZES)}) against {BFILE}")
    print(f"b-file SHA-256: {digest}")
    print(f"Exhaustive ordered-pair cross-check: i=0..63. Wrote {args.output}")


if __name__ == "__main__":
    main()
