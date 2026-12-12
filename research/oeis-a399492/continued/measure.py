"""Exact prefix counts for the separated equal-width intervals in OEIS A399492.

Class 1 is a single gap, class 2 is two consecutive gaps, and class 3 is
three or more gaps. Columns D_uv count ordered separated pairs, with both
orientations included also when u != v. Standard-library Python 3.10+.
"""

import argparse
import csv
from bisect import bisect_left
from collections import deque
from math import isqrt
from pathlib import Path


CLASSES = ((1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3))
CHECKPOINTS = (64, 128, 256, 512, 1024, 2048, 4096, 8192, 9999)


class Width:
    def __init__(self):
        self.overlap = deque()
        self.past = [0, 0, 0]
        self.count = [0, 0, 0]
        self.separated = [0] * 6
        self.seen_double = False

    def add_edge(self, left, right):
        # Edges of the same numerical width have strictly increasing starts
        # and ends, so an edge moved to past stays separated from future ones.
        while self.overlap and self.overlap[0][0] < left:
            _, old_class = self.overlap.popleft()
            self.past[old_class] += 1
        kind = min(3, right - left) - 1
        self.overlap.append((right, kind))
        self.count[kind] += 1
        pair_indices = ((0, 1, 2), (1, 3, 4), (2, 4, 5))[kind]
        for index, earlier_count in zip(pair_indices, self.past):
            self.separated[index] += 2 * earlier_count


def brute(limit):
    """Enumerate all edges and all ordered edge pairs from the recurrence."""
    a = [0, 1]
    result = []
    accumulated = dict.fromkeys(CLASSES, 0)
    for n in range(1, limit + 1):
        d = a[n] - a[n - 1]
        edges = [(x, y) for y in range(1, n + 1) for x in range(y)
                 if a[y] - a[x] == d]
        for x, y in edges:
            for z, w in edges:
                if y < z or w < x:
                    pair = tuple(sorted((min(3, y - x), min(3, w - z))))
                    accumulated[pair] += 1
        result.append((a[n], [accumulated[p] for p in CLASSES], len(edges)))
        a.append(a[n] + len(edges) + 1)
    return result


def measure(limit, cap):
    widths = [Width() for _ in range(cap + 1)]
    a = [0, 1]
    previous_gap = 0
    totals = [0] * len(CLASSES)
    freq_cube = double_loss = composite_sq = input_gap_sq = next_gap_sq = 0
    separated_root_sum = excess_queries = max_root_excess = 0
    composite_times_rank = max_gap = 0
    samples = []
    # The threshold-by-threshold maximum c_i / g_i is relevant to the
    # conjectured pointwise bound c_i <= alpha*g_i + B with alpha < 1.
    floors = (1, 16, 64, 256, 512, 1024)
    extremes = {floor: None for floor in floors}
    extreme_rows = []
    wanted = set(CHECKPOINTS) | {limit} | {2**k for k in range(limit.bit_length()) if k >= 6}
    exact = brute(min(80, limit))
    for n in range(1, limit + 1):
        tip = a[n]
        gap = tip - a[n-1]
        if gap > cap:
            raise ValueError(f"Encountered width {gap} at n={n}, rerun with larger --cap")
        # Widths > cap can never affect an earlier query that used width <= cap.
        lo = bisect_left(a, tip-cap, hi=n)
        for left in range(lo, n):
            widths[tip-a[left]].add_edge(left, n)
        bucket = widths[gap]
        rank, two, many = bucket.count
        composite = two + many
        successor = 1 + rank + composite
        a.append(tip + successor)
        for k, part in enumerate(bucket.separated):
            totals[k] += part
        # D_i counts only this query. Take the square root before summing.
        local_separated = sum(bucket.separated)
        edge_count = successor - 1
        assert local_separated <= edge_count * (edge_count - 1)
        root = isqrt(local_separated)
        extra = edge_count - 1 - root
        excess_queries += extra > 0
        max_root_excess = max(max_root_excess, extra)
        separated_root_sum += root
        # At the t-th visit, exactly t one-gap edges exist. The only two
        # distinct such edges that can touch correspond to consecutive d,d.
        if previous_gap == gap:
            assert not bucket.seen_double, f"Repeated adjacent gap pair ({gap},{gap})"
            bucket.seen_double = True
        double_loss += bucket.seen_double
        previous_gap = gap
        freq_cube += 3 * rank * (rank - 1) + 1
        assert 3*totals[0] == freq_cube - n - 6*double_loss
        composite_sq += composite**2
        input_gap_sq += gap**2
        next_gap_sq += successor**2
        composite_times_rank += composite * rank
        max_gap = max(max_gap, gap)
        for floor in floors:
            if gap < floor:
                break
            best = extremes[floor]
            if best is None or composite * best[1] > best[2] * gap:
                extremes[floor] = (n-1, gap, composite)
        if n <= len(exact):
            want_tip, want_counts, want_edges = exact[n-1]
            assert (tip, totals, successor-1) == (want_tip, want_counts, want_edges)
        if n in wanted:
            row = dict(N=n, a_N=tip, separated=sum(totals))
            row.update({f"D_{u}{v}": val for (u, v), val in zip(CLASSES, totals)})
            row.update(freq_cube=freq_cube, double_loss=double_loss,
                       composite_sq=composite_sq, input_gap_sq=input_gap_sq,
                       next_gap_sq=next_gap_sq, composite_times_rank=composite_times_rank,
                       max_gap=max_gap, a_next=tip + successor,
                       separated_root_sum=separated_root_sum,
                       a_next_minus_root_sum=tip + successor - separated_root_sum,
                       positive_root_excess_queries=excess_queries,
                       max_root_excess=max_root_excess)
            samples.append(row)
            for floor, best in extremes.items():
                if best:
                    i, d, c = best
                    extreme_rows.append(dict(N=n, minimum_gap=floor, i=i, gap=d,
                                             composite=c, ratio=f"{c/d:.8f}"))
    return samples, extreme_rows


def check_baseline(path, samples):
    by_n = {r["N"]: r for r in samples}
    with path.open(encoding="utf-8-sig", newline="") as f:
        for old in csv.DictReader(f):
            n = int(old["N"])
            if n in by_n:
                assert all(by_n[n][key] == int(old[key]) for key in ("a_N", "separated"))
                # r_i = g_(i+1)-1.
                assert by_n[n]["next_gap_sq"] == (
                    int(old["sum_edge_counts_squared"]) + 2*int(old["sum_edge_counts"]) + n)


def write_table(path, rows):
    with path.open("w", encoding="utf-8", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--limit", type=int, default=2**20)
    parser.add_argument("--cap", type=int, help="largest tracked width; aborts on exceedance")
    parser.add_argument("--baseline", type=Path, help="old counts.csv to cross-check")
    parser.add_argument("--output-dir", type=Path, default=Path(__file__).resolve().parent / "data")
    args = parser.parse_args()
    if args.limit < 1:
        parser.error("limit must be positive")
    cap = args.cap if args.cap is not None else max(32, 3*isqrt(args.limit)+32)
    if cap < 1:
        parser.error("cap must be positive")
    samples, extremes = measure(args.limit, cap)
    if args.baseline:
        check_baseline(args.baseline, samples)
    args.output_dir.mkdir(parents=True, exist_ok=True)
    write_table(args.output_dir/"separated_by_length.csv", samples)
    write_table(args.output_dir/"composite_ratio_extremes.csv", extremes)
    print(f"Verified {min(80, args.limit)} brute-force prefixes and the single-gap pair "
          f"identity at all {args.limit:,} prefixes. Largest queried gap was {samples[-1]['max_gap']}.")


if __name__ == "__main__":
    main()
