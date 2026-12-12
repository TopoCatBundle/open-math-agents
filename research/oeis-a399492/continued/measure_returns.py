"""Test the time-window restriction on returning predecessors for OEIS A399492.

R_v counts edges through vertex v, including the terminal gap g_(v-1).
For a window (T,2T] the predecessor gaps are g_T through g_(2T-1);
the observed returns are g_(T+1) through g_(2T), including the latter.
"""

import argparse
import csv
from bisect import bisect_left
from collections import Counter
from itertools import accumulate
from math import isqrt
from pathlib import Path


def analyze(start, end, before_edges, before_singletons, after_edges, before_gap, transitions):
    cap = len(before_edges)-1
    multi = [total - single for total, single in zip(before_edges, before_singletons)]
    assert all(v >= 0 for v in multi)
    multi_prefix = list(accumulate(multi, initial=0))
    hits = Counter(out for _, out in transitions)
    groups = {}
    previous_gap = before_gap
    smallest_new_multi = None
    for pred, out in transitions:
        two_gap = previous_gap + pred
        if smallest_new_multi is None or two_gap < smallest_new_multi:
            smallest_new_multi = two_gap
        previous_gap = pred
        seq = groups.setdefault(pred, [])
        if seq and seq[-1] >= out:
            raise AssertionError("Repeated predecessor did not have increasing successors")
        seq.append(out)

    delta = [0]*(cap+2)
    left_mass = right_mass = left_weight = right_weight = 0
    interval_mass = interval_weight = 0
    for pred, values in groups.items():
        lo, hi = before_edges[pred]+1, after_edges[pred]+1
        if hi > cap:
            raise ValueError(f"Candidate target {hi} exceeds tracked cap {cap}; rerun with larger --cap")
        assert lo <= values[0] <= values[-1] <= hi
        delta[lo] += 1
        delta[hi+1] -= 1
        interval_mass += hi-lo+1
        left_mass += values[0]-lo
        right_mass += hi-values[-1]
        interval_weight += multi_prefix[hi+1] - multi_prefix[lo]
        left_weight += multi_prefix[values[0]] - multi_prefix[lo]
        right_weight += multi_prefix[hi+1] - multi_prefix[values[-1]+1]
    possible = list(accumulate(delta))[:cap+1]
    assert sum(possible) == interval_mass and sum(hits.values()) == end-start
    rows = []
    for d, bound in enumerate(possible):
        if bound:
            assert hits[d] <= bound
            rows.append(dict(T=start, N=end, d=d, old_multi=multi[d], f=hits[d], L=bound))
        else:
            assert hits[d] == 0
    actual = sum(multi[d]*f for d, f in hits.items())
    unseen = sum(multi[d]*v for d, v in enumerate(possible) if d not in hits)
    assert interval_weight == sum(m*v for m,v in zip(multi,possible))
    extra = interval_weight-actual
    max_pred = max(groups)
    positive = {p: after_edges[p]-before_edges[p]-len(seq) for p,seq in groups.items()}
    assert all(x >= 0 for x in positive.values())
    assert sum(positive.values()) == interval_mass-(end-start)-len(groups)
    # Predict the whole ordered path from the initial row counters and g_T.
    # Once a value disagrees, stop; this is an independent iterative replay.
    counters = before_edges.copy()
    pred = transitions[0][0]
    matched = 0
    for _, actual_return in transitions:
        counters[pred] += 1
        predicted = counters[pred]+1
        if predicted != actual_return:
            break
        matched += 1
        pred = predicted
    if not any(positive.values()):
        assert matched == end-start
    summary = dict(T=start, N=end, queried_predecessors=len(groups), observed_targets=len(hits),
                   candidates_sum=interval_mass, actual_sum=end-start,
                   before_first_candidates=left_mass, after_last_candidates=right_mass,
                   between_visits_candidates=interval_mass-left_mass-right_mass-(end-start),
                   weighted_actual=actual, weighted_bound=interval_weight,
                   weighted_before_first=left_weight, weighted_after_last=right_weight,
                   weighted_between_visits=extra-left_weight-right_weight,
                   weighted_unseen_targets=unseen, min_new_multi=smallest_new_multi,
                   max_predecessor=max_pred, overlap_interval_size=max(0,max_pred-smallest_new_multi+1),
                   pred_widths_in_range_overlap=sum(p>=smallest_new_multi for p in groups),
                   pred_queries_in_range_overlap=sum(len(seq) for p,seq in groups.items() if p>=smallest_new_multi),
                   pred_widths_with_new_multi=sum(x>0 for x in positive.values()),
                   new_multi_on_queried_widths=sum(positive.values()),
                   consecutive_router_matches=matched,
                   first_wrong_target_i=(start+matched+1 if matched < end-start else ""),
                   first_wrong_prediction=(predicted if matched < end-start else ""),
                   first_wrong_actual=(actual_return if matched < end-start else ""))
    return summary, rows


def brute_windows(max_end):
    """Enumerate all edges by indices and all candidate predecessors by sets."""
    a = [0,1]
    snapshots = {}
    gaps = [1]
    for v in range(1, max_end+1):
        edges = [(x,y,a[y]-a[x]) for y in range(1,v+1) for x in range(y)]
        counts = Counter(d for x,y,d in edges)
        if v & (v-1) == 0:
            snapshots[v] = (counts, Counter(d for x,y,d in edges if y>=x+2))
        next_gap = 1 + counts[a[v]-a[v-1]]
        gaps.append(next_gap)
        a.append(a[v]+next_gap)
    expected = {}
    for end in snapshots:
        if end == 1:
            continue
        start = end//2
        old, weight = snapshots[start]
        final, _ = snapshots[end]
        preds = set(gaps[start:end])
        hits = Counter(gaps[start+1:end+1])
        counts = Counter()
        for p in preds:
            for d in range(old[p]+1,final[p]+2):
                counts[d] += 1
        expected[end] = {d:(weight[d],hits[d],n) for d,n in counts.items()}
    return expected, a


def measure(exponent,cap):
    before = before_single = before_gap = None
    edges = [0]*(cap+1)
    single = [0]*(cap+1)
    a = [0,1]
    transitions = []
    samples = []
    widths = []
    independent, brute_a = brute_windows(min(64,2**exponent))
    for v in range(1, 2**exponent+1):
        tip = a[v]
        g = tip - a[v-1]
        if g>cap:
            raise ValueError(f"Actual query width {g} exceeds cap {cap} at vertex {v}")
        lo = bisect_left(a, tip-cap, hi=v)
        for left in range(lo,v):
            edges[tip-a[left]] += 1
        single[g] += 1
        succ = edges[g]+1
        if succ>cap:
            raise ValueError(f"Successor width {succ} exceeds cap {cap} at vertex {v}")
        a.append(tip+succ)
        if v < len(brute_a)-1:
            assert a[v+1] == brute_a[v+1]
        # After the snapshot at T, each v=T+1,...,N contributes exactly
        # (pred, target)=(g_(v-1), g_v), before taking the snapshot at N.
        if v>1:
            transitions.append((g,succ))
        if v & (v-1) == 0:
            if v>1:
                row, per_width = analyze(v//2,v,before,before_single,edges,before_gap,transitions)
                if v in independent:
                    check = {r["d"]:(r["old_multi"],r["f"],r["L"]) for r in per_width}
                    assert check == independent[v]
                samples.append(row)
                widths.extend(per_width)
                transitions = []
            before = edges.copy()
            before_single = single.copy()
            before_gap = g
    return samples,widths


def write_table(path, rows):
    with path.open("w",newline="",encoding="utf-8") as f:
        writer = csv.DictWriter(f,fieldnames=rows[0])
        writer.writeheader()
        writer.writerows(rows)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--exponent",type=int,default=20)
    p.add_argument("--cap",type=int)
    p.add_argument("--output-dir",type=Path,default=Path(__file__).resolve().parent/"data")
    args = p.parse_args()
    if args.exponent < 1:
        p.error("exponent must be at least one")
    cap = args.cap if args.cap is not None else max(64,3*isqrt(2**args.exponent)+32)
    if cap < 1:
        p.error("cap must be positive")
    samples, widths = measure(args.exponent,cap)
    args.output_dir.mkdir(parents=True,exist_ok=True)
    write_table(args.output_dir/"return_windows.csv",samples)
    write_table(args.output_dir/"return_widths.csv",widths)
    print(f"Checked dyadic windows to {2**args.exponent:,}; brute-force agreement through vertex "
          f"{min(64,2**args.exponent)}.")


if __name__ == "__main__":
    main()
