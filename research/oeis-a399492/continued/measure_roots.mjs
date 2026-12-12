/**
 * Stream only the overlap graph of each queried width in OEIS A399492.
 * Run: node measure_roots.mjs [number_of_queries] [width_cap] [output_dir]
 * The usual six-class Python experiment supplies an independent prefix check.
 */
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const limit = Number(process.argv[2] ?? 2**24);
const cap = Number(process.argv[3] ?? Math.ceil(2.45*Math.sqrt(limit)) + 128);
const out = process.argv[4] ?? path.join(here, "data");
if (!(Number.isSafeInteger(limit) && limit > 0 && Number.isSafeInteger(cap) && cap > 0
      && Number.isSafeInteger(limit*(cap+2)) && Number.isSafeInteger((cap+2)**3))) {
  throw Error("Positive integer limits within the exact-arithmetic range are required");
}

// For one width the old right endpoints are sorted; once below the new left
// endpoint they stay below every subsequent left endpoint. Retain the live tail.
class WidthEdges {
  rightEnds = [];
  head = 0;
  nEdges = 0;
  nOverlaps = 0;
  add(left, right) {
    const ends = this.rightEnds;
    while (this.head < ends.length && ends[this.head] < left) ++this.head;
    this.nOverlaps += ends.length - this.head;
    ++this.nEdges;
    ends.push(right);
    if (this.head >= 32 && 2*this.head >= ends.length) {
      this.rightEnds = ends.slice(this.head);
      this.head = 0;
    }
  }
}

function readCsv(file) {
  const [header, ...lines] = fs.readFileSync(file, "utf-8").trim().split(/\r?\n/);
  const keys = header.split(",");
  return lines.map(line => Object.fromEntries(line.split(",").map((v, j) => [keys[j], +v])));
}

function writeCsv(name, columns, data) {
  fs.writeFileSync(path.join(out, name),
    [columns.join(","), ...data.map(r => columns.map(k => r[k]).join(","))].join("\n")+"\n");
}

const reference = new Map(readCsv(path.join(here, "data", "separated_by_length.csv"))
  .filter(r => r.N <= limit).map(r => [r.N, r]));
const widths = Array.from({length: cap+1}, () => new WidthEdges());
const floors = [2, 16, 64, 256, 1024, 4096];
let windowBest = floors.map(() => null);
let windowStart = 0;
let end = 1;
let gap = 1;
let tip = 1;
let recent = [0];
let recentHead = 0;
let maxGap = 0;
let rootSum = 0;
let totalExcess = 0;
let maxExcess = 0;
let checkedDSum = 0;
let checkpointMatches = 0;
const exceptions = [];
const checkpoints = [];
const windows = [];

for (let n = 1; n <= limit; n++) {
  const i = n-1;
  if (gap > cap) throw Error(`Query at i=${i} exceeded width cap: ${gap}`);
  maxGap = Math.max(maxGap, gap);
  while (recent[recentHead] < tip-cap) ++recentHead;
  for (let j = recentHead; j < recent.length; ++j) {
    const left = recent[j];
    widths[tip-left].add(left, tip);
  }
  recent.push(tip);
  if (recentHead >= 64 && 2*recentHead >= recent.length) {
    recent = recent.slice(recentHead);
    recentHead = 0;
  }
  const {nEdges: r, nOverlaps: u} = widths[gap];
  const successor = r+1;
  if (successor > cap+1) throw Error(`Edge count outside strict numeric range at i=${i}`);
  const Di = r*(r-1)-2*u;
  if (Di < 0 || !Number.isSafeInteger(Di)) throw Error("Invalid separation count");
  const root = Math.floor(Math.sqrt(Di));
  if (root*root > Di || (root+1)*(root+1) <= Di) throw Error("Integer square root failed");
  const excess = r-1-root;
  rootSum += root;
  totalExcess += excess;
  maxExcess = Math.max(maxExcess, excess);
  if (excess) exceptions.push({i, gap, r, overlap_unordered:u, separated:Di, root, excess});
  if (tip+successor - rootSum !== 1+2*n+totalExcess) throw Error("Root identity failed");
  // Only accumulate D_N for the independently measured baseline range. Its
  // square-growth scale can exceed JS exact integers at larger query counts.
  if (n <= 2**20) checkedDSum += Di;
  for (let j = 0; j < floors.length && r >= floors[j]; ++j) {
    const old = windowBest[j];
    if (!old || u*(old.r-1) > old.overlap_unordered*(r-1)) {
      windowBest[j] = {i, gap, r, overlap_unordered:u, root, excess};
    }
  }
  if (n === end || n === limit) {
    for (let j=0; j<floors.length; ++j) {
      const w = windowBest[j];
      if (w) windows.push({first_i:windowStart, end_i_exclusive:n, min_r:floors[j], ...w,
        ratio_2U_over_r_minus_1:(2*w.overlap_unordered/(w.r-1)).toFixed(9)});
    }
    windowBest = floors.map(() => null);
    windowStart = n;
    end *= 2;
  }
  const baseline = reference.get(n);
  if (baseline) {
    if (n > 2**20 || tip !== baseline.a_N || tip+successor !== baseline.a_next ||
        rootSum !== baseline.separated_root_sum || checkedDSum !== baseline.separated ||
        maxGap !== baseline.max_gap || exceptions.length !== baseline.positive_root_excess_queries ||
        maxExcess !== baseline.max_root_excess) throw Error(`Disagrees with independent baseline at N=${n}`);
    ++checkpointMatches;
  }
  if (n === windowStart || baseline) checkpoints.push({N:n, a_N:tip, a_next:tip+successor,
    max_gap:maxGap, root_sum:rootSum, a_next_minus_root_sum:tip+successor-rootSum,
    excess_sum:totalExcess, exception_count:exceptions.length, max_excess:maxExcess,
    last_exception_i:exceptions.at(-1)?.i ?? ""});
  tip += successor;
  gap = successor;
}

fs.mkdirSync(out, {recursive:true});
writeCsv("root_stream_checkpoints.csv",
  ["N","a_N","a_next","max_gap","root_sum","a_next_minus_root_sum",
   "excess_sum","exception_count","max_excess","last_exception_i"], checkpoints);
writeCsv("root_stream_exceptions.csv",
  ["i","gap","r","overlap_unordered","separated","root","excess"], exceptions);
writeCsv("root_stream_near_threshold.csv",
  ["first_i","end_i_exclusive","min_r","i","gap","r","overlap_unordered","root",
   "excess","ratio_2U_over_r_minus_1"], windows);
console.log(JSON.stringify({limit,cap,checkpointMatches,...checkpoints.at(-1)}));
