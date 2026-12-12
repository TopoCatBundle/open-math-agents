// node measure_return_geometry.mjs [exponent] [width cap] [output directory]
// Count the new multi-gap edges and actual predecessor queries in each dyadic
// window, and compare their numerical ranges. All endpoints are exact integers.
import fs from "node:fs";
import path from "node:path";
import {fileURLToPath} from "node:url";

const here = path.dirname(fileURLToPath(import.meta.url));
const limit = 2**Number(process.argv[2] ?? 26);
const cap = Number(process.argv[3] ?? Math.ceil(2.45*Math.sqrt(limit))+128);
const out = process.argv[4] ?? path.join(here,"data");
if (!Number.isSafeInteger(limit) || limit < 2 || !Number.isSafeInteger(cap) || cap < 1
    || !Number.isSafeInteger(limit*(cap+2))) throw Error("Invalid limits");
const counts = new Float64Array(cap+1);
const visits = new Float64Array(cap+1);
const born = new Float64Array(cap+1);
const expectedText = fs.readFileSync(path.join(here,"data","return_windows.csv"),"utf8").trim();
const [header,...records] = expectedText.split(/\r?\n/);
const keys = header.split(",");
const expected = new Map(records.map(line => {
  const row = Object.fromEntries(line.split(",").map((x,i) => [keys[i],+x]));
  return [row.N,row];
}));
const output = [];
let nextEnd = 2;
let gap = 1;
let before = 0;
let tip = 1;
let recent = [0];
let head = 0;
let minNew = Infinity, maxPred = 0, minVertex = 0, maxIndex = 0;
for (let v=1; v<=limit; ++v) {
  if (gap>cap) throw Error(`Query exceeded cap at v=${v}`);
  while (recent[head] < tip-cap) ++head;
  for (let k=head;k<recent.length;++k) {
    const d = tip-recent[k];
    ++counts[d];
    if (k+1 < recent.length) ++born[d];
  }
  const succ = counts[gap]+1;
  if (v>1) {
    ++visits[gap];
    if (before+gap < minNew) { minNew = before+gap; minVertex = v; }
    if (gap > maxPred) { maxPred = gap; maxIndex = v-1; }
  }
  recent.push(tip);
  if (head>=64 && 2*head>=recent.length) { recent=recent.slice(head); head=0; }
  if (v===nextEnd) {
    let queried=0, rangeWidths=0, rangeQueries=0, realized=0, newMulti=0;
    for (let p=1; p<=maxPred; ++p) {
      if (!visits[p]) continue;
      ++queried;
      if (p>=minNew) { ++rangeWidths; rangeQueries += visits[p]; }
      if (born[p]) ++realized;
      newMulti += born[p];
    }
    const row = {T:v/2, N:v, queried_predecessors:queried, min_new_multi:minNew,
      min_at_right_vertex:minVertex,max_predecessor:maxPred,max_at_gap_index:maxIndex,
      overlap_interval_size:Math.max(0,maxPred-minNew+1),
      pred_widths_in_range_overlap:rangeWidths, pred_queries_in_range_overlap:rangeQueries,
      pred_widths_with_new_multi:realized, new_multi_on_queried_widths:newMulti};
    const ex = expected.get(v);
    if (ex) for (const [name,value] of Object.entries(row)) {
      if (name in ex && value!==ex[name]) throw Error(`Python mismatch at N=${v}, ${name}`);
    }
    output.push(row);
    nextEnd *= 2;
    visits.fill(0); born.fill(0); minNew=Infinity; maxPred=0;
  }
  before=gap; gap=succ; tip+=succ;
}
const columns=Object.keys(output[0]);
fs.mkdirSync(out,{recursive:true});
fs.writeFileSync(path.join(out,"return_geometry.csv"),
  [columns.join(","),...output.map(r=>columns.map(k=>r[k]).join(","))].join("\n")+"\n");
console.log(JSON.stringify({limit,cap,pythonMatches:output.filter(r=>expected.has(r.N)).length,
  final:output.at(-1)}));
