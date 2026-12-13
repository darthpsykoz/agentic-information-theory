// Independent raw-state solver (no row merging / canonicalization) that EXTRACTS an explicit
// zero-error noiseless-BMC protocol for the uniform random tree and prints it as a policy.
// Build/run:  g++ -O2 -std=c++17 bmc_raw_policy.cpp -o raw
//             python3 bmc_gen.py 3 | BETA=96 ./raw > policy_T3.txt
// State = bitmask of input pairs consistent with the common output (<= 32 pairs).
// Only connected states are solved; a split's children are the connected blocks of S1 and S0.
// Output: first line "g <value> <exact|lower>", then lines "S A B" (hex) = the action
// (Alice listen-set A over rows, Bob listen-set B over columns) at every nonterminal state
// reached by the extracted protocol.  Verify with bmc_verify_policy.py.
#include <algorithm>
#include <climits>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <map>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef long long ll; typedef unsigned int u32;
int nX, nY, nP; vector<int> pi, pj, pt; vector<u32> rowm, colm;

bool terminal(u32 S) {
  vector<int> r(nX, -1), c(nY, -1);
  for (int p = 0; p < nP; p++) if (S >> p & 1) {
    if (r[pi[p]] == -1) r[pi[p]] = pt[p]; else if (r[pi[p]] != pt[p]) return false;
    if (c[pj[p]] == -1) c[pj[p]] = pt[p]; else if (c[pj[p]] != pt[p]) return false; }
  return true;
}
vector<u32> blocks(u32 S) {
  vector<u32> out; u32 left = S;
  while (left) {
    u32 b = left & (~left + 1), prev = 0;
    while (b != prev) { prev = b;
      for (int i = 0; i < nX; i++) if (b & rowm[i]) b |= S & rowm[i];
      for (int j = 0; j < nY; j++) if (b & colm[j]) b |= S & colm[j]; }
    out.push_back(b); left &= ~b; }
  return out;
}
double condEnt(u32 S, bool byRow) {
  double s = 0; int n = __builtin_popcount(S);
  int A = byRow ? nX : nY;
  for (int a = 0; a < A; a++) { u32 L = S & (byRow ? rowm[a] : colm[a]); int tot = __builtin_popcount(L); if (!tot) continue;
    map<int, int> m; for (int p = 0; p < nP; p++) if (L >> p & 1) m[pt[p]]++;
    for (auto& kv : m) s -= kv.second * log2((double)kv.second / tot); }
  return s / n;
}
ll lowerB(u32 S) {
  if (terminal(S)) return 0;
  return (ll)ceil(__builtin_popcount(S) * max(1.0, max(condEnt(S, true), condEnt(S, false))) - 1e-7);
}
struct Entry { ll v; bool exact; u32 A, B; };
unordered_map<u32, Entry> tt;
ll lbOf(u32 d) { ll lb = lowerB(d); auto it = tt.find(d); if (it != tt.end()) lb = max(lb, it->second.v); return lb; }

ll gb(u32 S, ll beta) {   // S connected; exact if < beta, else lower bound >= beta
  if (terminal(S)) return 0;
  auto it = tt.find(S);
  if (it != tt.end() && (it->second.exact || it->second.v >= beta)) return it->second.v;
  ll W = __builtin_popcount(S), best = LLONG_MAX, nodeLB = LLONG_MAX; u32 bA = 0, bB = 0;
  unordered_set<u32> seen;
  for (u32 ma = 1; ma < (1u << nX); ma++) for (u32 mb = 1; mb < (1u << nY); mb++) {
    u32 s1 = 0; for (int i = 0; i < nX; i++) if (ma >> i & 1) s1 |= rowm[i];
    u32 cm = 0; for (int j = 0; j < nY; j++) if (mb >> j & 1) cm |= colm[j];
    s1 &= cm & S;
    if (!s1 || s1 == S || !seen.insert(s1).second) continue;
    vector<u32> ch = blocks(s1), ch0 = blocks(S & ~s1); ch.insert(ch.end(), ch0.begin(), ch0.end());
    ll cut = min(best, beta);
    vector<ll> lbs; ll lbsum = W; for (u32 d : ch) { lbs.push_back(lbOf(d)); lbsum += lbs.back(); }
    if (lbsum >= cut) { nodeLB = min(nodeLB, lbsum); continue; }
    ll v = W, rest = lbsum - W; bool ok = true;
    for (size_t q = 0; q < ch.size(); q++) {
      rest -= lbs[q];
      v += gb(ch[q], cut - v - rest);
      if (v + rest >= cut) { nodeLB = min(nodeLB, v + rest); ok = false; break; }
    }
    if (ok) { best = v; bA = ma; bB = mb; nodeLB = min(nodeLB, v); }
  }
  if (best < beta) tt[S] = {best, true, bA, bB};
  else { auto jt = tt.find(S); if (jt == tt.end() || jt->second.v < nodeLB) tt[S] = {nodeLB, false, 0, 0}; }
  return best < beta ? best : nodeLB;
}
void dump(u32 S) {   // print the extracted protocol reachable from S
  if (terminal(S)) return;
  Entry e = tt.at(S); if (!e.exact) { fprintf(stderr, "non-exact state reached\n"); exit(2); }
  printf("%x %x %x\n", S, e.A, e.B);
  u32 s1 = 0; for (int i = 0; i < nX; i++) if (e.A >> i & 1) s1 |= rowm[i];
  u32 cm = 0; for (int j = 0; j < nY; j++) if (e.B >> j & 1) cm |= colm[j];
  s1 &= cm & S;
  for (u32 d : blocks(s1)) dump(d);
  for (u32 d : blocks(S & ~s1)) dump(d);
}
int main() {
  cin >> nX >> nY >> nP; pi.resize(nP); pj.resize(nP); pt.resize(nP); rowm.assign(nX, 0); colm.assign(nY, 0);
  for (int p = 0; p < nP; p++) { cin >> pi[p] >> pj[p] >> pt[p]; rowm[pi[p]] |= 1u << p; colm[pj[p]] |= 1u << p; }
  if (nP > 32) { fprintf(stderr, "too many pairs\n"); return 1; }
  u32 root = nP == 32 ? 0xffffffffu : ((1u << nP) - 1);
  if (blocks(root).size() != 1) { fprintf(stderr, "root not connected\n"); return 1; }
  ll beta = getenv("BETA") ? atoll(getenv("BETA")) : LLONG_MAX;
  ll v = gb(root, beta);
  printf("g %lld %s\n", v, v < beta ? "exact" : "lower");
  if (v < beta) dump(root);
  fprintf(stderr, "tt %zu\n", tt.size());
}
