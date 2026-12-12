// C++ port of bmc_dp_reduced.py (same reductions R1-R3, exact integer DP).
// Build/run:  g++ -O2 -std=c++17 bmc_dp_reduced.cpp -o bmc_dp_reduced
//             python3 bmc_gen.py T | ./bmc_dp_reduced
// Input format (bmc_gen.py): nX nY nP, then nP lines "i j tau".
// g(S) = sum over pairs of weight*remaining rounds; E[rounds] = g(root)/nP.
#include <algorithm>
#include <climits>
#include <cstdio>
#include <deque>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <unordered_map>
#include <unordered_set>
#include <vector>
using namespace std;
typedef long long ll;

struct Comp {               // one connected, merged component
  vector<ll> rw, cw;        // row / column weights
  vector<vector<int>> m;    // m[i][j] = tau label or -1
};

static string keyOf(const Comp& c) {
  string k;
  k += char(c.rw.size()); k += char(c.cw.size());
  for (ll w : c.rw) { k += to_string(w); k += ','; }
  k += '|';
  for (ll w : c.cw) { k += to_string(w); k += ','; }
  k += '|';
  for (auto& r : c.m) for (int t : r) k += char('a' + t + 1);
  return k;
}

static bool terminal(const Comp& c) {
  int R = c.rw.size(), C = c.cw.size();
  for (int i = 0; i < R; i++) { int v = -1; for (int j = 0; j < C; j++) { int t = c.m[i][j]; if (t < 0) continue; if (v < 0) v = t; else if (v != t) return false; } }
  for (int j = 0; j < C; j++) { int v = -1; for (int i = 0; i < R; i++) { int t = c.m[i][j]; if (t < 0) continue; if (v < 0) v = t; else if (v != t) return false; } }
  return true;
}
static ll weight(const Comp& c) {
  ll W = 0; for (size_t i = 0; i < c.rw.size(); i++) for (size_t j = 0; j < c.cw.size(); j++) if (c.m[i][j] >= 0) W += c.rw[i] * c.cw[j];
  return W;
}


// Admissible lower bound on g for a component: 0 if terminal, else
// ceil(W * max(1, H(tau|X), H(tau|Y))).  Valid because tau is a function of (X, leaf), so
// H(tau|X) <= H(leaf) <= E[rounds] (leaves of a binary protocol tree form a prefix code).
#include <cmath>
#include <cstdlib>
static double condEnt(const Comp& c, bool byRow) {
  int R = c.rw.size(), C = c.cw.size(); double W = 0, s = 0;
  int A = byRow ? R : C, B = byRow ? C : R;
  for (int a = 0; a < A; a++) {
    std::map<int, double> m; double tot = 0;
    for (int b = 0; b < B; b++) { int i = byRow ? a : b, j = byRow ? b : a; int t = c.m[i][j]; if (t < 0) continue;
      double w = (double)c.rw[i] * c.cw[j]; m[t] += w; tot += w; }
    for (auto& kv : m) { double p = kv.second / tot; s -= kv.second * std::log2(p); }
    W += tot;
  }
  return s / W;
}
static ll lowerB(const Comp& c) {
  if (terminal(c)) return 0;
  double W = (double)weight(c);
  double hm = std::max(1.0, std::max(condEnt(c, true), condEnt(c, false)));
  return (ll)std::ceil(W * hm - 1e-7);
}

// canonical-ish form of a component: refine row/col keys, sort, relabel tau by first occurrence
static Comp canon(const Comp& c) {
  int R = c.rw.size(), C = c.cw.size();
  vector<string> rk(R), ck(C);
  for (int i = 0; i < R; i++) { int n = 0; for (int j = 0; j < C; j++) n += c.m[i][j] >= 0; rk[i] = to_string(c.rw[i]) + "/" + to_string(n); }
  for (int j = 0; j < C; j++) { int n = 0; for (int i = 0; i < R; i++) n += c.m[i][j] >= 0; ck[j] = to_string(c.cw[j]) + "/" + to_string(n); }
  for (int it = 0; it < 2; it++) {
    vector<string> rk2(R), ck2(C);
    for (int i = 0; i < R; i++) { vector<string> v; for (int j = 0; j < C; j++) if (c.m[i][j] >= 0) v.push_back(ck[j]); sort(v.begin(), v.end()); string s = rk[i] + "("; for (auto& x : v) s += x + ";"; rk2[i] = s + ")"; }
    for (int j = 0; j < C; j++) { vector<string> v; for (int i = 0; i < R; i++) if (c.m[i][j] >= 0) v.push_back(rk[i]); sort(v.begin(), v.end()); string s = ck[j] + "("; for (auto& x : v) s += x + ";"; ck2[j] = s + ")"; }
    rk = rk2; ck = ck2;
  }
  vector<int> ro(R), co(C); iota(ro.begin(), ro.end(), 0); iota(co.begin(), co.end(), 0);
  stable_sort(ro.begin(), ro.end(), [&](int a, int b) { return rk[a] < rk[b]; });
  stable_sort(co.begin(), co.end(), [&](int a, int b) { return ck[a] < ck[b]; });
  Comp o; o.rw.resize(R); o.cw.resize(C); o.m.assign(R, vector<int>(C, -1));
  map<int, int> lab;
  for (int i = 0; i < R; i++) { o.rw[i] = c.rw[ro[i]]; for (int j = 0; j < C; j++) { int t = c.m[ro[i]][co[j]]; if (t >= 0) { if (!lab.count(t)) { int s = lab.size(); lab[t] = s; } o.m[i][j] = lab[t]; } } }
  for (int j = 0; j < C; j++) o.cw[j] = c.cw[co[j]];
  return o;
}

// normalize an arbitrary (rows x cols) weighted partial matrix: drop empty lines, merge
// identical rows/cols (R2), split into connected components (R1), canonicalize (R3).
static vector<Comp> normalize(Comp c) {
  bool changed = true;
  while (changed) {
    changed = false;
    // drop empty rows / cols
    { vector<int> keepR, keepC; int R = c.rw.size(), C = c.cw.size();
      for (int i = 0; i < R; i++) { bool any = false; for (int j = 0; j < C; j++) any |= c.m[i][j] >= 0; if (any) keepR.push_back(i); }
      for (int j = 0; j < C; j++) { bool any = false; for (int i = 0; i < R; i++) any |= c.m[i][j] >= 0; if (any) keepC.push_back(j); }
      Comp d; for (int i : keepR) d.rw.push_back(c.rw[i]); for (int j : keepC) d.cw.push_back(c.cw[j]);
      d.m.assign(keepR.size(), vector<int>(keepC.size()));
      for (size_t a = 0; a < keepR.size(); a++) for (size_t b = 0; b < keepC.size(); b++) d.m[a][b] = c.m[keepR[a]][keepC[b]];
      c = d; }
    int R = c.rw.size(), C = c.cw.size();
    // merge rows
    { map<vector<int>, int> idx; Comp d; d.cw = c.cw;
      for (int i = 0; i < R; i++) { auto it = idx.find(c.m[i]); if (it == idx.end()) { idx[c.m[i]] = d.rw.size(); d.rw.push_back(c.rw[i]); d.m.push_back(c.m[i]); } else { d.rw[it->second] += c.rw[i]; changed = true; } }
      c = d; R = c.rw.size(); }
    // merge cols
    { map<vector<int>, int> idx; vector<int> colOf(C); vector<ll> ncw; vector<vector<int>> cols;
      for (int j = 0; j < C; j++) { vector<int> col(R); for (int i = 0; i < R; i++) col[i] = c.m[i][j];
        auto it = idx.find(col); if (it == idx.end()) { idx[col] = ncw.size(); ncw.push_back(c.cw[j]); cols.push_back(col); } else { ncw[it->second] += c.cw[j]; changed = true; } }
      Comp d; d.rw = c.rw; d.cw = ncw; d.m.assign(R, vector<int>(ncw.size()));
      for (size_t j = 0; j < ncw.size(); j++) for (int i = 0; i < R; i++) d.m[i][j] = cols[j][i];
      c = d; }
  }
  int R = c.rw.size(), C = c.cw.size();
  vector<int> compR(R, -1), compC(C, -1); int nc = 0;
  for (int s = 0; s < R; s++) if (compR[s] < 0) {
    deque<pair<int, int>> q; q.push_back({0, s}); compR[s] = nc;
    while (!q.empty()) { auto [k, v] = q.front(); q.pop_front();
      if (k == 0) { for (int j = 0; j < C; j++) if (c.m[v][j] >= 0 && compC[j] < 0) { compC[j] = nc; q.push_back({1, j}); } }
      else { for (int i = 0; i < R; i++) if (c.m[i][v] >= 0 && compR[i] < 0) { compR[i] = nc; q.push_back({0, i}); } } }
    nc++; }
  vector<Comp> out;
  for (int k = 0; k < nc; k++) {
    vector<int> rs, cs; for (int i = 0; i < R; i++) if (compR[i] == k) rs.push_back(i); for (int j = 0; j < C; j++) if (compC[j] == k) cs.push_back(j);
    Comp d; for (int i : rs) d.rw.push_back(c.rw[i]); for (int j : cs) d.cw.push_back(c.cw[j]);
    d.m.assign(rs.size(), vector<int>(cs.size()));
    for (size_t a = 0; a < rs.size(); a++) for (size_t b = 0; b < cs.size(); b++) d.m[a][b] = c.m[rs[a]][cs[b]];
    out.push_back(canon(d));
  }
  return out;
}

static unordered_map<string, ll> memo;
static ll expanded = 0;

static ll g(const Comp& c) {
  if (terminal(c)) return 0;
  string k = keyOf(c);
  auto it = memo.find(k); if (it != memo.end()) return it->second;
  if (++expanded % 20000 == 0) fprintf(stderr, "expanded %lld memo %zu\n", expanded, memo.size());
  int R = c.rw.size(), C = c.cw.size();
  ll W = weight(c);
  vector<pair<int, int>> pr; for (int i = 0; i < R; i++) for (int j = 0; j < C; j++) if (c.m[i][j] >= 0) pr.push_back({i, j});
  int P = pr.size();
  ll best = LLONG_MAX; unordered_set<unsigned long long> seen;
  unsigned long long full = (P == 64) ? ~0ULL : ((1ULL << P) - 1);
  for (int ma = 1; ma < (1 << R); ma++) for (int mb = 1; mb < (1 << C); mb++) {
    unsigned long long s1 = 0;
    for (int p = 0; p < P; p++) if ((ma >> pr[p].first & 1) && (mb >> pr[p].second & 1)) s1 |= 1ULL << p;
    if (!s1 || s1 == full || !seen.insert(s1).second) continue;
    Comp c1 = c, c0 = c;
    for (int p = 0; p < P; p++) { if (s1 >> p & 1) c0.m[pr[p].first][pr[p].second] = -1; else c1.m[pr[p].first][pr[p].second] = -1; }
    vector<Comp> ch = normalize(c1), ch0 = normalize(c0); ch.insert(ch.end(), ch0.begin(), ch0.end());
    ll lb = W; for (auto& d : ch) lb += lowerB(d);
    if (lb >= best) continue;
    ll v = W; for (auto& d : ch) { v += g(d); if (v >= best) break; }
    if (v < best) best = v;
  }
  memo[k] = best;
  return best;
}


// Budgeted search: gb(c, beta) returns the exact optimum if it is < beta, and otherwise a
// valid lower bound that is >= beta.  The table stores (value, exact?) pairs; inexact
// entries are lower bounds.  Used to decide "g(root) < beta?" without exact sub-optima.
struct Entry { ll v; bool exact; };
static unordered_map<string, Entry> tt;
static ll lbOf(const Comp& d) {
  if (terminal(d)) return 0;
  ll lb = lowerB(d);
  auto it = tt.find(keyOf(d)); if (it != tt.end()) lb = std::max(lb, it->second.v);
  return lb;
}
static ll gb(const Comp& c, ll beta) {
  if (terminal(c)) return 0;
  string k = keyOf(c);
  auto it = tt.find(k);
  if (it != tt.end()) { if (it->second.exact || it->second.v >= beta) return it->second.v; }
  if (++expanded % 20000 == 0) fprintf(stderr, "expanded %lld tt %zu\n", expanded, tt.size());
  int R = c.rw.size(), C = c.cw.size();
  ll W = weight(c);
  vector<pair<int, int>> pr; for (int i = 0; i < R; i++) for (int j = 0; j < C; j++) if (c.m[i][j] >= 0) pr.push_back({i, j});
  int P = pr.size();
  ll best = LLONG_MAX, nodeLB = LLONG_MAX; unordered_set<unsigned long long> seen;
  unsigned long long full = (P == 64) ? ~0ULL : ((1ULL << P) - 1);
  for (int ma = 1; ma < (1 << R); ma++) for (int mb = 1; mb < (1 << C); mb++) {
    unsigned long long s1 = 0;
    for (int p = 0; p < P; p++) if ((ma >> pr[p].first & 1) && (mb >> pr[p].second & 1)) s1 |= 1ULL << p;
    if (!s1 || s1 == full || !seen.insert(s1).second) continue;
    Comp c1 = c, c0 = c;
    for (int p = 0; p < P; p++) { if (s1 >> p & 1) c0.m[pr[p].first][pr[p].second] = -1; else c1.m[pr[p].first][pr[p].second] = -1; }
    vector<Comp> ch = normalize(c1), ch0 = normalize(c0); ch.insert(ch.end(), ch0.begin(), ch0.end());
    ll cut = std::min(best, beta);
    vector<ll> lbs; ll lbsum = W; for (auto& d : ch) { lbs.push_back(lbOf(d)); lbsum += lbs.back(); }
    if (lbsum >= cut) { nodeLB = std::min(nodeLB, lbsum); continue; }
    ll v = W, rest = lbsum - W; bool ok = true;
    for (size_t q = 0; q < ch.size(); q++) {
      rest -= lbs[q];
      ll budget = cut - v - rest;           // child must be < budget for this split to win
      ll val = gb(ch[q], budget);
      v += val;
      if (v + rest >= cut) { nodeLB = std::min(nodeLB, v + rest); ok = false; break; }
    }
    if (ok) { best = v; nodeLB = std::min(nodeLB, v); }
  }
  if (best < beta) tt[k] = {best, true};
  else { Entry e{nodeLB, false}; auto jt = tt.find(k); if (jt == tt.end() || jt->second.v < nodeLB) tt[k] = e; }
  return best < beta ? best : nodeLB;
}

int main() {
  int nX, nY, nP; cin >> nX >> nY >> nP;
  Comp c; c.rw.assign(nX, 1); c.cw.assign(nY, 1); c.m.assign(nX, vector<int>(nY, -1));
  for (int p = 0; p < nP; p++) { int i, j, t; cin >> i >> j >> t; c.m[i][j] = t; }
  if (getenv("BETA")) {   // decide whether g(root) < BETA (root must be a single component)
    auto comps = normalize(c); ll beta = atoll(getenv("BETA"));
    if (comps.size() != 1) { printf("root not connected\n"); return 1; }
    ll v = gb(comps[0], beta);
    printf("pairs %d  BETA=%lld  result=%lld (%s)  E-bound=%lld/%d=%.6f  tt=%zu expanded=%lld\n", nP, beta, v,
           v < beta ? "exact optimum < BETA" : "lower bound >= BETA", v, nP, (double)v / nP, tt.size(), expanded);
    return 0;
  }
  ll G = 0; for (auto& d : normalize(c)) G += g(d);
  printf("pairs %d  g=%lld  E[rounds]=%lld/%d=%.6f  memo=%zu expanded=%lld\n", nP, G, G, nP, (double)G / nP, memo.size(), expanded);
}
