// ------------------------------------------------------------------ node test, split
struct NT { bool excl; char why; Vec lo, hi; };
static bool OPT_LAG = true, OPT_STRESS = true, OPT_R = true; static double RMAXW = 0.05;
static double NBH = 0;   // >0: accept boxes inside IMG[g] +- NBH (near-field product neighborhood)
static bool nbh_accept(const Vec& lo, const Vec& hi) {
  for (int g = 0; g < 8; g++) { bool in = true; for (int i = 0; i < N && in; i++) in = lo[i] >= IMG[g][i] - NBH && hi[i] <= IMG[g][i] + NBH; if (in) return true; }
  return false;
}
static NT node_test(Vec lo, Vec hi) {
  vector<Pt> S; S.reserve(8000);
  vector<int> cnt, own;
  for (int rnd = 0; rnd < 12; rnd++) {
    bool changed = false;
    for (int k = 0; k < P; k++) {   // anchor labeling: facility k covers anchor k
      double ax = ANCH[k][0], ay = ANCH[k][1], x0 = lo[2 * k], x1 = hi[2 * k], y0 = lo[2 * k + 1], y1 = hi[2 * k + 1];
      double dxm = max(0.0, max(x0 - ax, ax - x1)), dym = max(0.0, max(y0 - ay, ay - y1));
      if (dxm * dxm + dym * dym > T2) return {true, 'N', lo, hi};
      double rx = sqrt(max(0.0, T2 - dym * dym)), ry = sqrt(max(0.0, T2 - dxm * dxm));
      double nb[4] = {max(x0, ax - rx), min(x1, ax + rx), max(y0, ay - ry), min(y1, ay + ry)}, old[4] = {x0, x1, y0, y1};
      double wx = x1 - x0, wy = y1 - y0;
      for (int j = 0; j < 4; j++) if (fabs(nb[j] - old[j]) >= max(1e-7, 0.02 * (j < 2 ? wx : wy))) {
        changed = true;
        if (j == 0) lo[2 * k] = nb[0];
        if (j == 1) hi[2 * k] = nb[1];
        if (j == 2) lo[2 * k + 1] = nb[2];
        if (j == 3) hi[2 * k + 1] = nb[3];
      }
    }
    samples(lo, hi, S); int n = S.size();
    cnt.assign(n, 0); own.assign(n, -1);
    for (int s = 0; s < n; s++) {
      for (int f = 0; f < P; f++) if (md2(S[s], lo, hi, f) <= T2) { cnt[s]++; own[s] = f; }
      if (cnt[s] == 0) return {true, 'W', lo, hi};
    }
    for (int fac = 0; fac < P; fac++) {
      double x0 = lo[2 * fac], x1 = hi[2 * fac], y0 = lo[2 * fac + 1], y1 = hi[2 * fac + 1];
      double nb[4] = {x0, x1, y0, y1}; bool any = false;
      double mxl = -1e300, mnh = 1e300, myl = -1e300, myh = 1e300;
      for (int s = 0; s < n; s++) {
        if (cnt[s] != 1 || own[s] != fac) continue;
        any = true;
        double px = S[s].x, py = S[s].y;
        double dym = max(0.0, max(y0 - py, py - y1)), dxm = max(0.0, max(x0 - px, px - x1));
        double rx = sqrt(max(0.0, T2 - dym * dym)), ry = sqrt(max(0.0, T2 - dxm * dxm));
        mxl = max(mxl, px - rx); mnh = min(mnh, px + rx); myl = max(myl, py - ry); myh = min(myh, py + ry);
      }
      if (!any) continue;
      nb[0] = max(x0, mxl); nb[1] = min(x1, mnh); nb[2] = max(y0, myl); nb[3] = min(y1, myh);
      double old[4] = {x0, x1, y0, y1}, wx = x1 - x0, wy = y1 - y0;
      for (int k = 0; k < 4; k++) {
        double w = k < 2 ? wx : wy;
        if (fabs(nb[k] - old[k]) >= max(1e-7, 0.02 * w)) {
          changed = true;
          if (k == 0) lo[2 * fac] = nb[0];
          if (k == 1) hi[2 * fac] = nb[1];
          if (k == 2) lo[2 * fac + 1] = nb[2];
          if (k == 3) hi[2 * fac + 1] = nb[3];
        }
      }
      if (lo[2 * fac] > hi[2 * fac] || lo[2 * fac + 1] > hi[2 * fac + 1]) return {true, 'E', lo, hi};
    }
    if (!changed) break;
  }
  if (NBH > 0 && nbh_accept(lo, hi)) return {true, 'A', lo, hi};
  if (OPT_STRESS && stress_accept(lo, hi)) return {true, 'A', lo, hi};
  if (OPT_LAG) {
    double c[N], w[N]; for (int i = 0; i < N; i++) { c[i] = (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
    if (leaf_bound(c, w, T2) > T2) return {true, 'G', lo, hi};
  }
  if (OPT_R) {
    double mw = 0; for (int i = 0; i < N; i++) mw = max(mw, hi[i] - lo[i]);
    if (mw <= RMAXW && r_leaf(lo, hi) > T2) return {true, 'R', lo, hi};
  }
  return {false, 'S', lo, hi};
}
struct Child { Vec lo, hi; bool has; NT r; };
static int LOOKK = 18; static double WFRAC = 0.1;
static vector<double> NFCUT = {0.01, 0.02, 0.04};
static double NFIN = 0.04;   // inside the cube IMG +- NFIN: split the widest coordinate
static bool nf_cut(const Vec& lo, const Vec& hi, int& q, double& v, bool& inside) {
  bool found = false; double bw = 0; inside = false;
  for (int g = 0; g < 8; g++) {
    double d = 0; for (int i = 0; i < N; i++) d = max(d, max(fabs(lo[i] - IMG[g][i]), fabs(hi[i] - IMG[g][i])));
    if (d <= NFIN) inside = true;
    for (double r : NFCUT) {
      bool ov = true; for (int i = 0; i < N && ov; i++) ov = hi[i] > IMG[g][i] - r && lo[i] < IMG[g][i] + r;
      if (!ov) continue;
      for (int i = 0; i < N; i++) for (double vv : {IMG[g][i] - r, IMG[g][i] + r})
        if (lo[i] < vv && vv < hi[i] && (!found || hi[i] - lo[i] > bw)) { found = true; bw = hi[i] - lo[i]; q = i; v = vv; }
    }
  }
  return found;
}
static void split_box(const Vec& lo, const Vec& hi, int mode, Child& c1, Child& c2) {
  int q; double m;
  c1.has = c2.has = false;
  bool inside = false;
  if (mode == 1 && nf_cut(lo, hi, q, m, inside)) {
    c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi; return;
  }
  if (mode == 1 && inside) {
    q = 0; for (int i = 1; i < N; i++) if (hi[i] - lo[i] > hi[q] - lo[q]) q = i;
    m = (lo[q] + hi[q]) / 2;
    c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi; return;
  }
  if (mode == 1) {
    int ord[N]; for (int i = 0; i < N; i++) ord[i] = i;
    stable_sort(ord, ord + N, [&](int a, int b) { return (hi[a] - lo[a]) > (hi[b] - lo[b]); });
    bool have = false; int bsc = -1; double bvol = 0; int bq = 0; double bm = 0; NT br1, br2;
    double wmax = hi[ord[0]] - lo[ord[0]];
    for (int t = 0; t < LOOKK; t++) {
      int qq = ord[t]; double mm = (lo[qq] + hi[qq]) / 2;
      if (t > 0 && hi[qq] - lo[qq] < WFRAC * wmax) break;
      Vec h1 = hi, l2 = lo; h1[qq] = mm; l2[qq] = mm;
      NT r1 = node_test(lo, h1), r2 = node_test(l2, hi);
      int sc = (int)r1.excl + (int)r2.excl;
      double vol = 0;
      for (int i = 0; i < N; i++) vol += log(max(r1.hi[i] - r1.lo[i], 1e-300)) + log(max(r2.hi[i] - r2.lo[i], 1e-300));
      if (!have || sc > bsc || (sc == bsc && -vol > -bvol)) { have = true; bsc = sc; bvol = vol; bq = qq; bm = mm; br1 = r1; br2 = r2; }
    }
    q = bq; m = bm;
    c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi;
    c1.has = c2.has = true; c1.r = br1; c2.r = br2;
    return;
  }
  q = 0; for (int i = 1; i < N; i++) if (hi[i] - lo[i] > hi[q] - lo[q]) q = i;
  m = (lo[q] + hi[q]) / 2;
  c1.lo = lo; c1.hi = hi; c1.hi[q] = m; c2.lo = lo; c2.lo[q] = m; c2.hi = hi;
}
static FILE* DUMPF = nullptr; static long DUMPK = 50; static mutex DUMPM;
static long HIST[5][12]; static mutex HISTM; static int STRIDE = 1;
static int hbin(const Vec& lo, const Vec& hi) {
  double best = 1e9;
  for (int g = 0; g < 8; g++) { double d = 0; for (int i = 0; i < N; i++) d = max(d, max(0.0, max(lo[i] - IMG[g][i], IMG[g][i] - hi[i]))); best = min(best, d); }
  double edges[11] = {0.0, 0.02, 0.04, 0.06, 0.08, 0.10, 0.13, 0.16, 0.20, 0.25, 0.30};
  int b = 0; while (b < 11 && best > edges[b]) b++; return b;
}
struct Stats { long nodes = 0, W = 0, E = 0, G = 0, A = 0, Nn = 0, R = 0, open = 0; int capped = 0, maxd = 0; double sec = 0; };
static void solve(const Vec& lo0, const Vec& hi0, long cap, double tlim, int mode, Stats& st, int sid = -1) {
  auto t0 = chrono::steady_clock::now();
  struct It { Child c; int d; };
  vector<It> stack; Child root; root.lo = lo0; root.hi = hi0; root.has = false; stack.push_back({root, 0});
  while (!stack.empty()) {
    It it = stack.back(); stack.pop_back(); st.nodes++; st.maxd = max(st.maxd, it.d);
    if ((cap > 0 && st.nodes > cap) || ((st.nodes & 63) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() > tlim)) {
      st.capped = 1; st.open = stack.size() + 1; break;
    }
    NT r = it.c.has ? it.c.r : node_test(it.c.lo, it.c.hi);
    if (r.excl) {
      { int b = hbin(it.c.lo, it.c.hi); int ty = r.why == 'W' ? 0 : r.why == 'E' ? 1 : r.why == 'G' ? 2 : r.why == 'A' ? 3 : 4; lock_guard<mutex> g(HISTM); HIST[ty][b]++; }
      if (r.why == 'W') st.W++; else if (r.why == 'E') st.E++; else if (r.why == 'G') st.G++; else if (r.why == 'N') st.Nn++; else if (r.why == 'R') st.R++; else st.A++;
      continue;
    }
    if (it.d > 400) { st.capped = 1; st.open = stack.size() + 1; fprintf(stderr, "DEPTH sid %d\n", sid); break; }
    if (DUMPF && (st.nodes % DUMPK) == 0) {
      double c[N], w[N], mw = 0; for (int i = 0; i < N; i++) { c[i] = (r.lo[i] + r.hi[i]) / 2; w[i] = (r.hi[i] - r.lo[i]) / 2; mw = max(mw, 2 * w[i]); }
      double dimg = 1e9; int gb = -1; for (int g = 0; g < 8; g++) { double d = 0; for (int i = 0; i < N; i++) d = max(d, max(0.0, max(r.lo[i] - IMG[g][i], IMG[g][i] - r.hi[i]))); if (d < dimg) { dimg = d; gb = g; } }
      vector<WC> all; wc_list(c, all); int nl = 0; for (auto& cl : all) nl += wc_legit(cl, c, w);
      double rv = r_leaf(r.lo, r.hi);
      double lb = leaf_bound(c, w, T2);
      lock_guard<mutex> gd(DUMPM);
      fprintf(DUMPF, "%d %d %.5g %.5g %d %zu %d %.6g %.6g", sid, it.d, mw, dimg, gb, all.size(), nl, rv - T2, lb - T2);
      for (int i = 0; i < N; i++) fprintf(DUMPF, " %.17g", r.lo[i]);
      for (int i = 0; i < N; i++) fprintf(DUMPF, " %.17g", r.hi[i]);
      fprintf(DUMPF, "\n");
    }
    Child a, b; split_box(r.lo, r.hi, mode, a, b);
    stack.push_back({b, it.d + 1}); stack.push_back({a, it.d + 1});
  }
  st.sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
}
static void root_box(Vec& lo, Vec& hi) {
  for (int k = 0; k < P; k++) for (int h = 0; h < 2; h++) {
    lo[2 * k + h] = max(0.0, ANCH[k][h] - Rthr); hi[2 * k + h] = min(1.0, ANCH[k][h] + Rthr);
  }
}
static vector<pair<Vec, Vec>> frontier(int depth, long& pre) {
  Vec lo, hi; root_box(lo, hi);
  vector<pair<Vec, Vec>> level{{lo, hi}}; pre = 0;
  for (int d = 0; d < depth; d++) {
    vector<pair<Vec, Vec>> nxt;
    for (auto& bx : level) {
      pre++;
      NT r = node_test(bx.first, bx.second);
      if (r.excl) continue;
      Child a, b; split_box(r.lo, r.hi, 0, a, b);
      nxt.push_back({a.lo, a.hi}); nxt.push_back({b.lo, b.hi});
    }
    level = nxt;
  }
  return level;
}
static void run_many(const vector<pair<Vec, Vec>>& boxes, int nth, long cap, double tlim, int mode, const string& outfn, long pre) {
  vector<Stats> res(boxes.size()); atomic<int> nxt(0), done(0); mutex mx;
  auto t0 = chrono::steady_clock::now();
  FILE* fo = fopen(outfn.c_str(), "w");
  auto worker = [&]() {
    for (;;) {
      int i = nxt++;
      if (i >= (int)boxes.size()) break;
      Stats st; solve(boxes[i].first, boxes[i].second, cap, tlim, mode, st, i); res[i] = st;
      lock_guard<mutex> g(mx); int dn = ++done;
      fprintf(fo, "{\"i\": %d, \"nodes\": %ld, \"W\": %ld, \"E\": %ld, \"G\": %ld, \"A\": %ld, \"N\": %ld, \"R\": %ld, \"capped\": %d, \"open\": %ld, \"maxd\": %d, \"sec\": %.2f, \"lo\": [",
              i, st.nodes, st.W, st.E, st.G, st.A, st.Nn, st.R, st.capped, st.open, st.maxd, st.sec);
      for (int k = 0; k < N; k++) fprintf(fo, "%.17g%s", boxes[i].first[k], k < N - 1 ? ", " : "], \"hi\": [");
      for (int k = 0; k < N; k++) fprintf(fo, "%.17g%s", boxes[i].second[k], k < N - 1 ? ", " : "]}\n");
      fflush(fo);
      if (st.nodes > 2000 || st.capped) { printf("SUBTREE %d/%zu i=%d nodes %ld A %ld R %ld G %ld capped %d open %ld maxd %d sec %.1f\n", dn, boxes.size(), i, st.nodes, st.A, st.R, st.G, st.capped, st.open, st.maxd, st.sec); fflush(stdout); }
    }
  };
  vector<thread> th; for (int t = 0; t < nth; t++) th.emplace_back(worker);
  for (auto& t : th) t.join();
  fclose(fo);
  Stats tot; int ncap = 0;
  for (auto& s : res) { tot.nodes += s.nodes; tot.W += s.W; tot.E += s.E; tot.G += s.G; tot.A += s.A; tot.Nn += s.Nn; tot.R += s.R; tot.open += s.open; ncap += s.capped; tot.maxd = max(tot.maxd, s.maxd); }
  double wall = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  printf("TOTAL nodes %ld (+%ld pre = %ld) W %ld E %ld G %ld A %ld N %ld R %ld capped_subtrees %d open %ld maxdepth %d subtrees %zu wall %.0fs\n",
         tot.nodes, pre, tot.nodes + pre, tot.W, tot.E, tot.G, tot.A, tot.Nn, tot.R, ncap, tot.open, tot.maxd, boxes.size(), wall);
}
int main(int argc, char** argv) {
  if (argc < 3) { fprintf(stderr, "usage: see header\n"); return 1; }
  string cmd = argv[1]; load_consts(argv[2]); build_d4(); build_ct(); build_ring(); build_imgcls();
  if (cmd == "rtest") {   // ./loc9 rtest CONSTS BOXFILE : debug r_leaf on given boxes
    ifstream f(argv[3]); string line;
    while (getline(f, line)) {
      istringstream is(line); Vec a, b; for (int i = 0; i < N; i++) is >> a[i]; for (int i = 0; i < N; i++) is >> b[i];
      double c[N], w[N]; for (int i = 0; i < N; i++) { c[i] = (a[i] + b[i]) / 2; w[i] = (b[i] - a[i]) / 2; }
      vector<WC> all; wc_list(c, all); int nl = 0;
      for (auto& cl : all) { bool L = wc_legit(cl, c, w); nl += L; printf("  class kind %d owners %d %d %d bd %d legit %d\n", cl.kind, cl.o[0], cl.no > 1 ? cl.o[1] : -1, cl.no > 2 ? cl.o[2] : -1, cl.bd, (int)L); }
      double v = r_leaf(a, b);
      printf("classes %zu legit %d r_leaf %.12g  (T %.12g) excess %.3g\n", all.size(), nl, v, T2, v - T2);
    }
    return 0;
  }
  if (cmd == "sdiag") {   // per-contact legitimacy' diagnosis on uniform boxes around image 0
    for (double dl : {0.005, 0.0075, 0.01, 0.015, 0.02}) {
      Vec lo, hi; for (int i = 0; i < N; i++) { lo[i] = IMG[0][i] - dl; hi[i] = IMG[0][i] + dl; }
      printf("delta %.4f\n", dl);
      for (int j = 0; j < 18; j++) {
        const WC& c = IMGCLS[0][j]; double vx0, vx1, vy0, vy1;
        bool tr = tie_rect(c, lo.data(), hi.data(), vx0, vx1, vy0, vy1);
        double worst = 1e9; int wq = -1;
        if (tr) for (int q = 0; q < P; q++) { bool own = false; for (int a = 0; a < c.no; a++) own |= c.o[a] == q; if (own) continue;
          double gx = max(0.0, max(lo[2 * q] - vx1, vx0 - hi[2 * q])), gy = max(0.0, max(lo[2 * q + 1] - vy1, vy0 - hi[2 * q + 1])); if (gx * gx + gy * gy - T2 < worst) { worst = gx * gx + gy * gy - T2; wq = q; } }
        printf("  contact %2d kind %d rect %d [%.4f,%.4f]x[%.4f,%.4f] worst nonowner %d margin %.4g\n", j, c.kind, (int)tr, vx0, vx1, vy0, vy1, wq, worst);
      }
    }
    return 0;
  }
  if (cmd == "stest") {
    // largest uniform half-width delta for which the stress check passes at the candidate, per image
    for (int g = 0; g < 8; g++) {
      double best = 0;
      for (double dl = 0.001; dl < 0.2; dl *= 1.05) {
        Vec lo, hi; for (int i = 0; i < N; i++) { lo[i] = IMG[g][i] - dl; hi[i] = IMG[g][i] + dl; }
        if (stress_accept_iv(lo, hi)) best = dl; else break;
      }
      printf("image %d: uniform stress box half-width %.4f  (sigma:", g, best);
      for (int a = 0; a < P; a++) printf(" %d", SIG[g][a]);
      printf(")\n");
    }
    return 0;
  }
  if (cmd == "run" || cmd == "sub") {   // ./loc9 run CONSTS nthreads depth cap tlim [opts] | ./loc9 sub CONSTS nthreads BOXFILE cap tlim [opts]
    int nth = atoi(argv[3]), depth = cmd == "run" ? atoi(argv[4]) : 0; long cap = atol(argv[5]); double tlim = atof(argv[6]);
    string out = "data/loc9_run.jsonl"; int maxsub = 0, mode = 1;
    for (int a = 7; a < argc; a++) {
      string s = argv[a];
      if (s.rfind("out=", 0) == 0) out = s.substr(4);
      else if (s.rfind("maxsub=", 0) == 0) maxsub = atoi(s.c_str() + 7);
      else if (s.rfind("wfrac=", 0) == 0) WFRAC = atof(s.c_str() + 6);
      else if (s.rfind("smax=", 0) == 0) SMAX = atof(s.c_str() + 5);
      else if (s == "nolag") OPT_LAG = false;
      else if (s == "nor") OPT_R = false;
      else if (s == "oldleg") { LEGIV = false; USE_SIV = false; LEGMODE = 0; }
      else if (s == "leg1") LEGMODE = 1;
      else if (s.rfind("nfin=", 0) == 0) NFIN = atof(s.c_str() + 5);
      else if (s.rfind("nbh=", 0) == 0) NBH = atof(s.c_str() + 4);
      else if (s.rfind("stride=", 0) == 0) STRIDE = atoi(s.c_str() + 7);
      else if (s.rfind("nfcut=", 0) == 0) { NFCUT.clear(); stringstream ss(s.substr(6)); string tk; while (getline(ss, tk, ',')) NFCUT.push_back(atof(tk.c_str())); }
      else if (s.rfind("dump=", 0) == 0) DUMPF = fopen(s.c_str() + 5, "w");
      else if (s.rfind("rmaxw=", 0) == 0) RMAXW = atof(s.c_str() + 6);
      else if (s.rfind("rit=", 0) == 0) RL_MAXIT = atoi(s.c_str() + 4);
      else if (s == "nostress") OPT_STRESS = false;
      else if (s == "wide") mode = 0;
      else { fprintf(stderr, "unknown option %s\n", s.c_str()); return 1; }
    }
    long pre = 0; vector<pair<Vec, Vec>> level;
    if (cmd == "run") level = frontier(depth, pre);
    else {
      ifstream f(argv[4]); string line;
      while (getline(f, line)) { istringstream is(line); Vec a, b; bool ok = true; for (int i = 0; i < N && ok; i++) ok = (bool)(is >> a[i]); for (int i = 0; i < N && ok; i++) ok = (bool)(is >> b[i]); if (ok) level.push_back({a, b}); }
    }
    printf("T=%.17g frontier %zu boxes after %ld pre-nodes; wfrac %g lag %d stress %d smax %g\n", T2, level.size(), pre, WFRAC, OPT_LAG, OPT_STRESS, SMAX);
    fflush(stdout);
    if (STRIDE > 1) { vector<pair<Vec, Vec>> l2; for (size_t i = 0; i < level.size(); i += STRIDE) l2.push_back(level[i]); level = l2; }
    if (maxsub > 0 && (int)level.size() > maxsub) level.resize(maxsub);
    run_many(level, nth, cap, tlim, mode, out, pre);
    const char* nm[5] = {"W", "E", "G", "A", "N"};
    printf("HIST bins (sup-dist to nearest image <= 0,.02,.04,.06,.08,.10,.13,.16,.20,.25,.30,>)\n");
    for (int t = 0; t < 5; t++) { printf("%s:", nm[t]); for (int b = 0; b < 12; b++) printf(" %ld", HIST[t][b]); printf("\n"); }
    return 0;
  }
  fprintf(stderr, "unknown command\n"); return 1;
}
