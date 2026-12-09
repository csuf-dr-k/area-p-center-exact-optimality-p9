// ------------------------------------------------------------------ R leaf: convex incidence relaxation
// Witness classes = Voronoi vertices of the box-centre layout (corner / side pair / interior triple)
// that stay legitimate on the box (owners nearest, tie point in Q; heuristic float bounds here).
// Bound: s^2 >= min_{F in B, w} max_e |w_v(e) - F_i(e)|^2 >= phi(nu) for every nu in the simplex,
// phi(nu) = min_{F in B, w} sum_e nu_e |w - F|^2 (separable per coordinate; w eliminated exactly).
struct WC { int kind, o[3], no, bd; };
static bool LEGIV = true;
static bool wc_legit_iv(const WC& cl, const double* lo, const double* hi);
static bool wc_legit2(const WC& cl, const double* lo, const double* hi);
static int LEGMODE = 2;
static bool wc_eval(const WC& c, const double* F, double& px, double& py) {
  CTe e; e.kind = c.kind; e.i = c.o[0]; e.j = c.no > 1 ? c.o[1] : 0; e.k = c.no > 2 ? c.o[2] : 0; e.bd = c.bd;
  if (c.kind == 0) { px = c.bd & 1; py = (c.bd >> 1) & 1; return true; }
  return vert(e, F, px, py);
}
// heuristic legitimacy over the box (centre c, half-widths w): finite differences + margins
static bool wc_legit(const WC& cl, const double* c, const double* w) {
  double px, py; if (!wc_eval(cl, c, px, py)) return false;
  double J[2][N] = {{0}};
  if (cl.kind != 0) {
    const double h = 1e-7;
    for (int a = 0; a < cl.no; a++) for (int hh = 0; hh < 2; hh++) {
      int q = 2 * cl.o[a] + hh; double Fp[N], Fm[N]; memcpy(Fp, c, sizeof Fp); memcpy(Fm, c, sizeof Fm); Fp[q] += h; Fm[q] -= h;
      double ax, ay, bx, by; if (!wc_eval(cl, Fp, ax, ay) || !wc_eval(cl, Fm, bx, by)) return false;
      J[0][q] = (ax - bx) / (2 * h); J[1][q] = (ay - by) / (2 * h);
    }
  }
  double wn2 = 0; for (int a = 0; a < cl.no; a++) for (int hh = 0; hh < 2; hh++) wn2 += w[2 * cl.o[a] + hh] * w[2 * cl.o[a] + hh];
  double vr[2];
  for (int r = 0; r < 2; r++) { double s = 0; for (int q = 0; q < N; q++) s += fabs(J[r][q]) * w[q]; vr[r] = s * 1.1 + 25 * wn2; }
  if (cl.kind == 1 || cl.kind == 0) vr[1] = 0;
  if (cl.kind == 2 || cl.kind == 0) vr[0] = 0;
  double pp[2] = {px, py};
  for (int r = 0; r < 2; r++) if (pp[r] - vr[r] < 0 || pp[r] + vr[r] > 1) return false;
  // owner distance upper bound over the box
  int o = cl.o[0]; double ghi = 0;
  for (int r = 0; r < 2; r++) { double d = fabs(pp[r] - c[2 * o + r]) + vr[r] + w[2 * o + r]; ghi += d * d; }
  // tighter: owner distances are tied; use min over owners of the upper bound
  for (int a = 1; a < cl.no; a++) {
    int oo = cl.o[a]; double g2 = 0;
    for (int r = 0; r < 2; r++) { double d = fabs(pp[r] - c[2 * oo + r]) + vr[r] + w[2 * oo + r]; g2 += d * d; }
    ghi = min(ghi, g2);
  }
  for (int q = 0; q < P; q++) {
    bool own = false; for (int a = 0; a < cl.no; a++) own |= cl.o[a] == q;
    if (own) continue;
    double gp = 0;
    for (int r = 0; r < 2; r++) { double g = max(0.0, fabs(pp[r] - c[2 * q + r]) - vr[r] - w[2 * q + r]); gp += g * g; }
    if (gp <= ghi) return false;
  }
  return true;
}
static void wc_list(const double* F, vector<WC>& out) {
  out.clear();
  for (auto& e : CT) {
    double px, py; if (!vert(e, F, px, py)) continue;
    if (e.kind != 0 && !(px >= 0 && px <= 1 && py >= 0 && py <= 1)) continue;
    double d[P], dmin = 1e300; for (int m = 0; m < P; m++) { d[m] = (px - F[2 * m]) * (px - F[2 * m]) + (py - F[2 * m + 1]) * (py - F[2 * m + 1]); dmin = min(dmin, d[m]); }
    if (sqrt(dmin) < Rthr - 0.06) continue;
    WC c; c.kind = e.kind; c.bd = e.kind == 0 ? (e.i + 2 * e.j) : e.bd;
    if (e.kind == 0) { int am = 0; for (int m = 1; m < P; m++) if (d[m] < d[am]) am = m; c.o[0] = am; c.no = 1; }
    else {
      int ow[3] = {e.i, e.j, e.k}; c.no = e.kind == 3 ? 3 : 2;
      bool ok = true;
      for (int m = 0; m < P && ok; m++) { bool own = false; for (int a = 0; a < c.no; a++) own |= ow[a] == m; if (!own && d[m] <= d[ow[0]] * (1 + 1e-9)) ok = false; }
      if (!ok) continue;
      for (int a = 0; a < c.no; a++) c.o[a] = ow[a];
    }
    out.push_back(c);
  }
}
// inner minimisation for fixed nu: per coordinate h, minimise sum_v sum_{i in O_v} nu_vi (w_vh - F_ih)^2, F in box
struct Inc { int v, i; };
static double inner_min(const vector<WC>& cls, const vector<Inc>& inc, const vector<double>& nu, const double* lo, const double* hi, double* Fopt, vector<double>* q_e) {
  int nv = cls.size(); double total = 0;
  vector<double> nv_sum(nv, 0.0); for (size_t e = 0; e < inc.size(); e++) nv_sum[inc[e].v] += nu[e];
  for (int h = 0; h < 2; h++) {
    // quadratic in F_h (9 vars): sum over incidences; free coords use Laplacian form, fixed coords anchored
    double A[P][P] = {{0}}, b[P] = {0}, c0 = 0;
    for (int v = 0; v < nv; v++) {
      const WC& cl = cls[v]; bool fixed = (cl.kind == 0) || (cl.kind == 1 && h == 1) || (cl.kind == 2 && h == 0);
      if (fixed) {
        double X = cl.kind == 0 ? ((h == 0) ? (cl.bd & 1) : ((cl.bd >> 1) & 1)) : cl.bd;
        for (size_t e = 0; e < inc.size(); e++) if (inc[e].v == v) { int i = inc[e].i; A[i][i] += nu[e]; b[i] += nu[e] * X; c0 += nu[e] * X * X; }
      } else if (nv_sum[v] > 0) {
        double S = nv_sum[v];
        vector<pair<int, double>> mem; for (size_t e = 0; e < inc.size(); e++) if (inc[e].v == v) mem.push_back({inc[e].i, nu[e]});
        for (auto& p : mem) A[p.first][p.first] += p.second;
        for (auto& p : mem) for (auto& q : mem) A[p.first][q.first] -= p.second * q.second / S;
      }
    }
    // projected Gauss-Seidel on 0.5? objective f(F) = F^T A F - 2 b^T F + c0
    double x[P]; for (int i = 0; i < P; i++) x[i] = min(max(0.5 * (lo[2 * i + h] + hi[2 * i + h]), lo[2 * i + h]), hi[2 * i + h]);
    for (int it = 0; it < 400; it++) {
      double mx = 0;
      for (int i = 0; i < P; i++) {
        if (A[i][i] <= 1e-300) { continue; }
        double g = 0; for (int j = 0; j < P; j++) if (j != i) g += A[i][j] * x[j];
        double ni = (b[i] - g) / A[i][i]; ni = min(max(ni, lo[2 * i + h]), hi[2 * i + h]);
        mx = max(mx, fabs(ni - x[i])); x[i] = ni;
      }
      if (mx < 1e-16) break;
    }
    // value and rigorous-style linearisation correction (convexity): f(x) + sum_i min(g_i (lo-x), g_i (hi-x))
    double f = c0, corr = 0;
    for (int i = 0; i < P; i++) { double Ax = 0; for (int j = 0; j < P; j++) Ax += A[i][j] * x[j]; f += x[i] * Ax - 2 * b[i] * x[i]; double g = 2 * (Ax - b[i]); corr += min(g * (lo[2 * i + h] - x[i]), g * (hi[2 * i + h] - x[i])); }
    total += f + corr;
    for (int i = 0; i < P; i++) Fopt[2 * i + h] = x[i];
  }
  if (q_e) {
    q_e->assign(inc.size(), 0.0);
    for (int v = 0; v < nv; v++) {
      const WC& cl = cls[v]; double wv[2];
      for (int h = 0; h < 2; h++) {
        bool fixed = (cl.kind == 0) || (cl.kind == 1 && h == 1) || (cl.kind == 2 && h == 0);
        if (fixed) wv[h] = cl.kind == 0 ? ((h == 0) ? (cl.bd & 1) : ((cl.bd >> 1) & 1)) : cl.bd;
        else { double s = 0, S = 0; for (size_t e = 0; e < inc.size(); e++) if (inc[e].v == v) { s += nu[e] * Fopt[2 * inc[e].i + h]; S += nu[e]; } wv[h] = S > 0 ? s / S : 0; }
      }
      for (size_t e = 0; e < inc.size(); e++) if (inc[e].v == v) { int i = inc[e].i; (*q_e)[e] = (wv[0] - Fopt[2 * i]) * (wv[0] - Fopt[2 * i]) + (wv[1] - Fopt[2 * i + 1]) * (wv[1] - Fopt[2 * i + 1]); }
    }
  }
  return total;
}
static long RL_ITERS = 0, RL_CALLS = 0;
static int RL_MAXIT = 60;
static bool chol_solve(int n, vector<double>& H, vector<double>& g) {   // solves H x = g in place (g), H overwritten
  for (int j = 0; j < n; j++) {
    double d = H[j * n + j];
    for (int k = 0; k < j; k++) d -= H[j * n + k] * H[j * n + k];
    if (!(d > 1e-300)) return false;
    d = sqrt(d); H[j * n + j] = d;
    for (int i = j + 1; i < n; i++) { double s = H[i * n + j]; for (int k = 0; k < j; k++) s -= H[i * n + k] * H[j * n + k]; H[i * n + j] = s / d; }
  }
  for (int i = 0; i < n; i++) { double s = g[i]; for (int k = 0; k < i; k++) s -= H[i * n + k] * g[k]; g[i] = s / H[i * n + i]; }
  for (int i = n - 1; i >= 0; i--) { double s = g[i]; for (int k = i + 1; k < n; k++) s -= H[k * n + i] * g[k]; g[i] = s / H[i * n + i]; }
  return true;
}
// Primal log-barrier Newton for  min z  s.t. |w_v - F_i|^2 <= z (incidences), F in box, w free.
// Returns barrier duals nu (normalised) in nu_out.
static bool barrier_nu(const vector<WC>& cls, const vector<Inc>& inc, const double* lo, const double* hi, vector<double>& nu_out) {
  int nv = cls.size(), E = inc.size();
  // free witness coordinate slots
  vector<array<int, 2>> slot(nv); int m = 0;
  for (int v = 0; v < nv; v++) for (int h = 0; h < 2; h++) {
    bool fixed = (cls[v].kind == 0) || (cls[v].kind == 1 && h == 1) || (cls[v].kind == 2 && h == 0);
    slot[v][h] = fixed ? -1 : 18 + m++;
  }
  int n = 18 + m + 1, Z = n - 1;
  vector<double> x(n, 0.0);
  for (int i = 0; i < N; i++) x[i] = 0.5 * (lo[i] + hi[i]);
  auto wval = [&](const vector<double>& X, int v, int h) -> double {
    if (slot[v][h] >= 0) return X[slot[v][h]];
    const WC& cl = cls[v];
    return cl.kind == 0 ? ((h == 0) ? (cl.bd & 1) : ((cl.bd >> 1) & 1)) : cl.bd;
  };
  for (int v = 0; v < nv; v++) { double px, py; wc_eval(cls[v], x.data(), px, py); if (slot[v][0] >= 0) x[slot[v][0]] = px; if (slot[v][1] >= 0) x[slot[v][1]] = py; }
  auto qe = [&](const vector<double>& X, int e) { int v = inc[e].v, i = inc[e].i; double dx = wval(X, v, 0) - X[2 * i], dy = wval(X, v, 1) - X[2 * i + 1]; return dx * dx + dy * dy; };
  double qm = 0; for (int e = 0; e < E; e++) qm = max(qm, qe(x, e));
  x[Z] = qm + 1e-3;
  double t = 1.0 / 1e-3 * E;
  vector<double> H(n * n), g(n), dx(n), xn(n);
  for (int outer = 0; outer < 40; outer++) {
    for (int it = 0; it < 60; it++) {
      RL_ITERS++;
      fill(H.begin(), H.end(), 0.0); fill(g.begin(), g.end(), 0.0);
      g[Z] = t;
      for (int e = 0; e < E; e++) {
        int v = inc[e].v, i = inc[e].i;
        double s = x[Z] - qe(x, e); if (s <= 0) return false;
        // grad of s: dz = 1, d/dF_ih = 2 (w_h - F_ih), d/dw_h = -2 (w_h - F_ih)
        int idx[5]; double gs[5]; int k = 0;
        idx[k] = Z; gs[k++] = 1.0;
        for (int h = 0; h < 2; h++) {
          double d = wval(x, v, h) - x[2 * i + h];
          idx[k] = 2 * i + h; gs[k++] = 2 * d;
          if (slot[v][h] >= 0) { idx[k] = slot[v][h]; gs[k++] = -2 * d; }
        }
        for (int a = 0; a < k; a++) { g[idx[a]] -= gs[a] / s; for (int b = 0; b < k; b++) H[idx[a] * n + idx[b]] += gs[a] * gs[b] / (s * s); }
        // Hessian of -log s includes  (hess q)/s : q = sum_h (w_h - F_ih)^2
        for (int h = 0; h < 2; h++) {
          int fi = 2 * i + h; H[fi * n + fi] += 2 / s;
          if (slot[v][h] >= 0) { int wi = slot[v][h]; H[wi * n + wi] += 2 / s; H[fi * n + wi] -= 2 / s; H[wi * n + fi] -= 2 / s; }
        }
      }
      for (int i = 0; i < N; i++) {
        double a = x[i] - lo[i], b = hi[i] - x[i];
        if (hi[i] - lo[i] <= 0) { H[i * n + i] += 1; continue; }
        if (a <= 0 || b <= 0) return false;
        g[i] += -1 / a + 1 / b; H[i * n + i] += 1 / (a * a) + 1 / (b * b);
      }
      for (int i = 0; i < n; i++) H[i * n + i] += 1e-14;
      vector<double> Hc = H; dx = g;
      if (!chol_solve(n, Hc, dx)) return false;
      double dec = 0; for (int i = 0; i < n; i++) dec += dx[i] * g[i];
      if (dec < 1e-10) break;
      // backtracking on the barrier value
      auto phi = [&](const vector<double>& X, bool& ok) {
        double val = t * X[Z]; ok = true;
        for (int e = 0; e < E; e++) { double s = X[Z] - qe(X, e); if (s <= 0) { ok = false; return 0.0; } val -= log(s); }
        for (int i = 0; i < N; i++) { if (hi[i] - lo[i] <= 0) continue; double a = X[i] - lo[i], b = hi[i] - X[i]; if (a <= 0 || b <= 0) { ok = false; return 0.0; } val -= log(a) + log(b); }
        return val;
      };
      bool ok; double f0 = phi(x, ok), st = 1.0;
      for (int ls = 0; ls < 60; ls++) {
        for (int i = 0; i < n; i++) xn[i] = x[i] - st * dx[i];
        double f1 = phi(xn, ok);
        if (ok && f1 <= f0 - 0.25 * st * dec) break;
        st *= 0.5;
      }
      if (!ok) return false;
      x = xn;
    }
    if (E / t < 1e-13) break;
    t *= 8;
  }
  nu_out.assign(E, 0.0); double S = 0;
  for (int e = 0; e < E; e++) { double s = x[Z] - qe(x, e); nu_out[e] = 1 / (t * s); S += nu_out[e]; }
  for (auto& v : nu_out) v /= S;
  return true;
}
static double r_leaf(const Vec& lo, const Vec& hi) {
  double c[N], w[N]; for (int i = 0; i < N; i++) { c[i] = (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
  vector<WC> all, cls; wc_list(c, all);
  for (auto& cl : all) if (LEGMODE == 2 ? wc_legit2(cl, lo.data(), hi.data()) : LEGIV ? wc_legit_iv(cl, lo.data(), hi.data()) : wc_legit(cl, c, w)) cls.push_back(cl);
  if (cls.empty()) return -1;
  vector<Inc> inc; for (size_t v = 0; v < cls.size(); v++) for (int a = 0; a < cls[v].no; a++) inc.push_back({(int)v, cls[v].o[a]});
  RL_CALLS++;
  vector<double> nu; double F[N];
  if (!barrier_nu(cls, inc, lo.data(), hi.data(), nu)) return -1;
  return inner_min(cls, inc, nu, lo.data(), hi.data(), F, nullptr);
}
