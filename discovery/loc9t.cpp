// loc9t.cpp -- discovery tool (NOT part of any proof; floating point, untrusted).
// loc9t = loc9n + (2026-12-05) D4 normalization (option d4: facility 4 rooted in [1/2, 1/2+R]^2, symmetry
// exclusion 'Y' when its box lies strictly below the diagonal, y1 < x0), exact near-field acceptance box
// (option nbfile=FILE: 18 lo then 18 hi, anchor labels; acceptance 'A' only inside it), split traces for
// exact replay (option trace=FILE: one line "sid tokens" per subtree, pre-order, tokens S<q>:<v> or a leaf
// letter), and command `front` (pre-order skeleton trace and frontier boxes, as AttainmentP8 loc8r front).
// Localization branch-and-bound for the p=9 square covering at squared threshold T, with all nine
// facilities labeled by the nine anchors (a = 3i+j, anchor (i/2, j/2)).  Node test, in order:
//   (1) anchor contraction + fixed-witness exclusion + single-coverer contraction (rounds);
//   (2) stress acceptance 'A': moving-contact topology of one of the 8 D4 images holds on the box
//       (then the stress identity gives s^2 >= t*; heuristic float bounds here);
//   (3) linear Lagrangian moving-witness leaf 'G' (affine witnesses, LP multipliers) as in loc8.cpp.
// Generic pieces (dense simplex, 2nd-order AD) are copied verbatim from AttainmentP8/discovery/loc8.cpp.
// build: g++ -O2 -march=native -std=c++17 -pthread -o loc9 loc9.cpp
// usage: ./loc9 run CONSTS nthreads depth cap tlim [opts]  |  ./loc9 stest CONSTS
#include <cstdio>
#include <cstdlib>
#include <cmath>
#include <cstring>
#include <vector>
#include <array>
#include <map>
#include <string>
#include <algorithm>
#include <thread>
#include <atomic>
#include <mutex>
#include <chrono>
#include <fstream>
#include <sstream>
#include <random>
using namespace std;
static const int P = 9, N = 18;
typedef array<double, N> Vec;
// ------------------------------------------------------------------ dense simplex
// minimize c.x  s.t.  Aub x <= bub (bub >= 0),  Aeq x = beq (beq >= 0),  x >= 0.  Returns 0 if optimal.
static int lp_solve(int nx, const vector<double>& c, int mub, const vector<double>& Aub, const vector<double>& bub,
                    int meq, const vector<double>& Aeq, const vector<double>& beq, vector<double>& x) {
  const int m = mub + meq, n = nx + mub + meq, W = n + 1;
  vector<double> T((m + 1) * W, 0.0); vector<int> B(m);
  for (int r = 0; r < mub; r++) {
    for (int j = 0; j < nx; j++) T[r * W + j] = Aub[r * nx + j];
    T[r * W + nx + r] = 1; T[r * W + n] = bub[r]; B[r] = nx + r;
  }
  for (int e = 0; e < meq; e++) {
    int r = mub + e;
    for (int j = 0; j < nx; j++) T[r * W + j] = Aeq[e * nx + j];
    T[r * W + nx + mub + e] = 1; T[r * W + n] = beq[e]; B[r] = nx + mub + e;
  }
  const double EPS = 1e-11, PIV = 1e-9, FTOL = 1e-12;
  double* obj = &T[m * W];
  auto pivot = [&](int pr, int pc) {
    double pv = T[pr * W + pc];
    for (int j = 0; j < W; j++) T[pr * W + j] /= pv;
    for (int r = 0; r <= m; r++) {
      if (r == pr) continue;
      double f = T[r * W + pc];
      if (f == 0) continue;
      for (int j = 0; j < W; j++) T[r * W + j] -= f * T[pr * W + j];
      T[r * W + pc] = 0;
    }
    B[pr] = pc;
  };
  auto run = [&](int ncols) -> int {           // columns >= ncols may not enter
    int degen = 0;
    for (int it = 0; it < 20000; it++) {
      int pc = -1; double best = -EPS;
      bool bland = degen > 30;
      for (int j = 0; j < ncols; j++) {
        if (obj[j] < best) { pc = j; best = obj[j]; if (bland) break; }
      }
      if (pc < 0) return 0;
      // Harris two-pass ratio test: bound with a feasibility tolerance, then the largest pivot
      double tmax = 1e300;
      for (int r = 0; r < m; r++) {
        double a = T[r * W + pc];
        if (a > PIV) tmax = min(tmax, (max(0.0, T[r * W + n]) + FTOL) / a);
      }
      if (tmax >= 1e300) return 3;             // unbounded
      int pr = -1; double ba = 0;
      for (int r = 0; r < m; r++) {
        double a = T[r * W + pc];
        if (a > PIV && max(0.0, T[r * W + n]) / a <= tmax && (pr < 0 || a > ba * (1 + 1e-12) || (a >= ba * (1 - 1e-12) && B[r] < B[pr]))) { pr = r; ba = a; }
      }
      double br = max(0.0, T[pr * W + n]) / ba;
      if (br <= 1e-15) degen++; else degen = 0;
      pivot(pr, pc);
      for (int r = 0; r < m; r++) if (T[r * W + n] < 0 && T[r * W + n] > -1e-9) T[r * W + n] = 0;
    }
    return 4;
  };
  static bool dbg = getenv("LPDBG") != nullptr;
  if (meq > 0) {   // phase 1: minimize the sum of artificials
    for (int j = 0; j < W; j++) obj[j] = 0;
    for (int e = 0; e < meq; e++) { int r = mub + e; for (int j = 0; j < W; j++) obj[j] -= T[r * W + j]; }
    for (int e = 0; e < meq; e++) obj[nx + mub + e] = 0;
    int st = run(nx + mub);
    if (dbg) { fprintf(stderr, "phase1 st %d z %.3g basis:", st, -obj[n]); for (int r = 0; r < m; r++) if (B[r] >= nx + mub) fprintf(stderr, " art@%d=%.3g", r, T[r * W + n]); fprintf(stderr, "\n"); }
    if (st != 0) return st;
    if (-obj[n] > 1e-9) return 2;              // infeasible
    for (int r = 0; r < m; r++) if (B[r] >= nx + mub) {
      int pc = -1;
      for (int j = 0; j < nx + mub; j++) if (fabs(T[r * W + j]) > 1e-9) { pc = j; break; }
      if (pc >= 0) pivot(r, pc);
    }
  }
  for (int j = 0; j < W; j++) obj[j] = 0;      // phase 2
  for (int j = 0; j < nx; j++) obj[j] = c[j];
  for (int r = 0; r < m; r++) {
    int b = B[r]; double cb = b < nx ? c[b] : 0.0;
    if (cb != 0) for (int j = 0; j < W; j++) obj[j] -= cb * T[r * W + j];
  }
  int st = run(nx + mub);
  if (dbg) { fprintf(stderr, "phase2 st %d basis:", st); for (int r = 0; r < m; r++) if (B[r] >= nx + mub) fprintf(stderr, " art@%d=%.3g", r, T[r * W + n]); fprintf(stderr, "\n"); }
  if (st != 0) return st;
  x.assign(nx, 0.0);
  for (int r = 0; r < m; r++) if (B[r] < nx) x[B[r]] = max(0.0, T[r * W + n]);
  // feasibility check against the ORIGINAL data (tableau drift guard)
  double viol = 0;
  for (int r = 0; r < mub; r++) { double s = 0; for (int j = 0; j < nx; j++) s += Aub[r * nx + j] * x[j]; viol = max(viol, s - bub[r]); }
  for (int e = 0; e < meq; e++) { double s = 0; for (int j = 0; j < nx; j++) s += Aeq[e * nx + j] * x[j]; viol = max(viol, fabs(s - beq[e])); }
  if (dbg) fprintf(stderr, "lp viol %.3g\n", viol);
  if (viol > 1e-8) return 5;
  return 0;
}

template <int n> struct D2 {
  double v, g[n], h[n][n];
  static D2 cst(double c) { D2 r; r.v = c; memset(r.g, 0, sizeof r.g); memset(r.h, 0, sizeof r.h); return r; }
  static D2 var(int i, double c) { D2 r = cst(c); r.g[i] = 1; return r; }
};
template <int n> D2<n> operator+(const D2<n>& a, const D2<n>& b) {
  D2<n> r; r.v = a.v + b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] + b.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = a.h[i][j] + b.h[i][j]; }
  return r;
}
template <int n> D2<n> operator-(const D2<n>& a, const D2<n>& b) {
  D2<n> r; r.v = a.v - b.v;
  for (int i = 0; i < n; i++) { r.g[i] = a.g[i] - b.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = a.h[i][j] - b.h[i][j]; }
  return r;
}
template <int n> D2<n> operator*(const D2<n>& a, const D2<n>& b) {
  D2<n> r; r.v = a.v * b.v;
  for (int i = 0; i < n; i++) {
    r.g[i] = a.v * b.g[i] + b.v * a.g[i];
    for (int j = 0; j < n; j++) r.h[i][j] = a.v * b.h[i][j] + b.v * a.h[i][j] + a.g[i] * b.g[j] + b.g[i] * a.g[j];
  }
  return r;
}
template <int n> D2<n> operator*(double s, const D2<n>& a) {
  D2<n> r; r.v = s * a.v;
  for (int i = 0; i < n; i++) { r.g[i] = s * a.g[i]; for (int j = 0; j < n; j++) r.h[i][j] = s * a.h[i][j]; }
  return r;
}
template <int n> D2<n> inv(const D2<n>& b) {
  D2<n> r; double iv = 1 / b.v, iv2 = iv * iv, iv3 = iv2 * iv; r.v = iv;
  for (int i = 0; i < n; i++) {
    r.g[i] = -b.g[i] * iv2;
    for (int j = 0; j < n; j++) r.h[i][j] = -b.h[i][j] * iv2 + 2 * b.g[i] * b.g[j] * iv3;
  }
  return r;
}
template <int n> D2<n> operator/(const D2<n>& a, const D2<n>& b) { return a * inv(b); }

// ------------------------------------------------------------------ constants
static double T2, Rthr, TSTAR;
static double ANCH[P][2], CAND[N];
static double CX[18], CY[18]; static int CFM[18], COWN[18][3], CNO[18];
static double SMAX = 0.08;      // stress check only for boxes within this sup distance of an image centre
static double MARGIN = 0.0;     // extra absolute margin in the stress check (float safety)
static map<string, vector<double>> loadfile(const char* fn) {
  map<string, vector<double>> M; ifstream f(fn);
  if (!f) { fprintf(stderr, "cannot open %s\n", fn); exit(1); }
  string name; size_t n;
  while (f >> name >> n) { vector<double> v(n); for (auto& x : v) f >> x; M[name] = v; }
  return M;
}
static void load_consts(const char* fn) {
  auto M = loadfile(fn);
  T2 = M["T"][0]; Rthr = sqrt(T2); TSTAR = M["TSTAR"][0];
  for (int a = 0; a < P; a++) { ANCH[a][0] = M["ANCH"][2 * a]; ANCH[a][1] = M["ANCH"][2 * a + 1]; }
  for (int i = 0; i < N; i++) CAND[i] = M["CAND"][i];
  auto& c = M["CONTACT"];
  for (int j = 0; j < 18; j++) {
    CX[j] = c[6 * j]; CY[j] = c[6 * j + 1]; CFM[j] = (int)c[6 * j + 2]; CNO[j] = 0;
    for (int k = 0; k < 3; k++) { COWN[j][k] = (int)c[6 * j + 3 + k]; if (COWN[j][k] >= 0) CNO[j]++; }
  }
}
// ------------------------------------------------------------------ D4
static void gapply(int g, double x, double y, double& ox, double& oy) {
  if (g & 1) swap(x, y);
  if (g & 2) x = 1 - x;
  if (g & 4) y = 1 - y;
  ox = x; oy = y;
}
static int GINV[8], SIG[8][P];
static double IMG[8][N];
static void build_d4() {
  for (int g = 0; g < 8; g++) {
    for (int h = 0; h < 8; h++) {
      bool ok = true;
      for (double px : {0.1, 0.7}) for (double py : {0.2, 0.9}) {
        double ax, ay, bx, by; gapply(g, px, py, ax, ay); gapply(h, ax, ay, bx, by);
        if (fabs(bx - px) > 1e-12 || fabs(by - py) > 1e-12) ok = false;
      }
      if (ok) GINV[g] = h;
    }
    for (int a = 0; a < P; a++) {
      double x, y; gapply(g, ANCH[a][0], ANCH[a][1], x, y);
      int b = (int)lround(2 * x) * 3 + (int)lround(2 * y); SIG[g][a] = b;
      gapply(g, CAND[2 * a], CAND[2 * a + 1], IMG[g][2 * b], IMG[g][2 * b + 1]);
    }
  }
}
static void gbox(int g, double x0, double x1, double y0, double y1, double& ox0, double& ox1, double& oy0, double& oy1) {
  double ax, ay, bx, by; gapply(g, x0, y0, ax, ay); gapply(g, x1, y1, bx, by);
  ox0 = min(ax, bx); ox1 = max(ax, bx); oy0 = min(ay, by); oy1 = max(ay, by);
}
// pulled-back box: G_a = g^{-1}(F'_{sigma_g(a)})
static void pull(const Vec& lo, const Vec& hi, int g, double* glo, double* ghi) {
  int gi = GINV[g];
  for (int a = 0; a < P; a++) {
    int b = SIG[g][a];
    gbox(gi, lo[2 * b], hi[2 * b], lo[2 * b + 1], hi[2 * b + 1], glo[2 * a], ghi[2 * a], glo[2 * a + 1], ghi[2 * a + 1]);
  }
}
// ------------------------------------------------------------------ stress topology check (candidate frame)
struct CE { double g, g1[6], g2[6][6], vv[2], jv[2][6]; };
static void contact_eval(int j, const double* c, CE& o) {
  typedef D2<6> D;
  int n = CNO[j];
  D v[3][2];
  for (int a = 0; a < 3; a++) for (int h = 0; h < 2; h++) v[a][h] = a < n ? D::var(2 * a + h, c[2 * COWN[j][a] + h]) : D::cst(0);
  D px = v[0][0], py = v[0][1], vx, vy;
  if (CFM[j] == 3) { vx = D::cst(CX[j]); vy = D::cst(CY[j]); }
  else if (CFM[j] == 1) {     // x fixed, y free
    D X = D::cst(CX[j]), qx = v[1][0], qy = v[1][1];
    vx = X; vy = ((qx - X) * (qx - X) + qy * qy - (px - X) * (px - X) - py * py) / (2.0 * (qy - py));
  } else if (CFM[j] == 2) {   // y fixed, x free
    D Y = D::cst(CY[j]), qx = v[1][0], qy = v[1][1];
    vy = Y; vx = ((qy - Y) * (qy - Y) + qx * qx - (py - Y) * (py - Y) - px * px) / (2.0 * (qx - px));
  } else {
    D qx = v[1][0], qy = v[1][1], rx = v[2][0], ry = v[2][1];
    D m11 = 2.0 * (qx - px), m12 = 2.0 * (qy - py), m21 = 2.0 * (rx - px), m22 = 2.0 * (ry - py);
    D r1 = qx * qx + qy * qy - px * px - py * py, r2 = rx * rx + ry * ry - px * px - py * py;
    D det = m11 * m22 - m12 * m21;
    vx = (r1 * m22 - r2 * m12) / det; vy = (m11 * r2 - m21 * r1) / det;
  }
  D gg = (vx - px) * (vx - px) + (vy - py) * (vy - py);
  o.g = gg.v; o.vv[0] = vx.v; o.vv[1] = vy.v;
  for (int i = 0; i < 6; i++) { o.g1[i] = gg.g[i]; o.jv[0][i] = vx.g[i]; o.jv[1][i] = vy.g[i]; for (int k = 0; k < 6; k++) o.g2[i][k] = gg.h[i][k]; }
}
static bool contact_ok(int j, const double* c, const double* w) {
  int n = CNO[j];
  double vr[2] = {0, 0}, vv[2], ghi;
  if (CFM[j] == 3) {
    vv[0] = CX[j]; vv[1] = CY[j];
    int o = COWN[j][0]; double s = 0;
    for (int h = 0; h < 2; h++) { double d = fabs(vv[h] - c[2 * o + h]) + w[2 * o + h]; s += d * d; }
    ghi = s;
  } else {
    CE o; contact_eval(j, c, o);
    double wl[6] = {0}, wn2 = 0;
    for (int a = 0; a < n; a++) for (int h = 0; h < 2; h++) { wl[2 * a + h] = w[2 * COWN[j][a] + h]; wn2 += wl[2 * a + h] * wl[2 * a + h]; }
    for (int r = 0; r < 2; r++) { double s = 0; for (int a = 0; a < 2 * n; a++) s += fabs(o.jv[r][a]) * wl[a]; vr[r] = s * 1.1 + 25 * wn2; }
    if (CFM[j] == 1) vr[0] = 0;
    if (CFM[j] == 2) vr[1] = 0;
    vv[0] = o.vv[0]; vv[1] = o.vv[1];
    if (!isfinite(vv[0]) || !isfinite(vv[1])) return false;
    if (min(vv[0] - vr[0], vv[1] - vr[1]) < 0 || max(vv[0] + vr[0], vv[1] + vr[1]) > 1) return false;
    double s1 = 0, s2 = 0;
    for (int a = 0; a < 2 * n; a++) { s1 += fabs(o.g1[a]) * wl[a]; for (int b = 0; b < 2 * n; b++) s2 += fabs(o.g2[a][b]); }
    ghi = o.g + s1 * 1.1 + 0.75 * s2 * wn2;
  }
  for (int q = 0; q < P; q++) {
    bool own = false; for (int a = 0; a < n; a++) own |= COWN[j][a] == q;
    if (own) continue;
    double gp = 0;
    for (int r = 0; r < 2; r++) { double g = max(0.0, fabs(vv[r] - c[2 * q + r]) - vr[r] - w[2 * q + r]); gp += g * g; }
    if (gp <= ghi + MARGIN) return false;
  }
  return true;
}
static bool scheck0(const double* lo, const double* hi) {
  double c[N], w[N];
  for (int i = 0; i < N; i++) { c[i] = (lo[i] + hi[i]) / 2; w[i] = (hi[i] - lo[i]) / 2; }
  for (int j = 0; j < 18; j++) if (!contact_ok(j, c, w)) return false;
  return true;
}
static bool stress_accept_iv(const Vec& lo, const Vec& hi);
static bool USE_SIV = true;
static bool stress_accept(const Vec& lo, const Vec& hi) {
  if (USE_SIV) return stress_accept_iv(lo, hi);
  for (int g = 0; g < 8; g++) {
    double d = 0; for (int i = 0; i < N; i++) d = max(d, max(fabs(lo[i] - IMG[g][i]), fabs(hi[i] - IMG[g][i])));
    if (d > SMAX) continue;
    double glo[N], ghi[N]; pull(lo, hi, g, glo, ghi);
    if (scheck0(glo, ghi)) return true;
  }
  return false;
}
// ------------------------------------------------------------------ geometry (Voronoi-vertex candidates)
struct Pt { double x, y; };
struct CTe { int kind, i, j, k, bd; };            // kind 0 corner, 1 ey, 2 ex, 3 triple
static vector<CTe> CT;
static void build_ct() {
  int cc[4][2] = {{0, 0}, {1, 0}, {0, 1}, {1, 1}};
  for (auto& c : cc) CT.push_back({0, c[0], c[1], 0, 0});
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int yb = 0; yb < 2; yb++) CT.push_back({1, i, j, 0, yb});
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int xb = 0; xb < 2; xb++) CT.push_back({2, i, j, 0, xb});
  for (int i = 0; i < P; i++) for (int j = i + 1; j < P; j++) for (int k = j + 1; k < P; k++) CT.push_back({3, i, j, k, 0});
}
static bool vert(const CTe& e, const double* F, double& px, double& py) {
  if (e.kind == 0) { px = e.i; py = e.j; return true; }
  if (e.kind == 1) {
    double x1 = F[2 * e.i], y1 = F[2 * e.i + 1], x2 = F[2 * e.j], y2 = F[2 * e.j + 1], yb = e.bd;
    if (fabs(x2 - x1) < 1e-12) return false;
    px = ((x2 * x2 + (yb - y2) * (yb - y2)) - (x1 * x1 + (yb - y1) * (yb - y1))) / (2 * (x2 - x1)); py = yb; return true;
  }
  if (e.kind == 2) {
    double x1 = F[2 * e.i], y1 = F[2 * e.i + 1], x2 = F[2 * e.j], y2 = F[2 * e.j + 1], xb = e.bd;
    if (fabs(y2 - y1) < 1e-12) return false;
    px = xb; py = (((xb - x2) * (xb - x2) + y2 * y2) - ((xb - x1) * (xb - x1) + y1 * y1)) / (2 * (y2 - y1)); return true;
  }
  double xi = F[2 * e.i], yi = F[2 * e.i + 1], xj = F[2 * e.j], yj = F[2 * e.j + 1], xk = F[2 * e.k], yk = F[2 * e.k + 1];
  double a00 = 2 * (xj - xi), a01 = 2 * (yj - yi), a10 = 2 * (xk - xi), a11 = 2 * (yk - yi);
  double b0 = xj * xj + yj * yj - xi * xi - yi * yi, b1 = xk * xk + yk * yk - xi * xi - yi * yi;
  double det = a00 * a11 - a01 * a10;
  if (fabs(det) < 1e-12) return false;
  px = (b0 * a11 - a01 * b1) / det; py = (a00 * b1 - a10 * b0) / det; return true;
}
static double RING[128][2];
static void build_ring() {
  const double OFF[8] = {1e-5, 3e-5, 1e-4, 3e-4, 1e-3, 3e-3, 1e-2, 3e-2};
  for (int o = 0; o < 8; o++) for (int a = 0; a < 16; a++) {
    double an = a * M_PI / 8; RING[o * 16 + a][0] = OFF[o] * cos(an); RING[o * 16 + a][1] = OFF[o] * sin(an);
  }
}
static inline double clip01(double v) { return v < 0 ? 0 : (v > 1 ? 1 : v); }
static void samples(const Vec& lo, const Vec& hi, vector<Pt>& S) {
  double F[N]; for (int i = 0; i < N; i++) F[i] = (lo[i] + hi[i]) / 2;
  S.clear();
  for (int i = 0; i <= 20; i++) for (int j = 0; j <= 20; j++) S.push_back({i / 20.0, j / 20.0});
  double thr = Rthr - 0.03;
  for (auto& e : CT) {
    double px, py;
    if (!vert(e, F, px, py)) continue;
    if (e.kind != 0 && !(px >= -1e-12 && px <= 1 + 1e-12 && py >= -1e-12 && py <= 1 + 1e-12)) continue;
    double m = 1e300;
    for (int f = 0; f < P; f++) { double dx = px - F[2 * f], dy = py - F[2 * f + 1]; m = min(m, dx * dx + dy * dy); }
    if (sqrt(m) < thr) continue;
    S.push_back({clip01(px), clip01(py)});
    for (int r = 0; r < 128; r++) S.push_back({clip01(px + RING[r][0]), clip01(py + RING[r][1])});
  }
}
static inline double md2(const Pt& p, const Vec& lo, const Vec& hi, int f) {
  double dx = max(0.0, max(lo[2 * f] - p.x, p.x - hi[2 * f])), dy = max(0.0, max(lo[2 * f + 1] - p.y, p.y - hi[2 * f + 1]));
  return dx * dx + dy * dy;
}
// ------------------------------------------------------------------ linear Lagrangian leaf (lagbb8.leaf_bound)
static double leaf_bound(const double* F0, const double* w, double T) {
  vector<double> RC; vector<array<double, N>> RG;
  double F[N]; for (int i = 0; i < N; i++) F[i] = F0[i];
  const double h = 1e-7;
  for (auto& e : CT) {
    double px, py;
    if (!vert(e, F, px, py)) continue;
    if (min(px, py) < -1e-9 || max(px, py) > 1 + 1e-9) continue;
    double dd[P], dmin = 1e300;
    for (int m = 0; m < P; m++) { dd[m] = sqrt((F[2 * m] - px) * (F[2 * m] - px) + (F[2 * m + 1] - py) * (F[2 * m + 1] - py)); dmin = min(dmin, dd[m]); }
    if (dmin < Rthr - 0.025) continue;
    int facs[P], nf = 0;
    if (e.kind != 0) { for (int m = 0; m < P; m++) if (dd[m] < dmin + 1e-9) facs[nf++] = m; }
    else { int am = 0; for (int m = 1; m < P; m++) if (dd[m] < dd[am]) am = m; facs[nf++] = am; }
    int ns = e.kind == 3 ? 3 : 2;
    if (e.kind != 0 && nf != ns) continue;
    double A[2][N] = {{0}};
    bool bad = false;
    if (e.kind != 0) {
      for (int q = 0; q < N && !bad; q++) {
        double Fp[N], Fm[N]; memcpy(Fp, F, sizeof F); memcpy(Fm, F, sizeof F); Fp[q] += h; Fm[q] -= h;
        double ax, ay, bx, by;
        if (!vert(e, Fp, ax, ay) || !vert(e, Fm, bx, by)) { bad = true; break; }
        A[0][q] = (ax - bx) / (2 * h); A[1][q] = (ay - by) / (2 * h);
      }
    }
    if (bad) continue;
    if (e.kind == 1) for (int q = 0; q < N; q++) A[1][q] = 0;
    if (e.kind == 2) for (int q = 0; q < N; q++) A[0][q] = 0;
    double ext[2] = {0, 0};
    for (int r = 0; r < 2; r++) for (int q = 0; q < N; q++) ext[r] += fabs(A[r][q]) * w[q];
    double pp[2] = {px, py};
    if (min(pp[0] - ext[0], pp[1] - ext[1]) < 0 || max(pp[0] + ext[0], pp[1] + ext[1]) > 1) continue;
    int own = facs[0];
    auto lin = [&](int m, double& C, double* G) {
      double av0 = pp[0] - F[2 * m], av1 = pp[1] - F[2 * m + 1];
      C = av0 * av0 + av1 * av1;
      for (int q = 0; q < N; q++) {
        double l0 = A[0][q] - (q == 2 * m ? 1 : 0), l1 = A[1][q] - (q == 2 * m + 1 ? 1 : 0);
        G[q] = 2 * (av0 * l0 + av1 * l1);
      }
    };
    double C0, G0[N]; lin(own, C0, G0);
    double hiq0 = C0; for (int q = 0; q < N; q++) hiq0 += fabs(G0[q]) * w[q];
    double Del = 0;
    for (int m = 0; m < P; m++) {
      if (m == own) continue;
      double Cm, Gm[N]; lin(m, Cm, Gm);
      double sh = C0 - Cm; for (int q = 0; q < N; q++) sh += fabs(G0[q] - Gm[q]) * w[q];
      double far = 0;
      for (int r = 0; r < 2; r++) { double g = max(0.0, fabs(pp[r] - F[2 * m + r]) - ext[r] - w[2 * m + r]); far += g * g; }
      if (far >= hiq0) continue;
      Del = max(Del, sh);
    }
    RC.push_back(C0 - Del); array<double, N> g; for (int q = 0; q < N; q++) g[q] = G0[q]; RG.push_back(g);
  }
  int K = RC.size();
  if (K == 0) return -1;
  // max_{mu in simplex} sum mu (C-T) - sum_i |sum_k mu G_ki| w_i, scaled: a_ki = G_ki w_i / sig, c_k = (C_k-T)/sig
  double sig = 1e-300;
  for (int k = 0; k < K; k++) { sig = max(sig, fabs(RC[k] - T)); for (int q = 0; q < N; q++) sig = max(sig, fabs(RG[k][q] * w[q])); }
  int nx = K + N;
  vector<double> c(nx, 0.0), Aub(2 * N * nx, 0.0), bub(2 * N, 0.0), Aeq(nx, 0.0), beq(1, 1.0), x;
  for (int k = 0; k < K; k++) c[k] = -(RC[k] - T) / sig;
  for (int q = 0; q < N; q++) c[K + q] = 1.0;
  for (int q = 0; q < N; q++) {
    for (int k = 0; k < K; k++) { double a = RG[k][q] * w[q] / sig; Aub[(2 * q) * nx + k] = a; Aub[(2 * q + 1) * nx + k] = -a; }
    Aub[(2 * q) * nx + K + q] = -1; Aub[(2 * q + 1) * nx + K + q] = -1;
  }
  for (int k = 0; k < K; k++) Aeq[k] = 1;
  int lps = lp_solve(nx, c, 2 * N, Aub, bub, 1, Aeq, beq, x);
  if (getenv("LBDBG")) {
    fprintf(stderr, "K %d sig %.6g lpstatus %d\n", K, sig, lps);
    for (int k = 0; k < K; k++) { fprintf(stderr, "ROW %.17g", RC[k]); for (int q = 0; q < N; q++) fprintf(stderr, " %.17g", RG[k][q]); fprintf(stderr, "\n"); }
    if (lps == 0) { fprintf(stderr, "MU"); for (int k = 0; k < K; k++) fprintf(stderr, " %.6g", x[k]); fprintf(stderr, "\n"); }
  }
  if (lps != 0) return -1;
  double Ct = 0, Gt[N] = {0};
  for (int k = 0; k < K; k++) { Ct += x[k] * RC[k]; for (int q = 0; q < N; q++) Gt[q] += x[k] * RG[k][q]; }
  double b = Ct; for (int q = 0; q < N; q++) b -= fabs(Gt[q]) * w[q];
  return b;
}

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
// ------------------------------------------------------------------ polynomial legitimacy by mean-value form
// Interval with gradient (over <= 8 local variables).  Value is an enclosure over the box; the
// mean-value enclosure of P over the box is  P(c) + sum_i [dP/dx_i](B) * [-w_i, w_i].
struct IV { double lo, hi; };
static inline IV ivadd(IV a, IV b) { return {a.lo + b.lo, a.hi + b.hi}; }
static inline IV ivsub(IV a, IV b) { return {a.lo - b.hi, a.hi - b.lo}; }
static inline IV ivmul(IV a, IV b) { double p[4] = {a.lo * b.lo, a.lo * b.hi, a.hi * b.lo, a.hi * b.hi}; return {*min_element(p, p + 4), *max_element(p, p + 4)}; }
static inline IV ivsc(double s, IV a) { return s >= 0 ? IV{s * a.lo, s * a.hi} : IV{s * a.hi, s * a.lo}; }
static const int NL = 8;
struct IG { IV v; IV g[NL]; };
static IG igc(double c) { IG r; r.v = {c, c}; for (int i = 0; i < NL; i++) r.g[i] = {0, 0}; return r; }
static IG igv(int i, IV x) { IG r = igc(0); r.v = x; r.g[i] = {1, 1}; return r; }
static IG operator+(const IG& a, const IG& b) { IG r; r.v = ivadd(a.v, b.v); for (int i = 0; i < NL; i++) r.g[i] = ivadd(a.g[i], b.g[i]); return r; }
static IG operator-(const IG& a, const IG& b) { IG r; r.v = ivsub(a.v, b.v); for (int i = 0; i < NL; i++) r.g[i] = ivsub(a.g[i], b.g[i]); return r; }
static IG operator*(const IG& a, const IG& b) { IG r; r.v = ivmul(a.v, b.v); for (int i = 0; i < NL; i++) r.g[i] = ivadd(ivmul(a.v, b.g[i]), ivmul(b.v, a.g[i])); return r; }
static IG operator*(double s, const IG& a) { IG r; r.v = ivsc(s, a.v); for (int i = 0; i < NL; i++) r.g[i] = ivsc(s, a.g[i]); return r; }
// plain double evaluation uses the same template body via this tiny dual
template <class T> struct PolyCtx;
// evaluate the class polynomials generically for type T (double or IG)
template <class T> static void class_polys(const WC& cl, const T* own /*3 points x,y*/, const T* non /* nonowner x,y */, bool with_non,
                                           T& D, T& Nx, T& Ny, T& Phi, T (*cst)(double)) {
  const T &px = own[0], &py = own[1];
  if (cl.kind == 3) {
    const T &qx = own[2], &qy = own[3], &rx = own[4], &ry = own[5];
    T m11 = 2.0 * (qx - px), m12 = 2.0 * (qy - py), m21 = 2.0 * (rx - px), m22 = 2.0 * (ry - py);
    T r1 = qx * qx + qy * qy - px * px - py * py, r2 = rx * rx + ry * ry - px * px - py * py;
    D = m11 * m22 - m12 * m21; Nx = r1 * m22 - r2 * m12; Ny = m11 * r2 - m21 * r1;
    if (with_non) { const T &nx = non[0], &ny = non[1]; Phi = 2.0 * (Nx * (px - nx) + Ny * (py - ny)) + D * (nx * nx + ny * ny - px * px - py * py); }
  } else if (cl.kind == 1) {   // y = Y fixed, x free
    const T &qx = own[2], &qy = own[3]; double Y = cl.bd;
    T Yc = cst(Y);
    D = 2.0 * (qx - px); Nx = (qy - Yc) * (qy - Yc) + qx * qx - (py - Yc) * (py - Yc) - px * px; Ny = Yc * D;
    if (with_non) { const T &nx = non[0], &ny = non[1]; Phi = 2.0 * (Nx * (px - nx) + Ny * (py - ny)) + D * (nx * nx + ny * ny - px * px - py * py); }
  } else if (cl.kind == 2) {   // x = X fixed, y free
    const T &qx = own[2], &qy = own[3]; double X = cl.bd;
    T Xc = cst(X);
    D = 2.0 * (qy - py); Ny = (qx - Xc) * (qx - Xc) + qy * qy - (px - Xc) * (px - Xc) - py * py; Nx = Xc * D;
    if (with_non) { const T &nx = non[0], &ny = non[1]; Phi = 2.0 * (Nx * (px - nx) + Ny * (py - ny)) + D * (nx * nx + ny * ny - px * px - py * py); }
  } else {                     // corner, D = 1
    double X = cl.bd & 1, Y = (cl.bd >> 1) & 1;
    D = cst(1.0); Nx = cst(X); Ny = cst(Y);
    if (with_non) { const T &nx = non[0], &ny = non[1]; Phi = 2.0 * (Nx * (px - nx) + Ny * (py - ny)) + D * (nx * nx + ny * ny - px * px - py * py); }
  }
}
static double dcst(double c) { return c; }
static IG igcst(double c) { return igc(c); }
// enclosure of the class polynomial values over the box: value at centre + gradient enclosure * radius
struct Enc { IV D, Nx, Ny, Phi; };
static Enc class_enc(const WC& cl, const double* lo, const double* hi, int nonown) {
  int nown = cl.no; bool wn = nonown >= 0;
  int vars[8]; int nvar = 0;
  for (int a = 0; a < nown; a++) { vars[nvar++] = 2 * cl.o[a]; vars[nvar++] = 2 * cl.o[a] + 1; }
  if (wn) { vars[nvar++] = 2 * nonown; vars[nvar++] = 2 * nonown + 1; }
  double cc[8], rr[8]; IG ig[8];
  for (int k = 0; k < nvar; k++) { cc[k] = 0.5 * (lo[vars[k]] + hi[vars[k]]); rr[k] = 0.5 * (hi[vars[k]] - lo[vars[k]]); ig[k] = igv(k, {lo[vars[k]], hi[vars[k]]}); }
  double d0, nx0, ny0, ph0 = 0; IG D, Nx, Ny, Ph;
  double ownd[6] = {0}, nond[2] = {0}; IG owni[6], noni[2];
  for (int k = 0; k < 2 * nown; k++) { ownd[k] = cc[k]; owni[k] = ig[k]; }
  for (int k = 2 * nown; k < 6; k++) { ownd[k] = 0; owni[k] = igc(0); }
  if (wn) { nond[0] = cc[2 * nown]; nond[1] = cc[2 * nown + 1]; noni[0] = ig[2 * nown]; noni[1] = ig[2 * nown + 1]; }
  class_polys<double>(cl, ownd, nond, wn, d0, nx0, ny0, ph0, dcst);
  class_polys<IG>(cl, owni, noni, wn, D, Nx, Ny, Ph, igcst);
  auto mv = [&](double v0, const IG& G) { IV r = {v0, v0}; for (int k = 0; k < nvar; k++) r = ivadd(r, ivmul(G.g[k], IV{-rr[k], rr[k]})); return r; };
  Enc e; e.D = mv(d0, D); e.Nx = mv(nx0, Nx); e.Ny = mv(ny0, Ny); e.Phi = wn ? mv(ph0, Ph) : IV{0, 0};
  // intersect with natural enclosures (both valid)
  auto isect = [](IV a, IV b) { return IV{max(a.lo, b.lo), min(a.hi, b.hi)}; };
  e.D = isect(e.D, D.v); e.Nx = isect(e.Nx, Nx.v); e.Ny = isect(e.Ny, Ny.v); if (wn) e.Phi = isect(e.Phi, Ph.v);
  return e;
}
// legitimacy of a witness class over the box [lo,hi]: tie point exists with constant-sign denominator,
// lies in Q (free coordinates), and no nonowner is strictly nearer (all as polynomial sign conditions).
static double LEG_SKIP2 = 0.0;
static bool wc_legit_iv(const WC& cl, const double* lo, const double* hi) {
  Enc e0 = class_enc(cl, lo, hi, -1);
  double sgn;
  if (e0.D.lo > 0) sgn = 1; else if (e0.D.hi < 0) sgn = -1; else return false;
  auto pos = [&](IV a) { return sgn > 0 ? a.lo >= 0 : a.hi <= 0; };          // sgn * a >= 0 over the box
  // in Q: 0 <= N/D <= 1  <=>  sgn*N >= 0 and sgn*(D - N) >= 0  (free coordinates only)
  bool fx = cl.kind == 0 || cl.kind == 2, fy = cl.kind == 0 || cl.kind == 1;
  if (!fx && (!pos(e0.Nx) || !pos(ivsub(e0.D, e0.Nx)))) return false;
  if (!fy && (!pos(e0.Ny) || !pos(ivsub(e0.D, e0.Ny)))) return false;
  // rough tie-point rectangle for skipping far nonowners
  double vx0, vx1, vy0, vy1;
  if (fx) { vx0 = vx1 = (cl.kind == 0) ? (cl.bd & 1) : cl.bd; } else { double a = e0.Nx.lo / e0.D.lo, b = e0.Nx.lo / e0.D.hi, c = e0.Nx.hi / e0.D.lo, d = e0.Nx.hi / e0.D.hi; vx0 = max(0.0, min(min(a, b), min(c, d))); vx1 = min(1.0, max(max(a, b), max(c, d))); }
  if (fy) { vy0 = vy1 = (cl.kind == 0) ? ((cl.bd >> 1) & 1) : cl.bd; } else { double a = e0.Ny.lo / e0.D.lo, b = e0.Ny.lo / e0.D.hi, c = e0.Ny.hi / e0.D.lo, d = e0.Ny.hi / e0.D.hi; vy0 = max(0.0, min(min(a, b), min(c, d))); vy1 = min(1.0, max(max(a, b), max(c, d))); }
  // owner distance upper bound over the rectangle
  int o = cl.o[0];
  double dxm = max(fabs(vx0 - lo[2 * o]), fabs(vx1 - hi[2 * o])), dxm2 = max(fabs(vx1 - lo[2 * o]), fabs(vx0 - hi[2 * o]));
  double dym = max(fabs(vy0 - lo[2 * o + 1]), fabs(vy1 - hi[2 * o + 1])), dym2 = max(fabs(vy1 - lo[2 * o + 1]), fabs(vy0 - hi[2 * o + 1]));
  double ghi = max(dxm, dxm2) * max(dxm, dxm2) + max(dym, dym2) * max(dym, dym2);
  for (int q = 0; q < P; q++) {
    bool own = false; for (int a = 0; a < cl.no; a++) own |= cl.o[a] == q;
    if (own) continue;
    double gx = max(0.0, max(lo[2 * q] - vx1, vx0 - hi[2 * q])), gy = max(0.0, max(lo[2 * q + 1] - vy1, vy0 - hi[2 * q + 1]));
    if (gx * gx + gy * gy > ghi) continue;                     // nonowner certainly farther
    Enc e = class_enc(cl, lo, hi, q);
    if (!pos(e.Phi)) return false;
  }
  return true;
}
// ---- legitimacy' (used inside the contradiction hypothesis s^2 <= T): tie point rectangle V (free coords in
// [0,1]) and every nonowner box at squared distance > T from V.  Rectangle from the rational function v = N/D
// by a mean-value enclosure with interval gradients (quotient rule), intersected with N/D interval division.
static inline IV ivdiv(IV a, IV b) { double p[4] = {a.lo / b.lo, a.lo / b.hi, a.hi / b.lo, a.hi / b.hi}; return {*min_element(p, p + 4), *max_element(p, p + 4)}; }
static IG igdiv(const IG& a, const IG& b) {   // b.v must not contain 0
  IG r; r.v = ivdiv(a.v, b.v); IV b2 = ivmul(b.v, b.v);
  for (int i = 0; i < NL; i++) r.g[i] = ivdiv(ivsub(ivmul(a.g[i], b.v), ivmul(a.v, b.g[i])), b2);
  return r;
}
static bool tie_rect(const WC& cl, const double* lo, const double* hi, double& vx0, double& vx1, double& vy0, double& vy1) {
  bool fx = cl.kind == 0 || cl.kind == 2, fy = cl.kind == 0 || cl.kind == 1;
  if (cl.kind == 0) { vx0 = vx1 = cl.bd & 1; vy0 = vy1 = (cl.bd >> 1) & 1; return true; }
  int nvar = 2 * cl.no; double cc[6], rr[6]; IG ig[6]; double od[6] = {0}; IG oi[6];
  for (int a = 0; a < cl.no; a++) for (int h = 0; h < 2; h++) { int k = 2 * a + h, q = 2 * cl.o[a] + h; cc[k] = 0.5 * (lo[q] + hi[q]); rr[k] = 0.5 * (hi[q] - lo[q]); ig[k] = igv(k, {lo[q], hi[q]}); }
  for (int k = 0; k < 6; k++) { od[k] = k < nvar ? cc[k] : 0; oi[k] = k < nvar ? ig[k] : igc(0); }
  double d0, nx0, ny0, ph0; IG D, Nx, Ny, Ph; double nond[2] = {0, 0}; IG noni[2] = {igc(0), igc(0)};
  class_polys<double>(cl, od, nond, false, d0, nx0, ny0, ph0, dcst);
  class_polys<IG>(cl, oi, noni, false, D, Nx, Ny, Ph, igcst);
  // D enclosure (mean value) must exclude 0
  IV De = {d0, d0}; for (int k = 0; k < nvar; k++) De = ivadd(De, ivmul(D.g[k], IV{-rr[k], rr[k]}));
  De = IV{max(De.lo, D.v.lo), min(De.hi, D.v.hi)};
  if (!(De.lo > 0 || De.hi < 0)) return false;
  D.v = De;
  auto enc = [&](const IG& Nn, double n0, double& a, double& b) {
    IG V = igdiv(Nn, D); double v0 = n0 / d0; IV e = {v0, v0};
    for (int k = 0; k < nvar; k++) e = ivadd(e, ivmul(V.g[k], IV{-rr[k], rr[k]}));
    a = max(e.lo, V.v.lo); b = min(e.hi, V.v.hi);
  };
  if (fx) { vx0 = vx1 = cl.bd; } else enc(Nx, nx0, vx0, vx1);
  if (fy) { vy0 = vy1 = cl.bd; } else enc(Ny, ny0, vy0, vy1);
  return vx0 >= 0 && vx1 <= 1 && vy0 >= 0 && vy1 <= 1;
}
static bool wc_legit2(const WC& cl, const double* lo, const double* hi) {
  double vx0, vx1, vy0, vy1;
  if (!tie_rect(cl, lo, hi, vx0, vx1, vy0, vy1)) return false;
  for (int q = 0; q < P; q++) {
    bool own = false; for (int a = 0; a < cl.no; a++) own |= cl.o[a] == q;
    if (own) continue;
    double gx = max(0.0, max(lo[2 * q] - vx1, vx0 - hi[2 * q])), gy = max(0.0, max(lo[2 * q + 1] - vy1, vy0 - hi[2 * q + 1]));
    if (gx * gx + gy * gy <= T2) return false;
  }
  return true;
}

// S leaf with image classes and polynomial legitimacy
static vector<WC> IMGCLS[8];
static void build_imgcls() {
  for (int g = 0; g < 8; g++) {
    IMGCLS[g].clear();
    for (int j = 0; j < 18; j++) {
      WC c; c.no = CNO[j]; for (int a = 0; a < 3; a++) c.o[a] = a < CNO[j] ? SIG[g][COWN[j][a]] : -1;
      double x, y; gapply(g, CX[j], CY[j], x, y);
      if (CFM[j] == 3) { c.kind = 0; c.bd = (int)lround(x) + 2 * (int)lround(y); }
      else if (CFM[j] == 0) { c.kind = 3; c.bd = 0; }
      else {
        // fixed coordinate after transform: map a second point on the same side
        double x2 = CX[j], y2 = CY[j]; if (CFM[j] == 1) y2 += 0.1; else x2 += 0.1;
        double ax, ay; gapply(g, x2, y2, ax, ay);
        if (fabs(ax - x) < 1e-12) { c.kind = 2; c.bd = (int)lround(x); } else { c.kind = 1; c.bd = (int)lround(y); }
      }
      IMGCLS[g].push_back(c);
    }
  }
}
static bool stress_accept_iv(const Vec& lo, const Vec& hi) {
  for (int g = 0; g < 8; g++) {
    double d = 0; for (int i = 0; i < N; i++) d = max(d, max(fabs(lo[i] - IMG[g][i]), fabs(hi[i] - IMG[g][i])));
    if (d > SMAX) continue;
    bool ok = true;
    for (auto& c : IMGCLS[g]) if (!(LEGMODE == 2 ? wc_legit2(c, lo.data(), hi.data()) : wc_legit_iv(c, lo.data(), hi.data()))) { ok = false; break; }
    if (ok) return true;
  }
  return false;
}
// ------------------------------------------------------------------ node test, split
struct NT { bool excl; char why; Vec lo, hi; };
static bool OPT_LAG = true, OPT_STRESS = true, OPT_R = true; static double RMAXW = 0.05;
static double NBH = 0;   // >0: accept boxes inside IMG[g] +- NBH (near-field product neighborhood)
static bool D4 = false;   // D4 normalization of facility 4
static bool HAVE_NB = false; static double NBLO[N], NBHI[N];   // exact near-field box (anchor labels)
static bool NOY = false, NBSWAP = false; static double NB2LO[N], NB2HI[N];   // quadrant mode: swap image of NB accepted too
static bool nbh_accept(const Vec& lo, const Vec& hi) {
  if (HAVE_NB) {
    bool in = true; for (int i = 0; i < N && in; i++) in = lo[i] >= NBLO[i] && hi[i] <= NBHI[i];
    if (in) return true;
    if (!NBSWAP) return false;
    in = true; for (int i = 0; i < N && in; i++) in = lo[i] >= NB2LO[i] && hi[i] <= NB2HI[i];
    return in;
  }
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
  if (D4 && !NOY && hi[9] < lo[8]) return {true, 'Y', lo, hi};
  if ((NBH > 0 || HAVE_NB) && nbh_accept(lo, hi)) return {true, 'A', lo, hi};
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
static bool ALIGN = false;   // option align: cut at the exact NB faces (image 0) and only around image 0 (with d4)
static bool nf_cut(const Vec& lo, const Vec& hi, int& q, double& v, bool& inside) {
  bool found = false; double bw = 0; inside = false;
  if (ALIGN && HAVE_NB) {
    double d = 0; for (int i = 0; i < N; i++) d = max(d, max(fabs(lo[i] - IMG[0][i]), fabs(hi[i] - IMG[0][i])));
    if (d <= NFIN) inside = true;
    bool ov = true; for (int i = 0; i < N && ov; i++) ov = hi[i] > NBLO[i] && lo[i] < NBHI[i];
    if (ov) for (int i = 0; i < N; i++) for (double vv : {NBLO[i], NBHI[i]})
      if (lo[i] < vv && vv < hi[i] && (!found || hi[i] - lo[i] > bw)) { found = true; bw = hi[i] - lo[i]; q = i; v = vv; }
    for (double r : NFCUT) {
      if (r <= NBH + 1e-12) continue;
      bool ov2 = true; for (int i = 0; i < N && ov2; i++) ov2 = hi[i] > IMG[0][i] - r && lo[i] < IMG[0][i] + r;
      if (!ov2) continue;
      for (int i = 0; i < N; i++) for (double vv : {IMG[0][i] - r, IMG[0][i] + r})
        if (lo[i] < vv && vv < hi[i] && (!found || hi[i] - lo[i] > bw)) { found = true; bw = hi[i] - lo[i]; q = i; v = vv; }
    }
    return found;
  }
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
struct Stats { long nodes = 0, W = 0, E = 0, G = 0, A = 0, Nn = 0, R = 0, Y = 0, open = 0; int capped = 0, maxd = 0; double sec = 0; };
static FILE* TRACEF = nullptr; static mutex TRACEM;
static void solve(const Vec& lo0, const Vec& hi0, long cap, double tlim, int mode, Stats& st, int sid = -1) {
  string tr; char tb[64];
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
      if (TRACEF) { tr += ' '; tr += r.why; }
      if (r.why == 'W') st.W++; else if (r.why == 'E') st.E++; else if (r.why == 'G') st.G++; else if (r.why == 'N') st.Nn++; else if (r.why == 'R') st.R++; else if (r.why == 'Y') st.Y++; else st.A++;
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
    if (TRACEF) {
      int q = -1; for (int i = 0; i < N; i++) if (a.hi[i] != r.hi[i]) { q = i; break; }
      snprintf(tb, sizeof tb, " S%d:%.17g", q, q >= 0 ? a.hi[q] : 0.0); tr += tb;
    }
    stack.push_back({b, it.d + 1}); stack.push_back({a, it.d + 1});
  }
  st.sec = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  if (TRACEF) { lock_guard<mutex> g(TRACEM); fprintf(TRACEF, "%d%s%s\n", sid, tr.c_str(), st.capped ? " CAPPED" : ""); fflush(TRACEF); }
}
static void root_box(Vec& lo, Vec& hi) {
  for (int k = 0; k < P; k++) for (int h = 0; h < 2; h++) {
    lo[2 * k + h] = max(0.0, ANCH[k][h] - Rthr); hi[2 * k + h] = min(1.0, ANCH[k][h] + Rthr);
  }
  if (D4) { lo[8] = 0.5; lo[9] = 0.5; }
}
// pre-order skeleton: closed pre-nodes give their leaf letter, splits "S<q>:<v>", frontier leaves "F"
static void pre_rec(const Vec& lo, const Vec& hi, int d, int depth, long& pre, string& tr, vector<pair<Vec, Vec>>& out) {
  if (d == depth) { tr += " F"; out.push_back({lo, hi}); return; }
  pre++;
  NT r = node_test(lo, hi);
  if (r.excl) { tr += ' '; tr += r.why; return; }
  Child a, b; split_box(r.lo, r.hi, 0, a, b);
  int q = -1; for (int i = 0; i < N; i++) if (a.hi[i] != r.hi[i]) { q = i; break; }
  char tb[64]; snprintf(tb, sizeof tb, " S%d:%.17g", q, a.hi[q]); tr += tb;
  pre_rec(a.lo, a.hi, d + 1, depth, pre, tr, out);
  pre_rec(b.lo, b.hi, d + 1, depth, pre, tr, out);
}
static vector<pair<Vec, Vec>> frontier(int depth, long& pre, string* trace = nullptr) {
  Vec lo, hi; root_box(lo, hi);
  if (trace) { vector<pair<Vec, Vec>> out; pre = 0; pre_rec(lo, hi, 0, depth, pre, *trace, out); return out; }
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
      fprintf(fo, "{\"Y\": %ld, ", st.Y); fprintf(fo, "\"i\": %d, \"nodes\": %ld, \"W\": %ld, \"E\": %ld, \"G\": %ld, \"A\": %ld, \"N\": %ld, \"R\": %ld, \"capped\": %d, \"open\": %ld, \"maxd\": %d, \"sec\": %.2f, \"lo\": [",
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
  for (auto& s : res) { tot.Y += s.Y; tot.nodes += s.nodes; tot.W += s.W; tot.E += s.E; tot.G += s.G; tot.A += s.A; tot.Nn += s.Nn; tot.R += s.R; tot.open += s.open; ncap += s.capped; tot.maxd = max(tot.maxd, s.maxd); }
  double wall = chrono::duration<double>(chrono::steady_clock::now() - t0).count();
  printf("TOTAL Y %ld ", tot.Y);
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
    string out = "data/loc9_run.jsonl"; int maxsub = 0, mode = 1; string FRONTF;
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
      else if (s == "d4") D4 = true;
      else if (s == "align") ALIGN = true;
      else if (s == "q4") { D4 = true; NOY = true; NBSWAP = true; }
      else if (s.rfind("trace=", 0) == 0) TRACEF = fopen(s.c_str() + 6, "w");
      else if (s.rfind("nbfile=", 0) == 0) { ifstream f(s.c_str() + 7); for (int i = 0; i < N; i++) f >> NBLO[i]; for (int i = 0; i < N; i++) f >> NBHI[i]; HAVE_NB = (bool)f; if (!HAVE_NB) { fprintf(stderr, "bad nbfile\n"); return 1; } }
      else if (s.rfind("front=", 0) == 0) FRONTF = s.substr(6);
      else if (s.rfind("nfcut=", 0) == 0) { NFCUT.clear(); stringstream ss(s.substr(6)); string tk; while (getline(ss, tk, ',')) NFCUT.push_back(atof(tk.c_str())); }
      else if (s.rfind("dump=", 0) == 0) DUMPF = fopen(s.c_str() + 5, "w");
      else if (s.rfind("rmaxw=", 0) == 0) RMAXW = atof(s.c_str() + 6);
      else if (s.rfind("rit=", 0) == 0) RL_MAXIT = atoi(s.c_str() + 4);
      else if (s == "nostress") OPT_STRESS = false;
      else if (s == "wide") mode = 0;
      else { fprintf(stderr, "unknown option %s\n", s.c_str()); return 1; }
    }
    if (NBSWAP && HAVE_NB) {   // swap image: facility b = sT(a) gets NB(a) with x and y exchanged
      for (int b = 0; b < P; b++) { int a = 3 * (b % 3) + b / 3;
        NB2LO[2 * b] = NBLO[2 * a + 1]; NB2HI[2 * b] = NBHI[2 * a + 1]; NB2LO[2 * b + 1] = NBLO[2 * a]; NB2HI[2 * b + 1] = NBHI[2 * a]; }
    }
    long pre = 0; vector<pair<Vec, Vec>> level;
    if (cmd == "run" && !FRONTF.empty()) {
      string tr; level = frontier(depth, pre, &tr);
      Vec rlo, rhi; root_box(rlo, rhi);
      FILE* ff = fopen(FRONTF.c_str(), "w");
      fprintf(ff, "ROOT"); for (int i = 0; i < N; i++) fprintf(ff, " %.17g", rlo[i]); for (int i = 0; i < N; i++) fprintf(ff, " %.17g", rhi[i]); fprintf(ff, "\n");
      fprintf(ff, "TRACE%s\n", tr.c_str());
      for (auto& bx : level) { fprintf(ff, "BOX"); for (int i = 0; i < N; i++) fprintf(ff, " %.17g", bx.first[i]); for (int i = 0; i < N; i++) fprintf(ff, " %.17g", bx.second[i]); fprintf(ff, "\n"); }
      fclose(ff);
    }
    else if (cmd == "run") level = frontier(depth, pre);
    else {
      ifstream f(argv[4]); string line;
      while (getline(f, line)) { istringstream is(line); Vec a, b; bool ok = true; for (int i = 0; i < N && ok; i++) ok = (bool)(is >> a[i]); for (int i = 0; i < N && ok; i++) ok = (bool)(is >> b[i]); if (ok) level.push_back({a, b}); }
    }
    printf("T=%.17g frontier %zu boxes after %ld pre-nodes; wfrac %g lag %d stress %d smax %g\n", T2, level.size(), pre, WFRAC, OPT_LAG, OPT_STRESS, SMAX);
    fflush(stdout);
    if (maxsub > 0 && (int)level.size() > maxsub) level.resize(maxsub);
    run_many(level, nth, cap, tlim, mode, out, pre);
    return 0;
  }
  fprintf(stderr, "unknown command\n"); return 1;
}
