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
