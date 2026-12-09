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
