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

