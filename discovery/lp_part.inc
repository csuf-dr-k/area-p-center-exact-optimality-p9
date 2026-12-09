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

