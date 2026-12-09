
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
