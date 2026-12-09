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

