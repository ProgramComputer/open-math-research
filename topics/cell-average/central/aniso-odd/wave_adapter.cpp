// Use the same wave evaluator as the isotropic verification.
#include "profiles.cpp"

extern "C" void sample(const double *table, int n, int m,
                       const double *a, const double *loga,
                       const double *nodes, const double *logs, double *result) {
    for (int i=0; i<n; ++i) {
        for (int j=0; j<m; ++j) {
            const auto p = wave(table, a[i]*nodes[j], loga[i]+logs[j]);
            double *out = result+i*m+j;
            const int d = n*m;
            out[0]=p.R; out[d]=p.I; out[2*d]=p.X; out[3*d]=p.Y;
        }
    }
}
