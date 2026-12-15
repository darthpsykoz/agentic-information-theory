/* Exact dynamic programme for the three-point chain cost (label told to the second controller only).

   minimise over integers j_p in [-J_p, J_p], p = 0..P-1:
        sum_p c_p j_p^2  +  sum_{n=0}^{P-3} mu_n * Tab(D0 + j_{n+1} - j_n, D0 + j_{n+2} - j_{n+1}),
   where Tab(d1, d2) = T[d1+G][d2+G] if |d1| <= G and |d2| <= G, and 0 otherwise (a valid lower bound of the error).
   All inputs are non-negative lower bounds, so the result is a lower bound of the true grid minimum up to the
   floating-point rounding of a sum of fewer than 100 non-negative terms (relative error far below 1e-12).

   usage: dp3 table.bin cells.bin out.txt
   table.bin: (2G+1)^2 doubles.   cells.bin: int32 ncells, P, D0, G; then per cell P doubles c, P-2 doubles mu, P int32 J. */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <float.h>

static void die(const char *m) { fprintf(stderr, "%s\n", m); exit(1); }

int main(int argc, char **argv) {
    if (argc != 4) die("usage: dp3 table.bin cells.bin out.txt");
    FILE *fc = fopen(argv[2], "rb"); if (!fc) die("cannot open cells");
    int32_t hdr[4]; if (fread(hdr, 4, 4, fc) != 4) die("bad header");
    int ncells = hdr[0], P = hdr[1], D0 = hdr[2], G = hdr[3], W = 2*G + 1;
    double *T = malloc(sizeof(double)*(size_t)W*W);
    FILE *ft = fopen(argv[1], "rb"); if (!ft || fread(T, sizeof(double), (size_t)W*W, ft) != (size_t)W*W) die("bad table"); fclose(ft);
    FILE *fo = fopen(argv[3], "w");
    double *c = malloc(sizeof(double)*P), *mu = malloc(sizeof(double)*P);
    int32_t *J = malloc(4*P); int *K = malloc(sizeof(int)*P), *path = malloc(sizeof(int)*P);
    double **C = malloc(sizeof(double*)*P);
    for (int cell = 0; cell < ncells; cell++) {
        if (fread(c, 8, P, fc) != (size_t)P || fread(mu, 8, P-2, fc) != (size_t)(P-2) || fread(J, 4, P, fc) != (size_t)P) die("bad cell");
        for (int p = 0; p < P; p++) K[p] = 2*J[p] + 1;
        for (int p = 0; p <= P-2; p++) C[p] = malloc(sizeof(double)*(size_t)K[p]*K[p+1]);
        for (int a = 0; a < K[P-2]; a++) for (int b = 0; b < K[P-1]; b++) {
            double ja = a - J[P-2], jb = b - J[P-1];
            C[P-2][(size_t)a*K[P-1] + b] = c[P-2]*ja*ja + c[P-1]*jb*jb;
        }
        for (int p = P-3; p >= 0; p--) {
            int Ka = K[p+1], Kb = K[p+2], Jb = J[p+2];
            for (int a = 0; a < Ka; a++) {
                int ja = a - J[p+1];
                const double *cb = C[p+1] + (size_t)a*Kb;
                int blo = ja - D0 - G; if (blo < -Jb) blo = -Jb;
                int bhi = ja - D0 + G; if (bhi > Jb) bhi = Jb;
                double minall = DBL_MAX, minfar = DBL_MAX;
                for (int b = 0; b < Kb; b++) {
                    int jb = b - Jb; double v = cb[b];
                    if (v < minall) minall = v;
                    if ((jb < blo || jb > bhi) && v < minfar) minfar = v;
                }
                const double *cbp = cb + Jb + blo; int nb = bhi - blo + 1, k0 = D0 + blo - ja + G; double m = mu[p];
                for (int i = 0; i < K[p]; i++) {
                    int ji = i - J[p], d1 = D0 + ja - ji; double best;
                    if (d1 < -G || d1 > G) best = minall;
                    else {
                        const double *row = T + (size_t)(d1 + G)*W + k0;
                        best = minfar;
                        for (int k = 0; k < nb; k++) { double v = m*row[k] + cbp[k]; if (v < best) best = v; }
                    }
                    C[p][(size_t)i*Ka + a] = c[p]*(double)ji*(double)ji + best;
                }
            }
        }
        /* minimum and one minimising path */
        double best = DBL_MAX; int bi = 0, ba = 0;
        for (int i = 0; i < K[0]; i++) for (int a = 0; a < K[1]; a++) { double v = C[0][(size_t)i*K[1] + a]; if (v < best) { best = v; bi = i; ba = a; } }
        path[0] = bi - J[0]; path[1] = ba - J[1]; int far = 0;
        for (int p = 0; p <= P-3; p++) {
            int ji = path[p], ja = path[p+1], d1 = D0 + ja - ji, Jb = J[p+2], Kb = K[p+2];
            const double *cb = C[p+1] + (size_t)(ja + J[p+1])*Kb; double bv = DBL_MAX; int bb = 0, bfar = 0;
            for (int b = 0; b < Kb; b++) {
                int d2 = D0 + (b - Jb) - ja; int isfar = (d1 < -G || d1 > G || d2 < -G || d2 > G);
                double v = (isfar ? 0.0 : mu[p]*T[(size_t)(d1 + G)*W + d2 + G]) + cb[b];
                if (v < bv) { bv = v; bb = b; bfar = isfar; }
            }
            path[p+2] = bb - Jb; far |= bfar;
        }
        fprintf(fo, "%d %.17g %d", cell, best, far);
        for (int p = 0; p < P; p++) fprintf(fo, " %d", path[p]);
        fprintf(fo, "\n"); fflush(fo);
        for (int p = 0; p <= P-2; p++) free(C[p]);
    }
    fclose(fo); fclose(fc);
    return 0;
}
