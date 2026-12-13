/* Simulated annealing over sign vectors v in {+-1}^r minimising
 *   cost(v) = sum_i max(0, |(A v)_i| - T)^2
 * for an orbit Walsh matrix A (see mkmat.py).  max_i |(Av)_i| = max |W_f|,
 * so nl(f) = 1024 - max|W|/2.  Reports the best max|W| seen.
 *
 * usage: ./sa A_file T restarts steps_per_restart seed [w0]
 * (w0 = weight of the penalty on row 0, i.e. on W(0); default 1)
 * build: cc -O2 -o sa sa.c -lm
 */
#include <stdio.h>
#include <stdlib.h>
#include <math.h>

static int r;
static int *A;           /* r x r, row-major */
static unsigned long long rng_state;

static unsigned long long rnd(void) {
    rng_state ^= rng_state << 13; rng_state ^= rng_state >> 7; rng_state ^= rng_state << 17;
    return rng_state;
}
static double urand(void) { return (rnd() >> 11) * (1.0 / 9007199254740992.0); }

static long w0 = 1;
static long pen0(int w, int T) { int a = abs(w) - T; return a > 0 ? (long)a * a : 0; }
#define pen(w, T) (i == 0 ? w0 * pen0((w), (T)) : pen0((w), (T)))

int main(int argc, char **argv) {
    if (argc < 6) { fprintf(stderr, "usage\n"); return 1; }
    FILE *fh = fopen(argv[1], "r");
    int T = atoi(argv[2]);
    long restarts = atol(argv[3]), steps = atol(argv[4]);
    if (argc > 6) w0 = atol(argv[6]);
    rng_state = strtoull(argv[5], 0, 10) * 2654435761ULL + 88172645463325252ULL;
    if (fscanf(fh, "%d", &r) != 1) return 1;
    A = malloc(sizeof(int) * r * r);
    for (int i = 0; i < r * r; i++) if (fscanf(fh, "%d", &A[i]) != 1) return 1;
    fclose(fh);
    int *v = malloc(sizeof(int) * r), *W = malloc(sizeof(int) * r), *bestv = malloc(sizeof(int) * r);
    int global_best = 1 << 30;
    long hist[4096] = {0};
    for (long rs = 0; rs < restarts; rs++) {
        for (int j = 0; j < r; j++) v[j] = (rnd() & 1) ? 1 : -1;
        long cost = 0;
        for (int i = 0; i < r; i++) {
            int s = 0;
            for (int j = 0; j < r; j++) s += A[i * r + j] * v[j];
            W[i] = s; cost += pen(s, T);
        }
        double temp = 200.0;
        int run_best = 1 << 30;
        for (long st = 0; st < steps; st++) {
            int j = rnd() % r;
            long nc = 0;
            int dv = -2 * v[j];
            for (int i = 0; i < r; i++) nc += pen(W[i] + dv * A[i * r + j], T);
            long d = nc - cost;
            if (d <= 0 || urand() < exp(-d / temp)) {
                for (int i = 0; i < r; i++) W[i] += dv * A[i * r + j];
                v[j] = -v[j]; cost = nc;
                int m = 0;
                for (int i = 0; i < r; i++) if (abs(W[i]) > m) m = abs(W[i]);
                if (m < run_best) run_best = m;
                if (m < global_best) {
                    global_best = m;
                    for (int k = 0; k < r; k++) bestv[k] = v[k];
                    printf("restart %ld step %ld: max|W| = %d  (nl = %d)\n", rs, st, m, 1024 - m / 2);
                    fflush(stdout);
                }
            }
            temp *= 0.99995; if (temp < 0.3) temp = 200.0;
        }
        if (run_best < 4096) hist[run_best]++;
    }
    printf("histogram of per-restart best max|W|:\n");
    for (int m = 0; m < 4096; m++) if (hist[m]) printf("  %d: %ld\n", m, hist[m]);
    printf("best max|W| = %d, nl = %d\nbest v:", global_best, 1024 - global_best / 2);
    for (int k = 0; k < r; k++) printf(" %d", bestv[k] > 0 ? 0 : 1);
    printf("\n");
    return 0;
}
