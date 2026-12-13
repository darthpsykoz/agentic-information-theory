/* Tabu search on the sparse model of the (89,23) class (see sparse_model.py):
 * s in {+-1}^89 with sum s = sigma fixed, R_i = sum_j t[(i+j)%89] s_j,
 * cost = sum_i dist(R_i, [lo, hi])^2.  Cost 0 <=> target nonlinearity reached:
 *   sigma = +1, [lo,hi] = [-7,7]  : nl 996 (case u0; known to exist)
 *   sigma = -1, [lo,hi] = [-7,5]  : nl >= 997 (case u2)
 *   sigma = -1, [lo,hi] = [-7,7]  : nl >= 995 (case u2)
 * Moves: swap one +1 with one -1 (keeps sigma).  Best non-tabu swap each
 * iteration (aspiration if it beats the best cost of the run).
 * usage: ./tabu t_file sigma lo hi restarts iters tenure seed
 * t_file: 89 integers (t_0..t_88) written by sparse_model-compatible code.
 * build: cc -O2 -o tabu tabu.c
 */
#include <stdio.h>
#include <stdlib.h>

#define N 89
static int t[N], s[N], R[N];
static unsigned long long st;
static unsigned long long rnd(void) { st ^= st << 13; st ^= st >> 7; st ^= st << 17; return st; }
static int lo, hi;
static int pen(int x) { int d = x < lo ? lo - x : (x > hi ? x - hi : 0); return d * d; }

int main(int argc, char **argv) {
    if (argc < 9) { fprintf(stderr, "usage\n"); return 1; }
    FILE *fh = fopen(argv[1], "r");
    for (int i = 0; i < N; i++) if (fscanf(fh, "%d", &t[i]) != 1) return 1;
    fclose(fh);
    int sigma = atoi(argv[2]); lo = atoi(argv[3]); hi = atoi(argv[4]);
    long restarts = atol(argv[5]), iters = atol(argv[6]); int tenure = atoi(argv[7]);
    st = strtoull(argv[8], 0, 10) * 0x9E3779B97F4A7C15ULL + 1;
    int nplus = (N + sigma) / 2;
    long tabu_until[N];
    int bestcost_global = 1 << 30; long solutions = 0;
    for (long rs = 0; rs < restarts; rs++) {
        /* random s with exactly nplus entries +1 */
        for (int j = 0; j < N; j++) s[j] = -1;
        for (int c = 0; c < nplus;) { int j = rnd() % N; if (s[j] < 0) { s[j] = 1; c++; } }
        for (int j = 0; j < N; j++) tabu_until[j] = 0;
        int cost = 0;
        for (int i = 0; i < N; i++) { int x = 0; for (int j = 0; j < N; j++) x += t[(i + j) % N] * s[j]; R[i] = x; cost += pen(x); }
        int runbest = cost;
        for (long it = 1; it <= iters && cost > 0; it++) {
            int bp = -1, bq = -1, bd = 1 << 30;
            for (int p = 0; p < N; p++) if (s[p] > 0)
                for (int q = 0; q < N; q++) if (s[q] < 0) {
                    /* flip p: +1 -> -1 (R_i -= 2 t[i+p]); flip q: -1 -> +1 (R_i += 2 t[i+q]) */
                    int d = 0;
                    for (int i = 0; i < N; i++) {
                        int tp = t[(i + p) % N], tq = t[(i + q) % N];
                        if (tp == 0 && tq == 0) continue;
                        int nr = R[i] - 2 * tp + 2 * tq;
                        d += pen(nr) - pen(R[i]);
                    }
                    int is_tabu = tabu_until[p] > it || tabu_until[q] > it;
                    if ((!is_tabu || cost + d < runbest) && (d < bd || (d == bd && (rnd() & 1)))) { bd = d; bp = p; bq = q; }
                }
            if (bp < 0) break;
            for (int i = 0; i < N; i++) R[i] += -2 * t[(i + bp) % N] + 2 * t[(i + bq) % N];
            s[bp] = -1; s[bq] = 1; cost += bd;
            tabu_until[bp] = it + tenure + rnd() % 5; tabu_until[bq] = it + tenure + rnd() % 5;
            if (cost < runbest) runbest = cost;
        }
        if (runbest < bestcost_global) bestcost_global = runbest;
        if (cost == 0) {
            solutions++;
            printf("restart %ld: SOLUTION s =", rs);
            for (int j = 0; j < N; j++) printf("%c", s[j] > 0 ? '0' : '1');
            printf("\n"); fflush(stdout);
        }
    }
    printf("sigma=%d window=[%d,%d] restarts=%ld iters=%ld tenure=%d: solutions=%ld, best cost=%d\n",
           sigma, lo, hi, restarts, iters, tenure, solutions, bestcost_global);
    return 0;
}
