#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <math.h>
#include <string.h>

/*
 * Pure 64-bit integer DFS branch-and-bound verifier (zero floating-point trust)
 * for strong unextendibility of the Best-Kharaghani dimension-10 quaternary MUB
 * triple (I_10, H/sqrt(10), K/sqrt(10)).
 *
 * Units:
 *   - Cosine table entries w_re, w_im scaled by D = 10^5 (exact integer rounding, |err| <= 1).
 *   - sin2_int[lv] >= ceil(10^14 * sin^2(pi / 2^lv)) (exact rational upper bound).
 *   - R_target_1e7 = round(10^7 * R_target), e.g., 9000000 for R_target = 0.90 (delta_flat = 0.09).
 *   - Every integer square root t = isqrt(r) is certified by t*t <= r < (t+1)*(t+1).
 */

#define N 10
#define M_GRID 1024
#define MAX_LV 9
#define SQRT10_INT 316228LL
#define ERR_MARGIN 13LL

static const int H_pow[N][N] = {
    {0,0,0,0,0,0,0,0,0,0},
    {0,0,2,2,2,1,3,0,2,0},
    {0,2,0,2,2,3,2,1,0,0},
    {0,2,2,0,2,3,0,0,1,2},
    {0,2,2,2,0,1,0,2,0,3},
    {0,3,1,1,3,2,1,3,3,1},
    {0,1,2,0,0,3,2,2,2,0},
    {0,0,3,0,2,1,2,2,0,2},
    {0,2,0,3,0,1,2,0,2,2},
    {0,0,0,2,1,3,0,2,2,2}
};

static const int K_pow[N][N] = {
    {3,2,2,0,0,0,0,3,1,0},
    {3,0,0,0,1,2,3,0,1,3},
    {0,3,1,3,0,2,0,1,0,1},
    {0,1,3,0,3,3,2,0,0,1},
    {1,0,2,1,3,1,0,0,0,3},
    {1,0,1,3,0,0,2,0,2,0},
    {0,1,0,0,0,1,1,2,3,3},
    {2,3,0,0,2,0,1,1,0,0},
    {0,0,3,2,1,0,3,2,0,0},
    {2,0,0,1,0,3,0,3,3,1}
};

static int64_t w_re[MAX_LV + 1][M_GRID];
static int64_t w_im[MAX_LV + 1][M_GRID];
static int64_t sin2_int[MAX_LV + 1]; /* exact int64 upper bound on 10^14 * sin^2(pi / 2^lv) */

static int64_t R_target_1e7;
static uint64_t nodes_visited = 0;
static int max_lv_reached = 3;

static inline int64_t isqrt_verified(int64_t r) {
    int64_t t = (int64_t)sqrt((double)r);
    while ((t + 1) * (t + 1) <= r) t++;
    while (t * t > r) t--;
    if (!(t * t <= r && r < (t + 1) * (t + 1))) {
        fprintf(stderr, "FATAL: isqrt verification failed for %lld\n", (long long)r);
        exit(2);
    }
    return t;
}

static inline void mul_i_pow(int p, int64_t re, int64_t im, int64_t *ore, int64_t *oim) {
    switch (p) {
        case 0: *ore = re;  *oim = im;  break;
        case 1: *ore = -im; *oim = re;  break;
        case 2: *ore = -re; *oim = -im; break;
        case 3: *ore = im;  *oim = -re; break;
    }
}

static inline int64_t eval_res2_lo(const int64_t s_re[N], const int64_t s_im[N]) {
    int64_t sum = 0;
    for (int i = 0; i < N; i++) {
        int64_t r = s_re[i] * s_re[i] + s_im[i] * s_im[i];
        int64_t t = isqrt_verified(r);
        int64_t d = llabs(t - SQRT10_INT) - ERR_MARGIN;
        if (d > 0) sum += d * d;
    }
    return sum;
}

static void dfs(int centers[N], int levels[N],
                const int64_t sh_re[N], const int64_t sh_im[N],
                const int64_t sk_re[N], const int64_t sk_im[N],
                int64_t sum_sin2_1e14) {
    nodes_visited++;
    /* Exact int64 upper bound on rho = sqrt(10 * sum_sin2) in units of 10^7:
       since 10 * sum_sin2_1e14 >= 10^14 * (10 * sum_sin2), ceil(sqrt(...)) <= isqrt(10*sum_sin2_1e14) + 1 */
    int64_t rho_1e7 = isqrt_verified(10LL * sum_sin2_1e14) + 1LL;
    /* Upper bound on (R_target + rho) in units of 10^5: ceil((R_target_1e7 + rho_1e7) / 100) */
    int64_t bound_1e5 = (R_target_1e7 + rho_1e7 + 99LL) / 100LL;
    int64_t thresh = bound_1e5 * bound_1e5;

    int64_t rH = eval_res2_lo(sh_re, sh_im);
    if (rH > thresh) return;
    int64_t rK = eval_res2_lo(sk_re, sk_im);
    if (rK > thresh) return;

    int j_split = 0;
    for (int j = 1; j < N; j++) {
        if (levels[j] < levels[j_split]) j_split = j;
    }
    if (levels[j_split] >= MAX_LV) {
        fprintf(stderr, "UNRESOLVED BOX at R_1e7=%lld: centers=", (long long)R_target_1e7);
        for (int j = 0; j < N; j++) fprintf(stderr, "%d ", centers[j]);
        fprintf(stderr, "\n");
        exit(1);
    }

    int old_k = centers[j_split];
    int old_l = levels[j_split];
    int new_l = old_l + 1;
    if (new_l > max_lv_reached) max_lv_reached = new_l;
    int shift = M_GRID >> (new_l + 1);
    if (shift < 1) {
        fprintf(stderr, "FATAL: shift < 1 at new_l=%d\n", new_l);
        exit(3);
    }
    int64_t old_re = w_re[old_l][old_k];
    int64_t old_im = w_im[old_l][old_k];
    int64_t new_sum_sin2 = sum_sin2_1e14 - sin2_int[old_l] + sin2_int[new_l];

    levels[j_split] = new_l;
    for (int sgn = -1; sgn <= 1; sgn += 2) {
        int new_k = (old_k + sgn * shift) & (M_GRID - 1);
        centers[j_split] = new_k;
        int64_t dre = w_re[new_l][new_k] - old_re;
        int64_t dim = w_im[new_l][new_k] - old_im;

        int64_t nsh_re[N], nsh_im[N], nsk_re[N], nsk_im[N];
        for (int i = 0; i < N; i++) {
            int64_t tre, tim;
            mul_i_pow(H_pow[i][j_split], dre, dim, &tre, &tim);
            nsh_re[i] = sh_re[i] + tre;
            nsh_im[i] = sh_im[i] + tim;
            mul_i_pow(K_pow[i][j_split], dre, dim, &tre, &tim);
            nsk_re[i] = sk_re[i] + tre;
            nsk_im[i] = sk_im[i] + tim;
        }
        dfs(centers, levels, nsh_re, nsh_im, nsk_re, nsk_im, new_sum_sin2);
    }
    centers[j_split] = old_k;
    levels[j_split] = old_l;
}

int main(void) {
    long long r_in;
    if (scanf("%lld", &r_in) != 1) return 2;
    R_target_1e7 = (int64_t)r_in;
    for (int lv = 3; lv <= MAX_LV; lv++) {
        long long s2;
        if (scanf("%lld", &s2) != 1) return 2;
        sin2_int[lv] = (int64_t)s2;
        for (int k = 0; k < M_GRID; k++) {
            long long re, im;
            if (scanf("%lld %lld", &re, &im) != 2) return 2;
            w_re[lv][k] = (int64_t)re;
            w_im[lv][k] = (int64_t)im;
        }
    }
    int num_seeds;
    if (scanf("%d", &num_seeds) != 1) return 2;
    int64_t init_sum_sin2 = 10LL * sin2_int[3];

    for (int s = 0; s < num_seeds; s++) {
        int centers[N], levels[N];
        for (int j = 0; j < N; j++) {
            int g;
            if (scanf("%d", &g) != 1) return 2;
            centers[j] = g * (M_GRID / 8);
            levels[j] = 3;
        }
        int64_t sh_re[N] = {0}, sh_im[N] = {0}, sk_re[N] = {0}, sk_im[N] = {0};
        for (int i = 0; i < N; i++) {
            for (int j = 0; j < N; j++) {
                int64_t tre, tim;
                int ck = centers[j];
                mul_i_pow(H_pow[i][j], w_re[3][ck], w_im[3][ck], &tre, &tim);
                sh_re[i] += tre; sh_im[i] += tim;
                mul_i_pow(K_pow[i][j], w_re[3][ck], w_im[3][ck], &tre, &tim);
                sk_re[i] += tre; sk_im[i] += tim;
            }
        }
        dfs(centers, levels, sh_re, sh_im, sk_re, sk_im, init_sum_sin2);
    }
    printf("PASSED R_1e7=%lld (delta_flat > %.4f) | seeds=%d | dfs_nodes=%llu | max_lv=%d\n",
           (long long)R_target_1e7, (double)R_target_1e7 / 1e8,
           num_seeds, (unsigned long long)nodes_visited, max_lv_reached);
    return 0;
}
