/*
 * Target 1.2b verification kernel.
 * ================================
 *
 * (1) diagonal prediction and the strictly off-diagonal exponential sum
 *
 *     N_q       = #{ m <= lim : 6|(m+1), q | m-s_2, q | m-s_3 }
 *     N_q_diag  = (1/q) * #{ m <= lim : 6|(m+1), q | (s_3 - s_2) }
 *     max_offdiag(q) = max |S(h1,h2)| / lim over 1 <= h1,h2 <= q-1 with h1+h2 != 0 (mod q)
 *
 *   The bound needs care: h1+h2 == 0 (mod q) with h1,h2 in [1,q-1] means h2 = q-h1,
 *   so the off-diagonal window is everything except those q-1 pairs.
 *
 * (2) the S_2 = {3,5} convergence series
 *
 *     for X in the checkpoint list, over 15 | (m+1):
 *         count(X) = #{ m <= X : v_3(m!) even and v_5(m!) even }
 *         err(X)   = count(X)/class(X) - 1/4
 *
 *   On m = 15k-1 both valuations reduce by the same recursion used before:
 *       v_p((pK-1)!) = (K-1) + v_p((K-1)!)
 *   with K = (15/p)k, so no factoring is needed at all -- just a floor-sum on numbers
 *   below X/15.
 */
#include <stdint.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>

#ifdef _OPENMP
#include <omp.h>
#endif

#ifdef _WIN32
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

#ifndef M_PI
#define M_PI 3.14159265358979323846264338327950288
#endif

/* ------------------------------------------------------------------ (1) */

/*
 * out layout (double[24]):
 *   0  class_count
 *   1  N_q                 both conditions
 *   2  diag_count          #{ q | (s3 - s2) }
 *   3  N_q_diag            diag_count / q
 *   4  rel_err             (N_q - N_q_diag) / N_q_diag
 *   5  ratio_q             (N_q / (lim/6)) * q^2
 *   6  max_offdiag         max |S|/lim over h1+h2 != 0
 *   7  argmax h1
 *   8  argmax h2
 *   9  max_offdiag_class   same restricted to 6|(m+1), normalised by class_count
 *  10  argmax h1 (class)
 *  11  argmax h2 (class)
 *  12  max_alldiag         max |S|/lim over h1+h2 == 0, for comparison
 *  13  argmax h1 (alldiag)
 *  14  argmax h2 (alldiag)
 *  15  offdiag_count       number of (h1,h2) pairs actually scanned
 */
EXPORT int32_t tv_offdiag(uint64_t lim, uint32_t q, double *out) {
    if (lim < 1 || q < 2 || !out) return -1;
    memset(out, 0, 24 * sizeof(double));

    size_t q3 = (size_t)q * q * q;
    uint32_t *cnt = (uint32_t *)calloc(q3, sizeof(uint32_t));
    uint32_t *cnt_c = (uint32_t *)calloc(q3, sizeof(uint32_t));
    if (!cnt || !cnt_c) { free(cnt); free(cnt_c); return -2; }

    for (uint64_t m = 1; m <= lim; m++) {
        uint64_t t = m, s2 = 0;
        while (t) { s2 += t & 1u; t >>= 1; }
        t = m;
        uint64_t s3 = 0;
        while (t) { s3 += t % 3u; t /= 3u; }

        size_t idx = ((size_t)(m % q) * q + (size_t)(s2 % q)) * q + (size_t)(s3 % q);
        cnt[idx]++;

        if (m % 6 == 5) {
            cnt_c[idx]++;
            out[0] += 1.0;
            if ((m - s2) % q == 0 && (m - s3) % q == 0) out[1] += 1.0;
            /* s3 - s2 can be negative: the subtraction must be signed, otherwise
             * the uint64 underflow produces spurious multiples of q */
            if (((int64_t)s3 - (int64_t)s2) % (int64_t)q == 0) out[2] += 1.0;
        }
    }

    out[3] = out[2] / (double)q;
    out[4] = (out[3] > 0.0) ? (out[1] - out[3]) / out[3] : 0.0;
    out[5] = (out[1] / (lim / 6.0)) * (double)q * (double)q;

    double *er = (double *)malloc((size_t)q * sizeof(double));
    double *ei = (double *)malloc((size_t)q * sizeof(double));
    double *fr = (double *)malloc((size_t)q * (size_t)q * sizeof(double));
    double *fi = (double *)malloc((size_t)q * (size_t)q * sizeof(double));
    if (!er || !ei || !fr || !fi) {
        free(cnt); free(cnt_c); free(er); free(ei); free(fr); free(fi);
        return -2;
    }
    for (uint32_t t = 0; t < q; t++) {
        double ang = 2.0 * M_PI * (double)t / (double)q;
        er[t] = cos(ang);
        ei[t] = sin(ang);
    }

    double best_off = -1.0, best_cls = -1.0, best_all = -1.0;
    uint32_t oh1 = 0, oh2 = 0, ch1 = 0, ch2 = 0, ah1 = 0, ah2 = 0;
    uint64_t pairs = 0;

    /* two passes over h1 to keep peak work at 2 q^4 without extra allocation */
    for (int pass = 0; pass < 2; pass++) {
        const uint32_t *tab = pass ? cnt_c : cnt;
        double norm = pass ? (out[0] > 0.0 ? out[0] : 1.0) : (double)lim;

        for (uint32_t h1 = 1; h1 < q; h1++) {
            for (uint32_t a = 0; a < q; a++) {
                for (uint32_t c = 0; c < q; c++) {
                    double sr = 0.0, si = 0.0;
                    for (uint32_t b = 0; b < q; b++) {
                        uint32_t w = tab[(size_t)(a * q + b) * q + c];
                        if (!w) continue;
                        uint32_t k = (uint32_t)(((uint64_t)(q - ((h1 * b) % q))) % q);
                        sr += (double)w * er[k];
                        si += (double)w * ei[k];
                    }
                    fr[(size_t)a * q + c] = sr;
                    fi[(size_t)a * q + c] = si;
                }
            }

            for (uint32_t h2 = 1; h2 < q; h2++) {
                uint32_t hm = (uint32_t)(((uint64_t)h1 + (uint64_t)h2) % q);
                double sr = 0.0, si = 0.0;
                for (uint32_t a = 0; a < q; a++) {
                    uint32_t ia = (uint32_t)(((uint64_t)hm * a) % q);
                    double ear = er[ia], eai = ei[ia];
                    for (uint32_t c = 0; c < q; c++) {
                        uint32_t ic = (uint32_t)(((uint64_t)(q - ((h2 * c) % q))) % q);
                        double xr = fr[(size_t)a * q + c], xi = fi[(size_t)a * q + c];
                        double pr = xr * ear - xi * eai;
                        double pi = xr * eai + xi * ear;
                        sr += pr * er[ic] - pi * ei[ic];
                        si += pr * ei[ic] + pi * er[ic];
                    }
                }
                double mag = sqrt(sr * sr + si * si) / norm;
                bool is_diag = (hm == 0u);

                if (pass == 0) {
                    if (!is_diag) {
                        pairs++;
                        if (mag > best_off) { best_off = mag; oh1 = h1; oh2 = h2; }
                    } else {
                        if (mag > best_all) { best_all = mag; ah1 = h1; ah2 = h2; }
                    }
                } else {
                    if (!is_diag && mag > best_cls) { best_cls = mag; ch1 = h1; ch2 = h2; }
                }
            }
        }
    }

    out[6]  = best_off;
    out[7]  = (double)oh1;
    out[8]  = (double)oh2;
    out[9]  = best_cls;
    out[10] = (double)ch1;
    out[11] = (double)ch2;
    out[12] = best_all;
    out[13] = (double)ah1;
    out[14] = (double)ah2;
    out[15] = (double)pairs;

    free(cnt); free(cnt_c); free(er); free(ei); free(fr); free(fi);
    return 0;
}

/* ------------------------------------------------------------------ (2) */

#define TV_CHECKPOINTS 5

typedef struct {
    uint64_t X;              /* checkpoint */
    uint64_t class_count;    /* #{ m <= X : 15 | (m+1) } */
    uint64_t both_even;      /* #{ ... : v_3 and v_5 both even } */
} TvSeries;

/*
 * tv_series
 * ----------
 *   x_max   : last checkpoint (the list is fixed inside)
 *   out     : caller array of TV_CHECKPOINTS TvSeries
 *   n_out   : number returned (TV_CHECKPOINTS)
 */
EXPORT int32_t tv_series(uint64_t x_max, TvSeries *out, int32_t *n_out) {
    static const uint64_t CPS[TV_CHECKPOINTS] = {
        100000ull, 1000000ull, 10000000ull, 100000000ull, 1000000000ull
    };
    if (!out || !n_out) return -1;
    if (x_max < 1) return -1;

    for (int i = 0; i < TV_CHECKPOINTS; i++) {
        out[i].X = CPS[i];
        out[i].class_count = 0;
        out[i].both_even = 0;
    }

    /* m = 15k - 1 <= x_max  =>  k <= (x_max+1)/15 */
    uint64_t kmax = (x_max + 1) / 15;

    uint64_t ccls[TV_CHECKPOINTS];
    uint64_t cboth[TV_CHECKPOINTS];
    memset(ccls, 0, sizeof(ccls));
    memset(cboth, 0, sizeof(cboth));

    #pragma omp parallel
    {
        uint64_t lcls[TV_CHECKPOINTS];
        uint64_t lboth[TV_CHECKPOINTS];
        memset(lcls, 0, sizeof(lcls));
        memset(lboth, 0, sizeof(lboth));

        #pragma omp for schedule(static)
        for (int64_t kk = 1; kk <= (int64_t)kmax; kk++) {
            uint64_t k = (uint64_t)kk;
            /* m = 15k - 1;  m = 3*(5k) - 1 = 5*(3k) - 1 */
            uint64_t k3 = 5ull * k;      /* m = 3*k3 - 1 */
            uint64_t k5 = 3ull * k;      /* m = 5*k5 - 1 */

            /* v_3(m!) = (k3-1) + v_3((k3-1)!) */
            uint64_t n3 = k3 - 1, s3 = 0, t = n3;
            while (t) { s3 += t / 3ull; t /= 3ull; }
            uint64_t v3 = n3 + s3;

            uint64_t n5 = k5 - 1, s5 = 0;
            t = n5;
            while (t) { s5 += t / 5ull; t /= 5ull; }
            uint64_t v5 = n5 + s5;

            bool both = ((v3 & 1ull) == 0) && ((v5 & 1ull) == 0);

            uint64_t m = 15ull * k - 1;
            /* cumulative: every checkpoint with X >= m covers this element.
             * (Taking only the first such checkpoint would make each slot a bucket
             * instead of a prefix count, which silently undercounts.) */
            for (int i = 0; i < TV_CHECKPOINTS; i++) {
                if (m <= CPS[i]) {
                    lcls[i]++;
                    if (both) lboth[i]++;
                }
            }
        }

        #pragma omp critical
        {
            for (int i = 0; i < TV_CHECKPOINTS; i++) {
                ccls[i] += lcls[i];
                cboth[i] += lboth[i];
            }
        }
    }

    for (int i = 0; i < TV_CHECKPOINTS; i++) {
        out[i].class_count = ccls[i];
        out[i].both_even = cboth[i];
    }
    *n_out = TV_CHECKPOINTS;
    return 0;
}
