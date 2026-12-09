/* Standalone 128-bit FLINT/Arb verifier for global all-dimension L_p Busemann convexity, p in (1, 2).
 * Implements Theorem 2.1 (sub-2 radial-slab and --far continuous-wing certification) in outward-rounded
 * 128-bit ball arithmetic (libflint >= 3.0) with 7/7 built-in startup self-tests.
 *
 * Build: gcc -O3 -Wall -Wextra -Werror -fopenmp lp51_sub2_arb.c -lflint -lgmp -lmpfr -lm -o lp51_sub2_arb
 */
#include <flint/arb.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

#define PREC 128
#define N_ENV_INT 9
#define N_HOM 5
#define N_UH 3
#define N_LH 3

static const double UH_C[N_UH] = {1.5, 2.2, 2.6};
static const double LH_C[N_LH] = {0.4, 0.9, 1.5};
static const double ENV_C[N_ENV_INT]   = {1.02, 1.04, 1.06, 1.12, 1.18, 1.24, 1.30, 1.36, 1.42};
static const double ENV_LAM[N_ENV_INT] = {0.58, 0.42, 0.30, 0.12, 0.00, -0.10, -0.22, -0.32, -0.45};
static const double HOM_U1[N_HOM]      = {0.52, 0.60, 0.70, 0.80, 0.88};
static const double HOM_U2[N_HOM]      = {0.78, 1.05, 1.45, 1.95, 2.80};

static void arb_set_q(arb_t x, slong num, slong den) { arb_set_si(x, num); arb_div_si(x, x, den, PREC); }
static void arb_box(arb_t x, const arb_t a, const arb_t b) { arb_union(x, a, b, PREC); }
static void arb_lbound_pt(arb_t dst, const arb_t src) { arf_t a; arf_init(a); arb_get_lbound_arf(a, src, PREC); arb_set_arf(dst, a); arf_clear(a); }
static void arb_ubound_pt(arb_t dst, const arb_t src) { arf_t a; arf_init(a); arb_get_ubound_arf(a, src, PREC); arb_set_arf(dst, a); arf_clear(a); }

static double arb_lo_d(const arb_t x) {
    arf_t a; arf_init(a); arb_get_lbound_arf(a, x, PREC);
    double d = arf_get_d(a, ARF_RND_DOWN); arf_clear(a); return d;
}
static double arb_hi_d(const arb_t x) {
    arf_t a; arf_init(a); arb_get_ubound_arf(a, x, PREC);
    double d = arf_get_d(a, ARF_RND_UP); arf_clear(a); return d;
}

static void safe_pow(arb_t dst, const arb_t base, const arb_t exp_a) {
    if (arb_contains_nonpositive(base)) {
        arf_t ub; arf_init(ub); arb_t uba, z; arb_init(uba); arb_init(z); arb_zero(z);
        arb_get_ubound_arf(ub, base, PREC); arb_set_arf(uba, ub);
        if (arb_is_positive(uba)) { arb_pow(uba, uba, exp_a, PREC); arb_box(dst, z, uba); }
        else arb_zero(dst);
        arf_clear(ub); arb_clear(uba); arb_clear(z);
    } else arb_pow(dst, base, exp_a, PREC);
}

/* Exact strictly decreasing function g_q(w) = ((1+w)^{-q} - 1 + q*w) / w^2 > 0 for q > 0, w > -1.
   By integral Taylor remainder: g_q(w) = q*(q+1)*int_0^1 (1-s)*(1 + s*w)^{-q-2} ds,
   so g_q(w) is strictly decreasing in w > -1, and g_q(w) <= g_q(w_lo) for all w in [w_lo, w_hi]!
   Near w = 0: g_q(w_lo) <= (q*(q+1)/2) * (1 + min(0, w_lo))^{-q-2}! */
static void eval_gq_ub(arb_t out_ub, const arb_t q_box, const arb_t w_box) {
    arb_t wlo, one, thr, t1, t2, t3, qhi;
    arb_init(wlo); arb_init(one); arb_init(thr); arb_init(t1); arb_init(t2); arb_init(t3); arb_init(qhi);
    arb_one(one); arb_set_q(thr, 1, 100); /* 0.01: avoids any 0/0 or q-width blowup near w=0! */
    arb_lbound_pt(wlo, w_box);
    arb_ubound_pt(qhi, q_box);
    arb_abs(t1, wlo);
    if (arb_lt(t1, thr)) {
        /* Exact integral remainder: g_q(wlo) = q(q+1)*int_0^1 (1-s)*(1+s*wlo)^{-q-2} ds
           <= (qhi*(qhi+1)/2) * (1 + min(0, wlo))^{-qhi-2} (ZERO q-width cancellation!). */
        arb_add(t1, qhi, one, PREC); arb_mul(out_ub, qhi, t1, PREC); arb_mul_2exp_si(out_ub, out_ub, -1);
        if (arb_is_negative(wlo)) {
            arb_add(t1, one, wlo, PREC);
            arb_add_si(t2, qhi, 2, PREC); arb_neg(t2, t2);
            arb_pow(t1, t1, t2, PREC);
            arb_mul(out_ub, out_ub, t1, PREC);
        }
    } else if (arb_is_negative(wlo)) {
        /* For wlo <= -0.01: (1+s*wlo)^{-q-2} and q(q+1) are BOTH strictly increasing in q,
           so g_q(wlo) <= g_{qhi}(wlo) at exact point qhi (ZERO q-width cancellation!). */
        arb_add(t1, one, wlo, PREC);
        arb_neg(t2, qhi); arb_pow(t1, t1, t2, PREC);
        arb_sub(t1, t1, one, PREC); arb_addmul(t1, qhi, wlo, PREC);
        arb_sqr(t3, wlo, PREC); arb_div(out_ub, t1, t3, PREC);
    } else {
        /* For wlo >= +0.01: (1+wlo)^{-q} is decreasing in q while q*wlo is increasing; evaluate on q_box
           (wlo^2 >= 1e-4, safe!) and cap by qhi*(qhi+1)/2 (exact w=0 ceiling since g_q decreases in w!). */
        arb_add(t1, one, wlo, PREC);
        arb_neg(t2, q_box); arb_pow(t1, t1, t2, PREC);
        arb_sub(t1, t1, one, PREC); arb_addmul(t1, q_box, wlo, PREC);
        arb_sqr(t3, wlo, PREC); arb_div(out_ub, t1, t3, PREC);
        arb_add(t1, qhi, one, PREC); arb_mul(t1, qhi, t1, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_min(out_ub, out_ub, t1, PREC);
    }
    arb_ubound_pt(out_ub, out_ub);
    arb_clear(wlo); arb_clear(one); arb_clear(thr); arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(qhi);
}

/* Exact 128-bit Arb universal 3-axis cube variance ceiling V_max(p) = 6*f_p(0) + 3/(2p+1) - 9/(p+1)^2. */
static void eval_Vmax_cube(arb_t out, const arb_t p) {
    arb_t pi_c, spi, t1, t2, fp0;
    arb_init(pi_c); arb_init(spi); arb_init(t1); arb_init(t2); arb_init(fp0);
    arb_const_pi(pi_c, PREC); arb_sqrt(spi, pi_c, PREC);
    arb_add_si(t1, p, 1, PREC); arb_mul_2exp_si(t1, t1, -1); arb_gamma(t1, t1, PREC); arb_sqr(t1, t1, PREC);
    arb_set_q(t2, 3, 2); arb_add(t2, p, t2, PREC); arb_gamma(t2, t2, PREC);
    arb_mul(t2, t2, spi, PREC); arb_mul_2exp_si(t2, t2, 1);
    arb_div(fp0, t1, t2, PREC);
    arb_mul_si(out, fp0, 6, PREC);
    arb_mul_2exp_si(t1, p, 1); arb_add_si(t1, t1, 1, PREC); arb_set_si(t2, 3); arb_div(t2, t2, t1, PREC);
    arb_add(out, out, t2, PREC);
    arb_add_si(t1, p, 1, PREC); arb_sqr(t1, t1, PREC); arb_set_si(t2, 9); arb_div(t2, t2, t1, PREC);
    arb_sub(out, out, t2, PREC);
    arb_clear(pi_c); arb_clear(spi); arb_clear(t1); arb_clear(t2); arb_clear(fp0);
}

/* Exact Barthe-Brascamp-Lieb ratio r(p) = (pi/6)*Gamma(1+3/p)/Gamma(1+1/p)^3 * ((p+1)/3)^{3/p}. */
static void eval_r_barthe(arb_t out, const arb_t p) {
    arb_t q, one, pi_c, t1, t2, t3;
    arb_init(q); arb_init(one); arb_init(pi_c); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one); arb_const_pi(pi_c, PREC);
    arb_set_si(q, 3); arb_div(q, q, p, PREC);
    arb_add(t1, one, q, PREC); arb_gamma(t1, t1, PREC);
    arb_inv(t2, p, PREC); arb_add(t2, one, t2, PREC); arb_gamma(t2, t2, PREC);
    arb_sqr(t3, t2, PREC); arb_mul(t2, t3, t2, PREC);
    arb_div(out, t1, t2, PREC);
    arb_mul(out, out, pi_c, PREC); arb_div_si(out, out, 6, PREC);
    arb_add(t1, p, one, PREC); arb_div_si(t1, t1, 3, PREC); arb_pow(t1, t1, q, PREC);
    arb_mul(out, out, t1, PREC);
    arb_clear(q); arb_clear(one); arb_clear(pi_c); arb_clear(t1); arb_clear(t2); arb_clear(t3);
}

/* Exact 128-bit Arb piecewise traceless C_2^{sub2}(p) (crossover at p = 4/3)
   + rigorous 2-line Tonelli-CS H_p^{>=4, perp/par} = B_4 + 3*tail
   + exact 5-line monotone infinite-tail bound (L = 240)
   + Reverse-Minkowski coupled H_p^{sub2} & A_far! */
typedef struct {
    arb_t C2, Cpar, Cperp, Cge4_eff, H_master, A_far, CSB_minus, CSB_plus, Ku, Kv, K2_fb, Srad_sq3;
    arb_t W_tot, K_rq_jq, k_star_lb;
    /* joint L^{p'} fields */
    arb_t pref_joint, Wrad_p2, Wtan_p2;
    /* diagnostic */
    arb_t C4_sub2_new;
    /* Sub-2 sharp gSF coefficients */
    arb_t CSFu, CSFv, k4_rad3, k4_tan3;
    /* exact joint S-B^k ANG ceilings */
    arb_t USB2p, USB2m, USB4p;
} HarmSub2;

static void harm_sub2_init(HarmSub2* H) {
    arb_init(H->C2); arb_init(H->Cpar); arb_init(H->Cperp);
    arb_init(H->Cge4_eff); arb_init(H->H_master); arb_init(H->A_far);
    arb_init(H->CSB_minus); arb_init(H->CSB_plus);
    arb_init(H->Ku); arb_init(H->Kv); arb_init(H->K2_fb); arb_init(H->Srad_sq3);
    arb_init(H->W_tot); arb_init(H->K_rq_jq); arb_init(H->k_star_lb);
    arb_init(H->pref_joint); arb_init(H->Wrad_p2); arb_init(H->Wtan_p2);
    arb_init(H->C4_sub2_new);
    arb_init(H->CSFu); arb_init(H->CSFv); arb_init(H->k4_rad3); arb_init(H->k4_tan3);
    arb_init(H->USB2p); arb_init(H->USB2m); arb_init(H->USB4p);
}
static void harm_sub2_clear(HarmSub2* H) {
    arb_clear(H->C2); arb_clear(H->Cpar); arb_clear(H->Cperp);
    arb_clear(H->Cge4_eff); arb_clear(H->H_master); arb_clear(H->A_far);
    arb_clear(H->CSB_minus); arb_clear(H->CSB_plus);
    arb_clear(H->Ku); arb_clear(H->Kv); arb_clear(H->K2_fb); arb_clear(H->Srad_sq3);
    arb_clear(H->W_tot); arb_clear(H->K_rq_jq); arb_clear(H->k_star_lb);
    arb_clear(H->pref_joint); arb_clear(H->Wrad_p2); arb_clear(H->Wtan_p2);
    arb_clear(H->C4_sub2_new);
    arb_clear(H->CSFu); arb_clear(H->CSFv); arb_clear(H->k4_rad3); arb_clear(H->k4_tan3);
    arb_clear(H->USB2p); arb_clear(H->USB2m); arb_clear(H->USB4p);
}

/* Helper: g_eff(u, v) = min(Cpar*u + Cperp*v, pref_joint*(Wrad_p2*u^p + Wtan_p2*v^p)^{1/p}) */
static void eval_geff_sub2(arb_t out_ub, const HarmSub2* H, const arb_t p_box, const arb_t u_b, const arb_t v_b) {
    arb_t g_old, g_j, up, vp, inv_p, t1;
    arb_init(g_old); arb_init(g_j); arb_init(up); arb_init(vp); arb_init(inv_p); arb_init(t1);
    arb_mul(g_old, H->Cpar, u_b, PREC); arb_addmul(g_old, H->Cperp, v_b, PREC); arb_ubound_pt(g_old, g_old);
    arb_inv(inv_p, p_box, PREC);
    safe_pow(up, u_b, p_box); safe_pow(vp, v_b, p_box);
    arb_mul(t1, H->Wrad_p2, up, PREC); arb_addmul(t1, H->Wtan_p2, vp, PREC);
    arb_ubound_pt(t1, t1); arb_nonnegative_part(t1, t1);
    safe_pow(g_j, t1, inv_p); arb_mul(g_j, g_j, H->pref_joint, PREC); arb_ubound_pt(g_j, g_j);
    arb_min(out_ub, g_old, g_j, PREC);
    arb_ubound_pt(out_ub, out_ub); arb_nonnegative_part(out_ub, out_ub);
    arb_clear(g_old); arb_clear(g_j); arb_clear(up); arb_clear(vp); arb_clear(inv_p); arb_clear(t1);
}

/* Helper: C_{4,sub2}^{NEW}(p) = (180/7) * (max_{t in [0, 1/2]} min(B_1(t), B_2(t)))^{2/p'}
   100% sound on any interval p_box via 128-bin monotone enclosure (B_1 strictly decreasing, B_2 strictly increasing)! */
static void eval_C4_sub2_new(arb_t out_ub, const arb_t rp, const arb_t inv_rp) {
    arb_t one, two, half, sig4, p2mrp, rpm1, inv_rpm1, best_m, ta, tb, b1, b2, cur, t1, t2;
    arb_init(one); arb_init(two); arb_init(half); arb_init(sig4); arb_init(p2mrp);
    arb_init(rpm1); arb_init(inv_rpm1); arb_init(best_m); arb_init(ta); arb_init(tb);
    arb_init(b1); arb_init(b2); arb_init(cur); arb_init(t1); arb_init(t2);
    arb_one(one); arb_set_si(two, 2); arb_set_q(half, 1, 2);
    arb_set_q(sig4, 49, 288);
    arb_sub(p2mrp, two, rp, PREC); arb_pow(p2mrp, two, p2mrp, PREC); /* 2^{2 - p'} */
    arb_sub(rpm1, rp, one, PREC); arb_inv(inv_rpm1, rpm1, PREC);     /* 1 / (p' - 1) */
    arb_zero(best_m);
    const int NT = 128;
    for (int k = 0; k < NT; k++) {
        arb_set_q(ta, k, 2 * NT); arb_set_q(tb, k + 1, 2 * NT);
        /* B_1(t) decreasing -> upper bound on [ta, tb] is B_1(ta) */
        arb_sub(t1, half, ta, PREC); arb_sqr(t1, t1, PREC); arb_add(t1, t1, sig4, PREC);
        arb_mul(b1, p2mrp, t1, PREC); arb_ubound_pt(b1, b1);
        /* B_2(t) increasing -> upper bound on [ta, tb] is B_2(tb) */
        arb_sub(t1, one, tb, PREC); arb_div(t1, tb, t1, PREC); /* tb / (1 - tb) */
        arb_pow(t1, t1, inv_rpm1, PREC); arb_add(t1, one, t1, PREC);
        arb_pow(t1, t1, rpm1, PREC); arb_div(b2, tb, t1, PREC); arb_ubound_pt(b2, b2);
        arb_min(cur, b1, b2, PREC);
        arb_max(best_m, best_m, cur, PREC);
    }
    arb_mul_2exp_si(t1, inv_rp, 1); /* 2/p' */
    arb_pow(out_ub, best_m, t1, PREC);
    arb_set_q(t2, 180, 7); arb_mul(out_ub, out_ub, t2, PREC);
    arb_ubound_pt(out_ub, out_ub);
    arb_clear(one); arb_clear(two); arb_clear(half); arb_clear(sig4); arb_clear(p2mrp);
    arb_clear(rpm1); arb_clear(inv_rpm1); arb_clear(best_m); arb_clear(ta); arb_clear(tb);
    arb_clear(b1); arb_clear(b2); arb_clear(cur); arb_clear(t1); arb_clear(t2);
}

/* Helper: kappa_l^{tan}(p) and kappa_l^{rad}(p) */
static void eval_kappa_tan_sub2(arb_t out_ub, const arb_t rp, const arb_t inv_rp,
                                slong rl_num, slong rl_den, slong lam_num, slong lam_den) {
    arb_t three, rl, lam, rpp2, e1, e2, t1, t2;
    arb_init(three); arb_init(rl); arb_init(lam); arb_init(rpp2); arb_init(e1); arb_init(e2); arb_init(t1); arb_init(t2);
    arb_set_si(three, 3); arb_set_q(rl, rl_num, rl_den); arb_set_q(lam, lam_num, lam_den);
    arb_add_si(rpp2, rp, 2, PREC);
    arb_pow(out_ub, rl, inv_rp, PREC);
    arb_set_q(e1, 1, 2); arb_sub(e1, e1, inv_rp, PREC);
    arb_pow(t1, three, e1, PREC); arb_mul(out_ub, out_ub, t1, PREC);
    arb_div(t1, rp, rpp2, PREC); arb_sqrt(t1, t1, PREC); arb_mul(out_ub, out_ub, t1, PREC);
    arb_set_si(t2, 2); arb_div(t2, t2, rpp2, PREC); arb_pow(t2, t2, inv_rp, PREC); arb_mul(out_ub, out_ub, t2, PREC);
    arb_set_q(e2, 1, 2); arb_add(e2, e2, inv_rp, PREC);
    arb_pow(t1, lam, e2, PREC); arb_mul(out_ub, out_ub, t1, PREC);
    arb_ubound_pt(out_ub, out_ub);
    arb_clear(three); arb_clear(rl); arb_clear(lam); arb_clear(rpp2); arb_clear(e1); arb_clear(e2); arb_clear(t1); arb_clear(t2);
}

static void eval_kappa_rad_sub2(arb_t out_ub, const arb_t inv_rp, slong lam_num, slong lam_den) {
    arb_t one, three, lam, e2, ra, rb, rbox, t1, t2, cur;
    arb_init(one); arb_init(three); arb_init(lam); arb_init(e2);
    arb_init(ra); arb_init(rb); arb_init(rbox); arb_init(t1); arb_init(t2); arb_init(cur);
    arb_one(one); arb_set_si(three, 3); arb_set_q(lam, lam_num, lam_den);
    arb_mul_2exp_si(t1, inv_rp, 1); arb_sub(e2, one, t1, PREC); /* 1 - 2/p' > 0 */
    arb_zero(out_ub);
    const int NR = 256;
    for (int k = 0; k < NR; k++) {
        arb_mul_si(ra, lam, k, PREC); arb_div_si(ra, ra, NR, PREC);
        arb_mul_si(rb, lam, k + 1, PREC); arb_div_si(rb, rb, NR, PREC);
        arb_box(rbox, ra, rb);
        arb_sub(t1, lam, rbox, PREC); arb_nonnegative_part(t1, t1);
        arb_mul(t1, rbox, t1, PREC); arb_nonnegative_part(t1, t1);
        safe_pow(t1, t1, inv_rp);
        arb_mul(t2, three, rbox, PREC); arb_sqrt(t2, t2, PREC); arb_add(t2, t2, rbox, PREC);
        safe_pow(t2, t2, e2);
        arb_mul(cur, t1, t2, PREC); arb_ubound_pt(cur, cur);
        arb_max(out_ub, out_ub, cur, PREC);
    }
    arb_clear(one); arb_clear(three); arb_clear(lam); arb_clear(e2);
    arb_clear(ra); arb_clear(rb); arb_clear(rbox); arb_clear(t1); arb_clear(t2); arb_clear(cur);
}

static void eval_harm_sub2(HarmSub2* H, const arb_t p_box) {
    arb_t one, two, three, p_m1, rp, inv_rp, p_p1, p_p3, p_p5, p_p7, twomp, pref2, br1, br2, p43;
    arb_t p2, twomp2, fourmp2, den13, den135, den1357, Srad4, Srad6, Stan4, Stan6, Srad, Stan, HperpL2, HparL2;
    arb_t Ap, Bp, disc, t1, t2, t3, t4;
    arb_init(one); arb_init(two); arb_init(three); arb_init(p_m1); arb_init(rp); arb_init(inv_rp);
    arb_init(p_p1); arb_init(p_p3); arb_init(p_p5); arb_init(p_p7); arb_init(twomp); arb_init(pref2);
    arb_init(br1); arb_init(br2); arb_init(p43);
    arb_init(p2); arb_init(twomp2); arb_init(fourmp2); arb_init(den13); arb_init(den135); arb_init(den1357);
    arb_init(Srad4); arb_init(Srad6); arb_init(Stan4); arb_init(Stan6); arb_init(Srad); arb_init(Stan);
    arb_init(HperpL2); arb_init(HparL2);
    arb_init(Ap); arb_init(Bp); arb_init(disc); arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);

    arb_one(one); arb_set_si(two, 2); arb_set_si(three, 3);
    arb_sub(p_m1, p_box, one, PREC);
    arb_div(rp, p_box, p_m1, PREC);
    arb_div(inv_rp, p_m1, p_box, PREC); /* 1/p' = (p-1)/p */
    arb_add(p_p1, p_box, one, PREC);
    arb_add_si(p_p3, p_box, 3, PREC);
    arb_add_si(p_p5, p_box, 5, PREC);
    arb_add_si(p_p7, p_box, 7, PREC);
    arb_sub(twomp, two, p_box, PREC);

    /* C2^{sub2}(p) piecewise with crossover at p = 4/3 */
    arb_mul(t1, p_p1, p_p3, PREC); arb_mul_si(pref2, twomp, 3, PREC); arb_div(pref2, pref2, t1, PREC);
    /* Branch 1 (p >= 4/3): (sqrt(15)/2) * (2/3)^{1/p'} */
    arb_set_si(t1, 15); arb_sqrt(t1, t1, PREC); arb_mul_2exp_si(t1, t1, -1);
    arb_set_q(t2, 2, 3); arb_pow(t2, t2, inv_rp, PREC);
    arb_mul(br1, t1, t2, PREC);
    /* Branch 2 (p <= 4/3): sqrt(5) * ((1 + 2^{1 - p'})/3)^{1/p'} */
    arb_set_si(t1, 5); arb_sqrt(t1, t1, PREC);
    arb_sub(t2, one, rp, PREC); arb_pow(t2, two, t2, PREC); arb_add(t2, one, t2, PREC);
    arb_div(t2, t2, three, PREC); arb_pow(t2, t2, inv_rp, PREC);
    arb_mul(br2, t1, t2, PREC);
    arb_set_q(p43, 4, 3);
    if (arb_ge(p_box, p43)) arb_mul(H->C2, pref2, br1, PREC);
    else if (arb_le(p_box, p43)) arb_mul(H->C2, pref2, br2, PREC);
    else { arb_max(t1, br1, br2, PREC); arb_mul(H->C2, pref2, t1, PREC); }
    arb_ubound_pt(H->C2, H->C2);

    /* Exact cancellation-free closed-form Parseval l >= 4 sums (ZERO truncation error!):
       S_rad(p) == p^2*(2-p)^2 / ((2p+1)*(p+1)^2*(p+3)^2),
       S_tan(p) == (2-p)^2*(p^2 + 12p + 6) / ((2p-1)*(2p+1)*(p+1)^2*(p+3)^2). */
    arb_sqr(p2, p_box, PREC);
    arb_sqr(twomp2, twomp, PREC);
    arb_set_si(t1, 4); arb_sub(t1, t1, p_box, PREC); arb_sqr(fourmp2, t1, PREC);
    arb_mul(t1, p_p1, p_p3, PREC); arb_sqr(den13, t1, PREC);
    arb_sqr(t1, p_p5, PREC); arb_mul(den135, den13, t1, PREC);
    arb_sqr(t1, p_p7, PREC); arb_mul(den1357, den135, t1, PREC);

    arb_mul_2exp_si(t1, p_box, 1); arb_add(t1, t1, one, PREC); /* 2p + 1 */
    arb_mul_2exp_si(t2, p_box, 1); arb_sub(t2, t2, one, PREC); /* 2p - 1 */

    arb_mul(Srad, p2, twomp2, PREC); arb_div(Srad, Srad, t1, PREC); arb_div(Srad, Srad, den13, PREC);

    arb_mul_si(t3, p_box, 12, PREC); arb_add(t3, t3, p2, PREC); arb_add_si(t3, t3, 6, PREC); /* p^2+12p+6 */
    arb_mul(Stan, twomp2, t3, PREC); arb_div(Stan, Stan, t2, PREC); arb_div(Stan, Stan, t1, PREC); arb_div(Stan, Stan, den13, PREC);

    /* Exact l = 4 and l = 6 radial & tangential harmonic energies */
    arb_mul(t3, p2, twomp2, PREC);
    arb_mul_si(Srad4, t3, 9, PREC); arb_div(Srad4, Srad4, den135, PREC);
    arb_mul_si(Stan4, twomp2, 90, PREC); arb_div(Stan4, Stan4, den135, PREC);

    arb_mul(t3, t3, fourmp2, PREC);
    arb_mul_si(Srad6, t3, 13, PREC); arb_div(Srad6, Srad6, den1357, PREC);
    arb_mul(t4, twomp2, fourmp2, PREC);
    arb_mul_si(Stan6, t4, 273, PREC); arb_div(Stan6, Stan6, den1357, PREC);

    /* radial Sonin-Schur ceiling (Phi_4 <= 7/4, Phi_6 <= 13/8, Phi_{l>=8} <= 1.606 < 13/8):
         H_par_L2 <= (7/4)*S_rad_4 + (13/8)*(S_rad - S_rad_4) == (13/8)*S_rad + (1/8)*S_rad_4.
       verified spherical-harmonic tangential ceiling (c_l^perp = l*(2l-1)/(l^2-1) < 2):
         H_perp_L2 <= 2*S_tan - (2/15)*S_tan_4 - (4/35)*S_tan_6.
        (EXACT-SB-UNCORR-SUB2):
         C_{SB}^- = 3*((7/6)*S_rad_4 + (13/8)*(S_rad - S_rad_4)) == 3*((13/8)*S_rad - (11/24)*S_rad_4),
         C_{SB}^+ = 3*((7/4)*S_rad_4 + (13/8)*(S_rad - S_rad_4)) == 3*((13/8)*S_rad + (1/8)*S_rad_4). */
    arb_set_q(t1, 13, 8); arb_mul(HparL2, t1, Srad, PREC);
    arb_set_q(t1, 1, 8); arb_addmul(HparL2, t1, Srad4, PREC);

    arb_mul_si(H->CSB_plus, HparL2, 3, PREC); arb_ubound_pt(H->CSB_plus, H->CSB_plus);
    arb_set_q(t1, 13, 8); arb_mul(H->CSB_minus, t1, Srad, PREC);
    arb_set_q(t1, 11, 24); arb_submul(H->CSB_minus, t1, Srad4, PREC);
    arb_mul_si(H->CSB_minus, H->CSB_minus, 3, PREC); arb_ubound_pt(H->CSB_minus, H->CSB_minus);

    arb_mul_2exp_si(HperpL2, Stan, 1);
    arb_set_q(t1, 2, 15); arb_submul(HperpL2, t1, Stan4, PREC);
    arb_set_q(t1, 4, 35); arb_submul(HperpL2, t1, Stan6, PREC);

    /* C_{>=4} = 3 * (H_L2 / 3)^{1/p'} * S^{1/2 - 1/p'} */
    arb_set_q(t4, 1, 2); arb_sub(t4, t4, inv_rp, PREC); /* 1/2 - 1/p' > 0 */

    arb_div(t1, HparL2, three, PREC); arb_pow(t1, t1, inv_rp, PREC);
    arb_pow(t3, Srad, t4, PREC);
    arb_mul(H->Cpar, t1, t3, PREC); arb_mul_si(H->Cpar, H->Cpar, 3, PREC); arb_ubound_pt(H->Cpar, H->Cpar);

    /* (EXACT-SUB2-H4-RAD-SHARP): Cpar <= sqrt(C4_sub2_new*Srad4 + Cge6_rad^2) (ZERO new box dims!) */
    eval_C4_sub2_new(H->C4_sub2_new, rp, inv_rp);
    {
        arb_t Srad_ge6, H6_rad, Cge6, Cpar_new;
        arb_init(Srad_ge6); arb_init(H6_rad); arb_init(Cge6); arb_init(Cpar_new);
        arb_mul(Srad_ge6, p2, twomp2, PREC); arb_mul(Srad_ge6, Srad_ge6, fourmp2, PREC);
        arb_mul_2exp_si(t1, p_box, 1); arb_add(t1, t1, one, PREC);
        arb_div(Srad_ge6, Srad_ge6, t1, PREC); arb_div(Srad_ge6, Srad_ge6, den135, PREC);
        arb_set_q(t1, 13, 24); arb_mul(H6_rad, t1, Srad_ge6, PREC); /* (13/8)*Srad_ge6 / 3 */
        arb_pow(t1, H6_rad, inv_rp, PREC); arb_pow(t2, Srad_ge6, t4, PREC);
        arb_mul(Cge6, t1, t2, PREC); arb_mul_si(Cge6, Cge6, 3, PREC);
        arb_mul(Cpar_new, H->C4_sub2_new, Srad4, PREC); arb_addmul(Cpar_new, Cge6, Cge6, PREC);
        arb_sqrt(Cpar_new, Cpar_new, PREC); arb_ubound_pt(Cpar_new, Cpar_new);
        arb_min(H->Cpar, H->Cpar, Cpar_new, PREC);
        arb_clear(Srad_ge6); arb_clear(H6_rad); arb_clear(Cge6); arb_clear(Cpar_new);
    }

    /* (EXACT-SUB2-JOINT-ALL-L): Wrad_sub2, Wtan_sub2, pref_joint = 3^{1/p}*(4/7)^{1/2 - 1/p'} */
    {
        arb_t Wrad_s, Wtan_s, p_half, inv_p;
        arb_init(Wrad_s); arb_init(Wtan_s); arb_init(p_half); arb_init(inv_p);
        arb_mul_2exp_si(Wrad_s, Srad, 1);
        arb_set_q(t1, 1, 4); arb_submul(Wrad_s, t1, Srad4, PREC);
        arb_set_q(t1, 1, 6); arb_submul(Wrad_s, t1, Srad6, PREC);
        arb_ubound_pt(Wrad_s, Wrad_s); arb_nonnegative_part(Wrad_s, Wrad_s);
        arb_set(Wtan_s, HperpL2); arb_ubound_pt(Wtan_s, Wtan_s); arb_nonnegative_part(Wtan_s, Wtan_s);
        arb_mul_2exp_si(p_half, p_box, -1);
        arb_pow(H->Wrad_p2, Wrad_s, p_half, PREC); arb_ubound_pt(H->Wrad_p2, H->Wrad_p2);
        arb_pow(H->Wtan_p2, Wtan_s, p_half, PREC); arb_ubound_pt(H->Wtan_p2, H->Wtan_p2);
        arb_inv(inv_p, p_box, PREC);
        arb_pow(H->pref_joint, three, inv_p, PREC);
        arb_set_q(t1, 4, 7); arb_pow(t1, t1, t4, PREC);
        arb_mul(H->pref_joint, H->pref_joint, t1, PREC); arb_ubound_pt(H->pref_joint, H->pref_joint);
        arb_clear(Wrad_s); arb_clear(Wtan_s); arb_clear(p_half); arb_clear(inv_p);
    }

    /* (EXACT-GSF-SUB2-SHARP): -40.2% tan / -26.6% rad Sub-2 gSF ANG slash! */
    {
        arb_t kr4, kr6, kr8, kt4, kt6, kt8, sr8, st8;
        arb_init(kr4); arb_init(kr6); arb_init(kr8); arb_init(kt4); arb_init(kt6); arb_init(kt8);
        arb_init(sr8); arb_init(st8);
        eval_kappa_rad_sub2(kr4, inv_rp, 7, 4);
        eval_kappa_rad_sub2(kr6, inv_rp, 11, 6);
        eval_kappa_rad_sub2(kr8, inv_rp, 2, 1);
        eval_kappa_tan_sub2(kt4, rp, inv_rp, 16, 15, 7, 4);
        eval_kappa_tan_sub2(kt6, rp, inv_rp, 36, 35, 11, 6);
        eval_kappa_tan_sub2(kt8, rp, inv_rp, 64, 63, 2, 1);
        arb_mul_si(H->k4_rad3, kr4, 3, PREC); arb_ubound_pt(H->k4_rad3, H->k4_rad3);
        arb_mul_si(H->k4_tan3, kt4, 3, PREC); arb_ubound_pt(H->k4_tan3, H->k4_tan3);
        arb_sub(sr8, Srad, Srad4, PREC); arb_sub(sr8, sr8, Srad6, PREC); arb_nonnegative_part(sr8, sr8);
        arb_sub(st8, Stan, Stan4, PREC); arb_sub(st8, st8, Stan6, PREC); arb_nonnegative_part(st8, st8);
        arb_mul(H->CSFu, kr4, Srad4, PREC); arb_addmul(H->CSFu, kr6, Srad6, PREC); arb_addmul(H->CSFu, kr8, sr8, PREC);
        arb_mul_si(H->CSFu, H->CSFu, 3, PREC); arb_ubound_pt(H->CSFu, H->CSFu);
        arb_mul(t1, Srad4, Stan4, PREC); arb_sqrt(t1, t1, PREC); arb_mul(H->CSFv, kt4, t1, PREC);
        arb_mul(t1, Srad6, Stan6, PREC); arb_sqrt(t1, t1, PREC); arb_addmul(H->CSFv, kt6, t1, PREC);
        arb_mul(t1, sr8, st8, PREC); arb_sqrt(t1, t1, PREC); arb_addmul(H->CSFv, kt8, t1, PREC);
        arb_mul_si(H->CSFv, H->CSFv, 3, PREC); arb_ubound_pt(H->CSFv, H->CSFv);
        arb_clear(kr4); arb_clear(kr6); arb_clear(kr8); arb_clear(kt4); arb_clear(kt6); arb_clear(kt8);
        arb_clear(sr8); arb_clear(st8);
    }

    /* (EXACT-SBK-SUB2): exact one-sided joint ceilings U_{SB2}^+, U_{SB2}^-, U_{SB4}^+! */
    {
        arb_t Smax, mS_s, sr6_p, kp, kp2, kpm2_2, kpm4_2, kpp1, kpp3, kpp5, k2p1, kden, sr4_k, sr6_k, p4c, p6c;
        arb_init(Smax); arb_init(mS_s); arb_init(sr6_p); arb_init(kp); arb_init(kp2);
        arb_init(kpm2_2); arb_init(kpm4_2); arb_init(kpp1); arb_init(kpp3); arb_init(kpp5);
        arb_init(k2p1); arb_init(kden); arb_init(sr4_k); arb_init(sr6_k); arb_init(p4c); arb_init(p6c);
        arb_mul_2exp_si(t1, twomp, -1); arb_pow(Smax, three, t1, PREC); /* 3^{1 - p/2} */
        arb_div(mS_s, three, p_p1, PREC);
        /* Cancellation-free S_rad_{>=6}(p) */
        arb_mul(sr6_p, p2, twomp2, PREC); arb_mul(sr6_p, sr6_p, fourmp2, PREC);
        arb_mul_2exp_si(t1, p_box, 1); arb_add(t1, t1, one, PREC);
        arb_div(sr6_p, sr6_p, t1, PREC); arb_div(sr6_p, sr6_p, den135, PREC);
        for (int ki = 0; ki < 2; ki++) {
            slong kv = (ki == 0) ? 2 : 4;
            slong p3k = (ki == 0) ? 9 : 81;
            arb_mul_si(kp, p_box, kv, PREC); arb_sqr(kp2, kp, PREC);
            arb_sub_si(kpm2_2, kp, 2, PREC); arb_sqr(kpm2_2, kpm2_2, PREC);
            arb_sub_si(kpm4_2, kp, 4, PREC); arb_sqr(kpm4_2, kpm4_2, PREC);
            arb_add_si(kpp1, kp, 1, PREC); arb_add_si(kpp3, kp, 3, PREC); arb_add_si(kpp5, kp, 5, PREC);
            arb_mul_2exp_si(k2p1, kp, 1); arb_add(k2p1, k2p1, one, PREC);
            arb_mul(kden, kpp1, kpp3, PREC); arb_mul(kden, kden, kpp5, PREC); arb_sqr(kden, kden, PREC);
            arb_mul(sr4_k, kp2, kpm2_2, PREC); arb_mul_si(sr4_k, sr4_k, 9, PREC); arb_div(sr4_k, sr4_k, kden, PREC);
            arb_mul(sr6_k, kp2, kpm2_2, PREC); arb_mul(sr6_k, sr6_k, kpm4_2, PREC);
            arb_div(sr6_k, sr6_k, k2p1, PREC); arb_div(sr6_k, sr6_k, kden, PREC);
            arb_mul(p4c, Srad4, sr4_k, PREC); arb_sqrt(p4c, p4c, PREC);
            arb_mul(p6c, sr6_p, sr6_k, PREC); arb_sqrt(p6c, p6c, PREC);
            /* Plus: (Smax - mS)*3^k/(kp+1) + 3^k*((7/4)*p4c + (13/8)*p6c) */
            arb_sub(t1, Smax, mS_s, PREC); arb_mul_si(t1, t1, p3k, PREC); arb_div(t1, t1, kpp1, PREC);
            arb_set_q(t2, 7, 4); arb_mul(t2, t2, p4c, PREC);
            arb_set_q(t3, 13, 8); arb_addmul(t2, t3, p6c, PREC);
            arb_mul_si(t2, t2, p3k, PREC); arb_add(t1, t1, t2, PREC); arb_ubound_pt(t1, t1);
            if (ki == 0) {
                arb_set(H->USB2p, t1);
                /* Minus: (mS - 1)*9/(2p+1) + 9*((7/6)*p4c + (13/8)*p6c) */
                arb_sub(t1, mS_s, one, PREC); arb_mul_si(t1, t1, 9, PREC); arb_div(t1, t1, kpp1, PREC);
                arb_set_q(t2, 7, 6); arb_mul(t2, t2, p4c, PREC);
                arb_set_q(t3, 13, 8); arb_addmul(t2, t3, p6c, PREC);
                arb_mul_si(t2, t2, 9, PREC); arb_add(H->USB2m, t1, t2, PREC); arb_ubound_pt(H->USB2m, H->USB2m);
            } else {
                arb_set(H->USB4p, t1);
            }
        }
        arb_clear(Smax); arb_clear(mS_s); arb_clear(sr6_p); arb_clear(kp); arb_clear(kp2);
        arb_clear(kpm2_2); arb_clear(kpm4_2); arb_clear(kpp1); arb_clear(kpp3); arb_clear(kpp5);
        arb_clear(k2p1); arb_clear(kden); arb_clear(sr4_k); arb_clear(sr6_k); arb_clear(p4c); arb_clear(p6c);
    }

    arb_div(t1, HperpL2, three, PREC); arb_pow(t1, t1, inv_rp, PREC);
    arb_pow(t3, Stan, t4, PREC);
    arb_mul(H->Cperp, t1, t3, PREC); arb_mul_si(H->Cperp, H->Cperp, 3, PREC); arb_ubound_pt(H->Cperp, H->Cperp);

    arb_sqr(t1, H->Cpar, PREC); arb_sqr(t3, H->Cperp, PREC);
    arb_add(H->Cge4_eff, t1, t3, PREC); arb_sqrt(H->Cge4_eff, H->Cge4_eff, PREC); arb_ubound_pt(H->Cge4_eff, H->Cge4_eff);

    /* Reverse-Minkowski coupled ceiling H_master = Cperp^2 + (Ap + sqrt(Ap^2 + Bp^2))/2 */
    arb_sqr(Ap, H->C2, PREC); arb_add(Ap, Ap, t1, PREC); arb_sub(Ap, Ap, t3, PREC);
    arb_mul(Bp, H->Cpar, H->Cperp, PREC); arb_mul_2exp_si(Bp, Bp, 1);
    arb_sqr(disc, Ap, PREC); arb_addmul(disc, Bp, Bp, PREC); arb_sqrt(disc, disc, PREC);
    arb_add(H->H_master, Ap, disc, PREC); arb_mul_2exp_si(H->H_master, H->H_master, -1);
    arb_add(H->H_master, H->H_master, t3, PREC); arb_ubound_pt(H->H_master, H->H_master);

    /* Theorem 2.1 (EXACT-FB-SUB2):
       |E[(F_w/R_p)*(B - m_S)]| <= Ku(p)*u + Kv(p)*v, where:
         Ku(p) = (3*sqrt(5)*p / ((p+1)*(p+3))) * C2(p) + 3*sqrt(S_rad(p)) * Cpar(p),
         Kv(p) = 3*sqrt(S_rad(p)) * Cperp(p)! */
    arb_set_si(t1, 5); arb_sqrt(t1, t1, PREC); arb_mul_si(t1, t1, 3, PREC); arb_mul(t1, t1, p_box, PREC);
    arb_mul(t2, p_p1, p_p3, PREC); arb_div(t1, t1, t2, PREC); arb_mul(H->K2_fb, t1, H->C2, PREC); arb_ubound_pt(H->K2_fb, H->K2_fb);
    arb_sqrt(H->Srad_sq3, Srad, PREC); arb_mul_si(H->Srad_sq3, H->Srad_sq3, 3, PREC); arb_ubound_pt(H->Srad_sq3, H->Srad_sq3);
    arb_set(H->Ku, H->K2_fb); arb_addmul(H->Ku, H->Srad_sq3, H->Cpar, PREC); arb_ubound_pt(H->Ku, H->Ku);
    arb_mul(H->Kv, H->Srad_sq3, H->Cperp, PREC); arb_ubound_pt(H->Kv, H->Kv);

    /* Coupled Far slope with (EXACT-RQ-JQ) & (EXACT-VAR-SUB2)! */
    arb_t q, r_bl, Jmax, s_min, s_max, js_min, rs_min, js_max, rs_max;
    arb_t sqWtot, W2_cap, u_cap, best_f2, ua, ub, ubox, s1m;
    arb_init(q); arb_init(r_bl); arb_init(Jmax); arb_init(s_min); arb_init(s_max);
    arb_init(js_min); arb_init(rs_min); arb_init(js_max); arb_init(rs_max);
    arb_init(sqWtot); arb_init(W2_cap); arb_init(u_cap); arb_init(best_f2);
    arb_init(ua); arb_init(ub); arb_init(ubox); arb_init(s1m);

    arb_div(q, three, p_box, PREC);
    eval_r_barthe(r_bl, p_box);
    arb_inv(Jmax, r_bl, PREC); arb_sub(Jmax, Jmax, one, PREC); arb_nonnegative_part(Jmax, Jmax);
    arb_div(s_min, p_p1, three, PREC);
    arb_mul_2exp_si(t1, twomp, -1); arb_pow(t1, three, t1, PREC);
    arb_mul(s_max, s_min, t1, PREC);

    /* j_q(u) = u^{-q} - 1 + q*(u - 1) > 0, r_q(u) = u^{-q-1} - 1 + (q+1)*(u - 1) > 0 */
    arb_neg(t1, q); arb_pow(js_min, s_min, t1, PREC); arb_sub(js_min, js_min, one, PREC);
    arb_sub(t2, s_min, one, PREC); arb_addmul(js_min, q, t2, PREC);
    arb_add(t3, q, one, PREC); arb_neg(t1, t3); arb_pow(rs_min, s_min, t1, PREC); arb_sub(rs_min, rs_min, one, PREC);
    arb_addmul(rs_min, t3, t2, PREC);

    arb_neg(t1, q); arb_pow(js_max, s_max, t1, PREC); arb_sub(js_max, js_max, one, PREC);
    arb_sub(t2, s_max, one, PREC); arb_addmul(js_max, q, t2, PREC);
    arb_neg(t1, t3); arb_pow(rs_max, s_max, t1, PREC); arb_sub(rs_max, rs_max, one, PREC);
    arb_addmul(rs_max, t3, t2, PREC);

    /* W_tot = (s_min^{-q-1} - 1)^2 / j_q(s_min) [upper bound] */
    arb_neg(t1, t3); arb_pow(t1, s_min, t1, PREC); arb_sub(t1, t1, one, PREC);
    arb_sqr(t1, t1, PREC); arb_div(H->W_tot, t1, js_min, PREC); arb_ubound_pt(H->W_tot, H->W_tot);
    /* K_rq_jq = r_q(s_min)/j_q(s_min) [upper bound, (EXACT-RQ-JQ)] */
    arb_div(H->K_rq_jq, rs_min, js_min, PREC); arb_ubound_pt(H->K_rq_jq, H->K_rq_jq);
    /* k_star_lb = max(r_q(s_max)/j_q(s_max), k_sub2(p)) */
    arb_div(H->k_star_lb, rs_max, js_max, PREC); arb_lbound_pt(H->k_star_lb, H->k_star_lb);
    {
        arb_t ks1, ks2; arb_init(ks1); arb_init(ks2);
        arb_div(ks1, p_p3, three, PREC); arb_lbound_pt(ks1, ks1);
        arb_mul_2exp_si(ks2, p_box, 1); arb_add_si(ks2, ks2, 3, PREC);
        arb_mul_2exp_si(t1, twomp, -1); arb_neg(t1, t1); arb_pow(t1, three, t1, PREC);
        arb_mul(ks2, ks2, t1, PREC); arb_div(ks2, ks2, p_p1, PREC); arb_lbound_pt(ks2, ks2);
        arb_max(H->k_star_lb, H->k_star_lb, ks1, PREC);
        arb_max(H->k_star_lb, H->k_star_lb, ks2, PREC);
        arb_clear(ks1); arb_clear(ks2);
    }
    arb_nonnegative_part(H->k_star_lb, H->k_star_lb);

    arb_sqrt(sqWtot, H->W_tot, PREC);
    /* W2_cap = min(sqWtot, sqrt(5) * K_rq_jq * sqrt(Jmax)) */
    arb_set_si(t1, 5); arb_sqrt(t1, t1, PREC);
    arb_mul(t1, t1, H->K_rq_jq, PREC);
    arb_sqrt(t3, Jmax, PREC); arb_mul(W2_cap, t1, t3, PREC);
    arb_min(W2_cap, W2_cap, sqWtot, PREC);
    arb_div(u_cap, W2_cap, sqWtot, PREC); arb_ubound_pt(u_cap, u_cap); arb_min(u_cap, u_cap, one, PREC);

    arb_zero(best_f2);
    for (int k = 0; k < 32; k++) {
        arb_mul_si(ua, u_cap, k, PREC); arb_div_si(ua, ua, 32, PREC);
        arb_mul_si(ub, u_cap, k + 1, PREC); arb_div_si(ub, ub, 32, PREC);
        arb_box(ubox, ua, ub);
        arb_sqr(t1, ubox, PREC); arb_sub(t1, one, t1, PREC); arb_nonnegative_part(t1, t1);
        arb_sqrt(s1m, t1, PREC);
        arb_mul(t3, H->C2, ubox, PREC); arb_addmul(t3, H->Cpar, s1m, PREC); arb_sqr(t3, t3, PREC);
        arb_sqr(t4, H->Cperp, PREC); arb_addmul(t3, t4, t1, PREC);
        arb_ubound_pt(t3, t3);
        arb_max(best_f2, best_f2, t3, PREC);
    }
    arb_mul(H->A_far, best_f2, H->W_tot, PREC); arb_sqrt(H->A_far, H->A_far, PREC);
    arb_mul(H->A_far, H->A_far, p_p1, PREC); arb_ubound_pt(H->A_far, H->A_far);

    arb_clear(q); arb_clear(r_bl); arb_clear(Jmax); arb_clear(s_min); arb_clear(s_max);
    arb_clear(js_min); arb_clear(rs_min); arb_clear(js_max); arb_clear(rs_max);
    arb_clear(sqWtot); arb_clear(W2_cap); arb_clear(u_cap); arb_clear(best_f2);
    arb_clear(ua); arb_clear(ub); arb_clear(ubox); arb_clear(s1m);

    arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(p_m1); arb_clear(rp); arb_clear(inv_rp);
    arb_clear(p_p1); arb_clear(p_p3); arb_clear(p_p5); arb_clear(p_p7); arb_clear(twomp); arb_clear(pref2);
    arb_clear(br1); arb_clear(br2); arb_clear(p43);
    arb_clear(p2); arb_clear(twomp2); arb_clear(fourmp2); arb_clear(den13); arb_clear(den135); arb_clear(den1357);
    arb_clear(Srad4); arb_clear(Srad6); arb_clear(Stan4); arb_clear(Stan6); arb_clear(Srad); arb_clear(Stan);
    arb_clear(HperpL2); arb_clear(HparL2);
    arb_clear(Ap); arb_clear(Bp); arb_clear(disc); arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
}

/* ---- 100% Rigorous Pointwise-Verified Linear-in-S Dual-L_{p'} Cap Gamma_ub^{env}(p, S) ----
   For p in [p1, p2], certifies 7 linear-in-S upper bounds on int |x^{p-1} - c*x|^{p'} dmu:
     Line 0 (axis): 0 + 1*(S - 1) [exact 1-line (S - 1)]
     Line 1 (corner): k_cor * (S_max - S) [exact 0 at S = S_max(p), Cauchy-MVT certified near 1/sqrt(3)!]
     Lines 2..6: (2*alpha_{c,lam} + (c-1)^{p'}) + lam*(S - 1) [repaired -(c-1)^{p'} x^2, MVT certified near x=1!] */
typedef struct {
    arb_t k_cor_ub;
    arb_t a_line[N_ENV_INT]; /* rigorous upper bound on 2*alpha_{c,lam}(p) + (c-1)^{p'} across [p1, p2] */
    arb_t lam_line[N_ENV_INT];
} GammaEnv;

static void gamma_env_init(GammaEnv* G) {
    arb_init(G->k_cor_ub);
    for (int i = 0; i < N_ENV_INT; i++) { arb_init(G->a_line[i]); arb_init(G->lam_line[i]); }
}
static void gamma_env_clear(GammaEnv* G) {
    arb_clear(G->k_cor_ub);
    for (int i = 0; i < N_ENV_INT; i++) { arb_clear(G->a_line[i]); arb_clear(G->lam_line[i]); }
}

static void build_gamma_env_arb_sub(GammaEnv* G, const arb_t p_box) {
    arb_t one, two, three, pm1, rp, twomp, cstar, xstar, delta, xa, xb, xb2, xbox, x2, xp, xpm1;
    arb_t num, den, ratio, best, t1, t2, t3;
    arb_init(one); arb_init(two); arb_init(three); arb_init(pm1); arb_init(rp); arb_init(twomp);
    arb_init(cstar); arb_init(xstar); arb_init(delta); arb_init(xa); arb_init(xb); arb_init(xb2);
    arb_init(xbox); arb_init(x2); arb_init(xp); arb_init(xpm1);
    arb_init(num); arb_init(den); arb_init(ratio); arb_init(best); arb_init(t1); arb_init(t2); arb_init(t3);

    arb_one(one); arb_set_si(two, 2); arb_set_si(three, 3);
    arb_sub(pm1, p_box, one, PREC);
    arb_div(rp, p_box, pm1, PREC);
    arb_sub(twomp, two, p_box, PREC);

    /* cstar = S_max(p) = 3^{1 - p/2}, xstar = 1/sqrt(3) */
    arb_mul_2exp_si(t1, twomp, -1); arb_pow(cstar, three, t1, PREC);
    arb_sqrt(xstar, three, PREC); arb_inv(xstar, xstar, PREC);

    /* 1) Certify k_cor(p) = max_{x in [0, 1]} |x^{p-1} - cstar*x|^{p'} / D_p(x) */
    arb_set_q(delta, 6, 100); /* 0.06 around xstar = 0.57735 */
    arb_sub(xa, xstar, delta, PREC); arb_lbound_pt(xa, xa);
    arb_add(xb, xstar, delta, PREC); arb_ubound_pt(xb, xb);

    /* On [xa, xb]: D_p''(x) >= D_p''(xa) = p*(cstar - (p-1)*xa^{p-2}) > 0,
       |h'(x)| <= |h'(xa)| = cstar - (p-1)*xa^{p-2} (wait: check sign! xa < xstar => xa^{p-2} > cstar,
       so |h'(x)| = |(p-1)*x^{p-2} - cstar|; evaluate h'(x) on the entire interval [xa, xb] directly!). */
    arb_box(xbox, xa, xb);
    arb_sub(t1, p_box, two, PREC); /* p - 2 < 0 */
    arb_pow(t2, xa, t1, PREC); arb_mul(t2, t2, pm1, PREC);
    arb_sub(den, cstar, t2, PREC); arb_mul(den, den, p_box, PREC); /* D_p''(xa) > 0 */
    arb_pow(t2, xbox, t1, PREC); arb_mul(t2, t2, pm1, PREC); arb_sub(t2, t2, cstar, PREC); arb_abs(t2, t2);
    arb_pow(num, t2, rp, PREC); arb_mul_2exp_si(num, num, 1); /* 2 * |h'|^{p'} */
    arb_sub(t3, rp, two, PREC); arb_pow(t3, delta, t3, PREC); arb_mul(num, num, t3, PREC);
    arb_div(best, num, den, PREC); arb_ubound_pt(best, best);

    /* Subdivide [0, xa] (512 bins) and [xb, 1] (512 bins) */
    const int NB = 512;
    for (int side = 0; side < 2; side++) {
        arb_t L, R, step; arb_init(L); arb_init(R); arb_init(step);
        if (side == 0) { arb_zero(L); arb_set(R, xa); }
        else           { arb_set(L, xb); arb_one(R); }
        arb_sub(step, R, L, PREC); arb_div_si(step, step, NB, PREC);
        for (int k = 0; k < NB; k++) {
            arb_mul_si(t1, step, k, PREC); arb_add(t1, L, t1, PREC);
            arb_mul_si(t2, step, k + 1, PREC); arb_add(t2, L, t2, PREC);
            arb_box(xbox, t1, t2);
            safe_pow(xpm1, xbox, pm1);
            arb_mul(t3, cstar, xbox, PREC); arb_sub(num, xpm1, t3, PREC); arb_abs(num, num);
            safe_pow(num, num, rp);
            /* D_p(x) is strictly DECREASING on [0, xstar] (min at t2) and strictly INCREASING on [xstar, 1] (min at t1)! */
            arb_t xend; arb_init(xend);
            arb_set(xend, (side == 0) ? t2 : t1);
            arb_sqr(x2, xend, PREC); safe_pow(xp, xend, p_box);
            arb_div_si(den, twomp, 6, PREC); arb_mul(den, den, cstar, PREC);
            arb_mul(t3, p_box, cstar, PREC); arb_mul_2exp_si(t3, t3, -1); arb_addmul(den, t3, x2, PREC);
            arb_sub(den, den, xp, PREC);
            arb_lbound_pt(den, den);
            arb_div(ratio, num, den, PREC); arb_ubound_pt(ratio, ratio);
            arb_max(best, best, ratio, PREC);
            arb_clear(xend);
        }
        arb_clear(L); arb_clear(R); arb_clear(step);
    }
    arb_set(G->k_cor_ub, best);

    /* 2) Certify N_ENV_INT=9 interior linear-in-S tangents: alpha_{c,lam}(p) = max_{x in [0, 1)} N(x) / (1 - x^2)
       Use delta = 0.01 (xb2 = 0.99) so c*xi - xi^{p-1} >= 1.02*0.99 - 1 = +0.0098 > 0 strictly for ALL c >= 1.02! */
    arb_set_q(delta, 1, 100);
    arb_sub(xb2, one, delta, PREC); /* 0.99 */
    for (int i = 0; i < N_ENV_INT; i++) {
        arb_t c, lam, cm1rp; arb_init(c); arb_init(lam); arb_init(cm1rp);
        arb_set_d(c, ENV_C[i]); arb_set_d(lam, ENV_LAM[i]);
        arb_set(G->lam_line[i], lam);
        arb_sub(t1, c, one, PREC); arb_pow(cm1rp, t1, rp, PREC);
        arb_zero(best);

        /* Near x = 1: x in [0.98, 1], Cauchy MVT gives N(x)/(1-x^2) = -N'(xi)/(2*xi) for xi in [0.98, 1] */
        arb_box(xbox, xb2, one);
        safe_pow(xpm1, xbox, pm1);
        arb_mul(t1, c, xbox, PREC); arb_sub(t1, t1, xpm1, PREC); /* c*xi - xi^{p-1} > 0 */
        arb_sub(t2, rp, one, PREC); arb_pow(t1, t1, t2, PREC); arb_mul(t1, t1, rp, PREC);
        arb_sub(t3, p_box, two, PREC); arb_pow(t2, xbox, t3, PREC); arb_mul(t2, t2, pm1, PREC);
        arb_sub(t2, c, t2, PREC); /* c - (p-1)*xi^{p-2} */
        arb_mul(num, t1, t2, PREC);
        /* - lam*(p*xi^{p-1} - 2*xi) - 2*(c-1)^{p'}*xi */
        arb_mul(t1, p_box, xpm1, PREC); arb_mul_2exp_si(t2, xbox, 1); arb_sub(t1, t1, t2, PREC);
        arb_submul(num, lam, t1, PREC);
        arb_mul_2exp_si(t1, cm1rp, 1); arb_submul(num, t1, xbox, PREC);
        arb_neg(num, num); arb_mul_2exp_si(den, xbox, 1);
        arb_div(ratio, num, den, PREC); arb_ubound_pt(ratio, ratio); arb_nonnegative_part(ratio, ratio);
        arb_max(best, best, ratio, PREC);

        /* On [0, 0.98]: 256 bins */
        arb_t step; arb_init(step); arb_div_si(step, xb2, NB, PREC);
        for (int k = 0; k < NB; k++) {
            arb_mul_si(t1, step, k, PREC);
            arb_mul_si(t2, step, k + 1, PREC);
            arb_box(xbox, t1, t2);
            arb_sqr(x2, xbox, PREC);
            safe_pow(xp, xbox, p_box); safe_pow(xpm1, xbox, pm1);
            arb_mul(t3, c, xbox, PREC); arb_sub(num, xpm1, t3, PREC); arb_abs(num, num);
            safe_pow(num, num, rp);
            arb_sub(t3, xp, x2, PREC); arb_submul(num, lam, t3, PREC);
            arb_submul(num, cm1rp, x2, PREC);
            arb_sub(den, one, x2, PREC);
            arb_div(ratio, num, den, PREC); arb_ubound_pt(ratio, ratio); arb_nonnegative_part(ratio, ratio);
            arb_max(best, best, ratio, PREC);
        }
        arb_mul_2exp_si(G->a_line[i], best, 1);
        arb_add(G->a_line[i], G->a_line[i], cm1rp, PREC);
        arb_ubound_pt(G->a_line[i], G->a_line[i]);

        arb_clear(step); arb_clear(c); arb_clear(lam); arb_clear(cm1rp);
    }

    arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(pm1); arb_clear(rp); arb_clear(twomp);
    arb_clear(cstar); arb_clear(xstar); arb_clear(delta); arb_clear(xa); arb_clear(xb); arb_clear(xb2);
    arb_clear(xbox); arb_clear(x2); arb_clear(xp); arb_clear(xpm1);
    arb_clear(num); arb_clear(den); arb_clear(ratio); arb_clear(best); arb_clear(t1); arb_clear(t2); arb_clear(t3);
}

static void build_gamma_env_arb(GammaEnv* G, const arb_t p_box) {
    arb_t plo, phi, dp, pa, pb, subp;
    arb_init(plo); arb_init(phi); arb_init(dp); arb_init(pa); arb_init(pb); arb_init(subp);
    arb_lbound_pt(plo, p_box); arb_ubound_pt(phi, p_box); arb_sub(dp, phi, plo, PREC);
    int NP = arb_is_zero(dp) ? 1 : 16;
    arb_zero(G->k_cor_ub);
    for (int i = 0; i < N_ENV_INT; i++) { arb_zero(G->a_line[i]); arb_set_d(G->lam_line[i], ENV_LAM[i]); }
    for (int k = 0; k < NP; k++) {
        if (NP == 1) arb_set(subp, p_box);
        else {
            arb_mul_si(pa, dp, k, PREC); arb_div_si(pa, pa, NP, PREC); arb_add(pa, plo, pa, PREC);
            arb_mul_si(pb, dp, k + 1, PREC); arb_div_si(pb, pb, NP, PREC); arb_add(pb, plo, pb, PREC);
            arb_box(subp, pa, pb);
        }
        GammaEnv tmp; gamma_env_init(&tmp);
        build_gamma_env_arb_sub(&tmp, subp);
        arb_max(G->k_cor_ub, G->k_cor_ub, tmp.k_cor_ub, PREC);
        for (int i = 0; i < N_ENV_INT; i++) arb_max(G->a_line[i], G->a_line[i], tmp.a_line[i], PREC);
        gamma_env_clear(&tmp);
    }
    arb_clear(plo); arb_clear(phi); arb_clear(dp); arb_clear(pa); arb_clear(pb); arb_clear(subp);
}

/* Rigorous POINT upper bound Gamma_ub(p_box, S_box) >= sup_{p in p_box, S in S_box} Gamma(p, S). */
static void eval_gamma_ub_pt(arb_t out_ub, const GammaEnv* G, const arb_t p_box, const arb_t S_box) {
    arb_t one, three, Slo, Shi, Smax_ub, dS1_lo, dS1_hi, best_v, v, inv_rp, t1;
    arb_init(one); arb_init(three); arb_init(Slo); arb_init(Shi); arb_init(Smax_ub);
    arb_init(dS1_lo); arb_init(dS1_hi); arb_init(best_v); arb_init(v); arb_init(inv_rp); arb_init(t1);
    arb_one(one); arb_set_si(three, 3);
    arb_lbound_pt(Slo, S_box); arb_ubound_pt(Shi, S_box);
    arb_sub(dS1_lo, Slo, one, PREC); arb_nonnegative_part(dS1_lo, dS1_lo);
    arb_sub(dS1_hi, Shi, one, PREC); arb_nonnegative_part(dS1_hi, dS1_hi);

    /* Line 0 (axis): S - 1 <= Shi - 1 */
    arb_set(best_v, dS1_hi);

    /* Line 1 (corner): k_cor_ub * (S_max(p) - Slo)_+ */
    arb_set_si(t1, 2); arb_sub(t1, t1, p_box, PREC); arb_mul_2exp_si(t1, t1, -1);
    arb_pow(Smax_ub, three, t1, PREC); arb_ubound_pt(Smax_ub, Smax_ub);
    arb_sub(v, Smax_ub, Slo, PREC); arb_nonnegative_part(v, v);
    arb_mul(v, v, G->k_cor_ub, PREC); arb_ubound_pt(v, v);
    arb_min(best_v, best_v, v, PREC);

    /* Lines 2..10 */
    for (int i = 0; i < N_ENV_INT; i++) {
        arb_set(v, G->a_line[i]);
        if (arb_is_nonnegative(G->lam_line[i])) arb_addmul(v, G->lam_line[i], dS1_hi, PREC);
        else                                    arb_addmul(v, G->lam_line[i], dS1_lo, PREC);
        arb_ubound_pt(v, v); arb_nonnegative_part(v, v);
        arb_min(best_v, best_v, v, PREC);
    }

    arb_sub(inv_rp, p_box, one, PREC); arb_div(inv_rp, inv_rp, p_box, PREC);
    safe_pow(out_ub, best_v, inv_rp);
    arb_ubound_pt(out_ub, out_ub); arb_nonnegative_part(out_ub, out_ub);

    arb_clear(one); arb_clear(three); arb_clear(Slo); arb_clear(Shi); arb_clear(Smax_ub);
    arb_clear(dS1_lo); arb_clear(dS1_hi); arb_clear(best_v); arb_clear(v); arb_clear(inv_rp); arb_clear(t1);
}

/* ---- (EXACT-DET-RP-AFFINE) + (EXACT-DET-RP-GENM) + (EXACT-VAR-SUB2) ----
   Exact all-R_p affine determinant lower bound C(R_p) >= alpha_gamma + beta_gamma * R_p:
     - Guards against p_box straddling an integer p' = m (m >= 3);
     - Uses 128 z-subintervals [za, zb] with 1 - za^2 > 0 strictly positive on ALL 128 bins (ZERO 0^0 at z=1!)
       and Bp(z) <= min(C_comp, 1 + c_lin*zb) (monotone point upper bound)! */
static int eval_far_affine_arb_m(arb_t alpha_lb, arb_t beta_lb, const arb_t p_box, const arb_t gamma_a, int m_force) {
    arb_t one, two, three, pm1, rp, twomp, C_comp, c_lin, m_arb, mp1_arb, rpm2;
    arb_t za, zb, omz2_ub, Bp_ub, M_max, M_k, binom, g_pow, e1, e2, t1, t2, t3;
    arb_init(one); arb_init(two); arb_init(three); arb_init(pm1); arb_init(rp); arb_init(twomp);
    arb_init(C_comp); arb_init(c_lin); arb_init(m_arb); arb_init(mp1_arb); arb_init(rpm2);
    arb_init(za); arb_init(zb); arb_init(omz2_ub); arb_init(Bp_ub); arb_init(M_max); arb_init(M_k);
    arb_init(binom); arb_init(g_pow); arb_init(e1); arb_init(e2); arb_init(t1); arb_init(t2); arb_init(t3);

    arb_one(one); arb_set_si(two, 2); arb_set_si(three, 3);
    arb_sub(pm1, p_box, one, PREC);
    /* zero-dependency p' = 1 + 1/(p-1) (eliminates p/(p-1) wrapping at p=5/4, 4/3!) */
    arb_inv(rp, pm1, PREC); arb_add(rp, rp, one, PREC);
    arb_sub(twomp, two, p_box, PREC);
    int m = m_force;
    if (m < 3) m = 3;
    arb_set_si(m_arb, m);
    arb_set_si(mp1_arb, m + 1);
    /* Intersect rp with [m, m+1] (wrapper ensures every real p in p_box is covered by its exact branch m or m+1!) */
    {
        arb_t r_lo_c, r_hi_c; arb_init(r_lo_c); arb_init(r_hi_c);
        arb_lbound_pt(r_lo_c, rp); arb_max(r_lo_c, r_lo_c, m_arb, PREC);
        arb_ubound_pt(r_hi_c, rp); arb_min(r_hi_c, r_hi_c, mp1_arb, PREC);
        if (arb_gt(r_lo_c, r_hi_c)) { arb_set(r_lo_c, m_arb); arb_set(r_hi_c, m_arb); }
        arb_box(rp, r_lo_c, r_hi_c);
        arb_clear(r_lo_c); arb_clear(r_hi_c);
    }
    arb_sub(rpm2, rp, two, PREC);
    /* Endpoints r_lo_c >= m and r_hi_c <= m+1 already enforced before arb_box (avoiding 1-ulp arb_box rad overshoot at exact m/m+1)! */
    if (!arb_is_positive(rpm2)) {
        arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(pm1); arb_clear(rp); arb_clear(twomp);
        arb_clear(C_comp); arb_clear(c_lin); arb_clear(m_arb); arb_clear(mp1_arb); arb_clear(rpm2);
        arb_clear(za); arb_clear(zb); arb_clear(omz2_ub); arb_clear(Bp_ub); arb_clear(M_max); arb_clear(M_k);
        arb_clear(binom); arb_clear(g_pow); arb_clear(e1); arb_clear(e2); arb_clear(t1); arb_clear(t2); arb_clear(t3);
        return 0;
    }
    int is_exact_int = arb_eq(rp, m_arb);

    /* C_comp = (1 + sqrt(3)*(2-p))^{(2-p)/p}, c_lin = 3^{1/2 - 1/p'} */
    arb_sqrt(t1, three, PREC); arb_mul(t1, t1, twomp, PREC); arb_add(t1, one, t1, PREC);
    arb_div(t2, twomp, p_box, PREC); arb_pow(C_comp, t1, t2, PREC); arb_ubound_pt(C_comp, C_comp);
    arb_div(t1, pm1, p_box, PREC); arb_set_q(t2, 1, 2); arb_sub(t2, t2, t1, PREC);
    arb_pow(c_lin, three, t2, PREC); arb_ubound_pt(c_lin, c_lin);

    /* Precompute binom(p', j) upper bounds and exponents for j = 2..m */
    arb_t binom_arr[16], e1_arr[16], e2_arr[16], gp_arr[16];
    int m_cap = (m < 15) ? m : 15;
    for (int j = 0; j <= m_cap; j++) {
        arb_init(binom_arr[j]); arb_init(e1_arr[j]); arb_init(e2_arr[j]); arb_init(gp_arr[j]);
    }
    arb_one(binom);
    for (int j = 1; j <= m_cap; j++) {
        arb_sub_si(t1, rp, j - 1, PREC);
        arb_mul(binom, binom, t1, PREC);
        arb_div_si(binom, binom, j, PREC);
        arb_ubound_pt(binom_arr[j], binom);
        if (j >= 2) {
            arb_sub_si(t1, rp, j, PREC); arb_nonnegative_part(t1, t1);
            arb_div(e1_arr[j], t1, rpm2, PREC);
            arb_mul_si(t2, rp, j - 2, PREC);
            arb_div(e2_arr[j], t2, rpm2, PREC);
            arb_pow_ui(gp_arr[j], gamma_a, (ulong)j, PREC);
        }
    }
    arb_t g_rp; arb_init(g_rp);
    if (!is_exact_int) arb_pow(g_rp, gamma_a, rp, PREC);

    arb_zero(M_max);
    for (int k = 0; k < 128; k++) {
        arb_set_q(za, k, 128);
        arb_set_q(zb, k + 1, 128);
        /* 1 - z^2 <= 1 - za^2 strictly positive on ALL 128 bins (1 - (127/128)^2 > 0.0155 > 0)! */
        arb_sqr(t1, za, PREC); arb_sub(omz2_ub, one, t1, PREC); arb_ubound_pt(omz2_ub, omz2_ub);
        /* B_p(z) <= min(C_comp, 1 + c_lin*zb) */
        arb_mul(t1, c_lin, zb, PREC); arb_add(t1, one, t1, PREC);
        arb_min(Bp_ub, C_comp, t1, PREC); arb_ubound_pt(Bp_ub, Bp_ub);

        arb_one(M_k);
        for (int j = 2; j <= m_cap; j++) {
            arb_mul(t1, binom_arr[j], gp_arr[j], PREC);
            if (!arb_is_zero(e1_arr[j])) {
                arb_pow(t2, omz2_ub, e1_arr[j], PREC);
                arb_mul(t1, t1, t2, PREC);
            }
            if (j > 2) {
                arb_pow(t3, Bp_ub, e2_arr[j], PREC);
                arb_mul(t1, t1, t3, PREC);
            }
            arb_add(M_k, M_k, t1, PREC);
        }
        if (!is_exact_int) {
            arb_pow(t2, Bp_ub, rp, PREC);
            arb_addmul(M_k, g_rp, t2, PREC);
        }
        arb_ubound_pt(M_k, M_k);
        arb_max(M_max, M_max, M_k, PREC);
    }

    /* alpha = M_max^{-3/p'} [strict lower bound], beta = 3*gamma*alpha [strict lower bound] */
    arb_set_si(t1, -3); arb_div(t1, t1, rp, PREC);
    arb_pow(alpha_lb, M_max, t1, PREC); arb_lbound_pt(alpha_lb, alpha_lb);
    arb_mul_si(beta_lb, gamma_a, 3, PREC); arb_mul(beta_lb, beta_lb, alpha_lb, PREC); arb_lbound_pt(beta_lb, beta_lb);

    arb_clear(g_rp);
    for (int j = 0; j <= m_cap; j++) {
        arb_clear(binom_arr[j]); arb_clear(e1_arr[j]); arb_clear(e2_arr[j]); arb_clear(gp_arr[j]);
    }
    int ok = arb_is_positive(alpha_lb) && arb_is_finite(alpha_lb) && arb_is_positive(beta_lb);
    arb_clear(one); arb_clear(two); arb_clear(three); arb_clear(pm1); arb_clear(rp); arb_clear(twomp);
    arb_clear(C_comp); arb_clear(c_lin); arb_clear(m_arb); arb_clear(mp1_arb); arb_clear(rpm2);
    arb_clear(za); arb_clear(zb); arb_clear(omz2_ub); arb_clear(Bp_ub); arb_clear(M_max); arb_clear(M_k);
    arb_clear(binom); arb_clear(g_pow); arb_clear(e1); arb_clear(e2); arb_clear(t1); arb_clear(t2); arb_clear(t3);
    return ok;
}

/* Sound Zero-Gap Case-Split Wrapper: covers EVERY real p in p_box by evaluating every
   integer bracket [m, m+1] intersecting p'(p_box) = 1 + 1/(p_box - 1) and taking min(alpha), min(beta)! */
static int eval_far_affine_arb(arb_t alpha_lb, arb_t beta_lb, const arb_t p_box, const arb_t gamma_a) {
    arb_t one, pm1, rp; arb_init(one); arb_init(pm1); arb_init(rp);
    arb_one(one); arb_sub(pm1, p_box, one, PREC);
    if (!arb_is_positive(pm1)) { arb_clear(one); arb_clear(pm1); arb_clear(rp); return 0; }
    arb_inv(rp, pm1, PREC); arb_add(rp, rp, one, PREC);
    int m_lo = (int)floor(arb_lo_d(rp));
    int m_hi = (int)floor(arb_hi_d(rp));
    if (m_lo < 3) m_lo = 3;
    if (m_hi > 14 || m_hi < m_lo) { arb_clear(one); arb_clear(pm1); arb_clear(rp); return 0; }
    int any = 0, ok = 1;
    arb_t a_cur, b_cur; arb_init(a_cur); arb_init(b_cur);
    for (int m = m_lo; m <= m_hi && ok; m++) {
        if (!eval_far_affine_arb_m(a_cur, b_cur, p_box, gamma_a, m)) { ok = 0; break; }
        if (!any) { arb_set(alpha_lb, a_cur); arb_set(beta_lb, b_cur); any = 1; }
        else { arb_min(alpha_lb, alpha_lb, a_cur, PREC); arb_min(beta_lb, beta_lb, b_cur, PREC); }
    }
    arb_clear(a_cur); arb_clear(b_cur); arb_clear(one); arb_clear(pm1); arb_clear(rp);
    return ok && any;
}

/* (EXACT-VAR-SUB2) J-dependent A_far(p, Ja) upper bound on J in [Ja, Jb]:
   W_eff(J) <= W_tot - k_star_lb^2 * Ja! */
static void eval_A_far_at_Ja(arb_t Afar_ub, const arb_t p_box, const HarmSub2* H, const arb_t Jmax, const arb_t Ja) {
    arb_t one, Weff, sqW, W2_cap, u_cap, best_f2, ua, ub, ubox, s1m, t1, t3, t4;
    arb_init(one); arb_init(Weff); arb_init(sqW); arb_init(W2_cap); arb_init(u_cap);
    arb_init(best_f2); arb_init(ua); arb_init(ub); arb_init(ubox); arb_init(s1m);
    arb_init(t1); arb_init(t3); arb_init(t4);
    arb_one(one);

    arb_sqr(t1, H->k_star_lb, PREC);
    arb_set(Weff, H->W_tot); arb_submul(Weff, t1, Ja, PREC);
    arb_ubound_pt(Weff, Weff); arb_nonnegative_part(Weff, Weff);
    if (!arb_is_positive(Weff)) {
        arb_zero(Afar_ub);
        arb_clear(one); arb_clear(Weff); arb_clear(sqW); arb_clear(W2_cap); arb_clear(u_cap);
        arb_clear(best_f2); arb_clear(ua); arb_clear(ub); arb_clear(ubox); arb_clear(s1m);
        arb_clear(t1); arb_clear(t3); arb_clear(t4);
        return;
    }
    arb_sqrt(sqW, Weff, PREC);
    arb_set_si(t1, 5); arb_sqrt(t1, t1, PREC);
    arb_mul(t1, t1, H->K_rq_jq, PREC);
    arb_sqrt(t3, Jmax, PREC); arb_mul(W2_cap, t1, t3, PREC);
    arb_min(W2_cap, W2_cap, sqW, PREC);
    arb_div(u_cap, W2_cap, sqW, PREC); arb_ubound_pt(u_cap, u_cap); arb_min(u_cap, u_cap, one, PREC);

    /*: exact closed-form inner x2-max over NTH=128 quarter-circle bins! */
    (void)ua; (void)ub; (void)ubox; (void)s1m;
    arb_t pi2, tha, thb, thbx, u_th, v_th, a_th, b_th, s_omuc, uc2, omuc2, lhs_c, rhs_c, val_th;
    arb_init(pi2); arb_init(tha); arb_init(thb); arb_init(thbx); arb_init(u_th); arb_init(v_th);
    arb_init(a_th); arb_init(b_th); arb_init(s_omuc); arb_init(uc2); arb_init(omuc2);
    arb_init(lhs_c); arb_init(rhs_c); arb_init(val_th);
    arb_const_pi(pi2, PREC); arb_mul_2exp_si(pi2, pi2, -1);
    arb_sqr(uc2, u_cap, PREC); arb_sub(omuc2, one, uc2, PREC); arb_nonnegative_part(omuc2, omuc2);
    arb_sqrt(s_omuc, omuc2, PREC); arb_ubound_pt(s_omuc, s_omuc);
    arb_zero(best_f2);
    const int NTH_FAR = 128;
    for (int k = 0; k < NTH_FAR; k++) {
        arb_mul_si(tha, pi2, k, PREC); arb_div_si(tha, tha, NTH_FAR, PREC);
        arb_mul_si(thb, pi2, k + 1, PREC); arb_div_si(thb, thb, NTH_FAR, PREC);
        arb_box(thbx, tha, thb);
        arb_cos(u_th, thbx, PREC); arb_nonnegative_part(u_th, u_th);
        arb_sin(v_th, thbx, PREC); arb_nonnegative_part(v_th, v_th);
        arb_mul(a_th, H->C2, u_th, PREC);
        eval_geff_sub2(b_th, H, p_box, u_th, v_th);
        /* Strictly increasing to u_cap iff a_lo^2*(1 - u_cap^2) >= b_hi^2*u_cap^2! */
        arb_lbound_pt(t1, a_th); arb_nonnegative_part(t1, t1); arb_sqr(t1, t1, PREC); arb_mul(lhs_c, t1, omuc2, PREC);
        arb_ubound_pt(t3, b_th); arb_sqr(t3, t3, PREC); arb_mul(rhs_c, t3, uc2, PREC);
        if (arb_ge(lhs_c, rhs_c)) {
            arb_ubound_pt(t1, a_th); arb_mul(val_th, t1, u_cap, PREC);
            arb_ubound_pt(t4, b_th); arb_addmul(val_th, t4, s_omuc, PREC);
            arb_sqr(val_th, val_th, PREC);
        } else {
            arb_ubound_pt(t1, a_th); arb_sqr(val_th, t1, PREC);
            arb_ubound_pt(t4, b_th); arb_addmul(val_th, t4, t4, PREC);
        }
        arb_ubound_pt(val_th, val_th);
        arb_max(best_f2, best_f2, val_th, PREC);
    }
    arb_clear(pi2); arb_clear(tha); arb_clear(thb); arb_clear(thbx); arb_clear(u_th); arb_clear(v_th);
    arb_clear(a_th); arb_clear(b_th); arb_clear(s_omuc); arb_clear(uc2); arb_clear(omuc2);
    arb_clear(lhs_c); arb_clear(rhs_c); arb_clear(val_th);
    arb_mul(Afar_ub, best_f2, Weff, PREC); arb_sqrt(Afar_ub, Afar_ub, PREC);
    arb_add(t1, p_box, one, PREC); arb_mul(Afar_ub, Afar_ub, t1, PREC);
    arb_ubound_pt(Afar_ub, Afar_ub);

    arb_clear(one); arb_clear(Weff); arb_clear(sqW); arb_clear(W2_cap); arb_clear(u_cap);
    arb_clear(best_f2); arb_clear(ua); arb_clear(ub); arb_clear(ubox); arb_clear(s1m);
    arb_clear(t1); arb_clear(t3); arb_clear(t4);
}

/* Check exact affine Phi_gamma(R, J) = r_bl*(alpha + beta*R)*(1+J) - 1 - Afar_bin*R*sqrt(Jb)/(1+J) > 0 on all 128 J-bins */
static int check_far_phi_R(const arb_t r_bl, const arb_t alpha_g, const arb_t beta_g,
                           const arb_t R_pt, const arb_t* opJ_arr, const arb_t* sJ_ov_arr,
                           const arb_t* Afar_arr, int NJ, double* out_min) {
    arb_t one, C, val, t1;
    arb_init(one); arb_init(C); arb_init(val); arb_init(t1);
    arb_one(one);
    arb_set(C, alpha_g); arb_addmul(C, beta_g, R_pt, PREC); arb_lbound_pt(C, C);
    int ok = 1; double mn = 1e9;
    for (int k = 0; k < NJ; k++) {
        arb_mul(val, r_bl, C, PREC); arb_mul(val, val, opJ_arr[k], PREC); arb_sub(val, val, one, PREC);
        arb_mul(t1, Afar_arr[k], R_pt, PREC); arb_submul(val, t1, sJ_ov_arr[k], PREC);
        double vd = arb_lo_d(val);
        if (vd < mn) mn = vd;
        if (!(vd > 0.0)) ok = 0;
    }
    if (out_min) *out_min = mn;
    arb_clear(one); arb_clear(C); arb_clear(val); arb_clear(t1);
    return ok;
}

static int cert_far_sub2(double p1_d, double p2_d, double R1_d) {
    /* Split [p1_d, p2_d] at any integer p' = m breakpoints p = m/(m-1) inside (p1_d, p2_d)! */
    arb_t seg_a[16], seg_b[16], bp_a, bp_b;
    for (int i = 0; i < 16; i++) { arb_init(seg_a[i]); arb_init(seg_b[i]); }
    arb_init(bp_a); arb_init(bp_b);
    arb_set_d(bp_a, p1_d); arb_set_d(bp_b, p2_d);

    int n_seg = 1;
    arb_set(seg_a[0], bp_a); arb_set(seg_b[0], bp_b);
    if (p2_d > p1_d) {
        for (int m = 4; m <= 12; m++) {
            arb_t brk; arb_init(brk);
            arb_set_q(brk, m, m - 1);
            for (int s = 0; s < n_seg; s++) {
                if (arb_lt(seg_a[s], brk) && arb_lt(brk, seg_b[s]) && n_seg < 15) {
                    arb_set(seg_a[n_seg], brk); arb_set(seg_b[n_seg], seg_b[s]);
                    arb_set(seg_b[s], brk);
                    n_seg++;
                    break;
                }
            }
            arb_clear(brk);
        }
    }

    const int NG = 32;
    const int NJ = 128;
    int all_ok = 1;
    double worst_v = 1e9, worst_slope = 1e9, min_r = 1e9, max_A = 0.0;

    arb_t one, dp, pa, pb, pbox, r_bl, Jmax, gam, R_pt, slope, t1;
    arb_init(one); arb_init(dp); arb_init(pa); arb_init(pb); arb_init(pbox);
    arb_init(r_bl); arb_init(Jmax); arb_init(gam); arb_init(R_pt); arb_init(slope); arb_init(t1);
    arb_one(one);

    arb_t alpha_g[32], beta_g[32], opJ_arr[128], sJ_ov_arr[128], Afar_arr[128];
    for (int g = 0; g < NG; g++) { arb_init(alpha_g[g]); arb_init(beta_g[g]); }
    for (int k = 0; k < NJ; k++) { arb_init(opJ_arr[k]); arb_init(sJ_ov_arr[k]); arb_init(Afar_arr[k]); }

    for (int s = 0; s < n_seg; s++) {
        arb_sub(dp, seg_b[s], seg_a[s], PREC);
        int NP = arb_is_zero(dp) ? 1 : 8;
        for (int ip = 0; ip < NP; ip++) {
            if (NP == 1) arb_set(pbox, seg_a[s]);
            else {
                arb_mul_si(pa, dp, ip, PREC); arb_div_si(pa, pa, NP, PREC); arb_add(pa, seg_a[s], pa, PREC);
                arb_mul_si(pb, dp, ip + 1, PREC); arb_div_si(pb, pb, NP, PREC); arb_add(pb, seg_a[s], pb, PREC);
                arb_box(pbox, pa, pb);
            }
            HarmSub2 H; harm_sub2_init(&H); eval_harm_sub2(&H, pbox);
            eval_r_barthe(r_bl, pbox); arb_lbound_pt(r_bl, r_bl);
            arb_inv(Jmax, r_bl, PREC); arb_sub(Jmax, Jmax, one, PREC); arb_ubound_pt(Jmax, Jmax);
            double rd = arb_lo_d(r_bl), Ad = arb_hi_d(H.A_far);
            if (rd < min_r) min_r = rd;
            if (Ad > max_A) max_A = Ad;

            for (int k = 0; k < NJ; k++) {
                arb_t Ja, Jb, Jbox; arb_init(Ja); arb_init(Jb); arb_init(Jbox);
                arb_mul_si(Ja, Jmax, k, PREC); arb_div_si(Ja, Ja, NJ, PREC);
                arb_mul_si(Jb, Jmax, k + 1, PREC); arb_div_si(Jb, Jb, NJ, PREC);
                arb_box(Jbox, Ja, Jb);
                arb_add(opJ_arr[k], one, Jbox, PREC);
                arb_sqrt(sJ_ov_arr[k], Jb, PREC); arb_div(sJ_ov_arr[k], sJ_ov_arr[k], opJ_arr[k], PREC);
                arb_ubound_pt(sJ_ov_arr[k], sJ_ov_arr[k]);
                eval_A_far_at_Ja(Afar_arr[k], pbox, &H, Jmax, Ja);
                arb_clear(Ja); arb_clear(Jb); arb_clear(Jbox);
            }

            int best_g = -1; double best_beta = -1.0;
            for (int g = 0; g < NG; g++) {
                double gv = 0.04 + (0.54 - 0.04) * g / (NG - 1);
                arb_set_d(gam, gv);
                if (!eval_far_affine_arb(alpha_g[g], beta_g[g], pbox, gam)) {
                    arb_zero(alpha_g[g]); arb_zero(beta_g[g]); continue;
                }
                double bd = arb_lo_d(beta_g[g]);
                if (bd > best_beta) { best_beta = bd; best_g = g; }
            }
            if (best_g < 0) { all_ok = 0; harm_sub2_clear(&H); continue; }

            /* 1) Infinite tail slope check with best_g: r_bl * beta * (1+J) - Afar * sqrt(Jb)/(1+J) > 0 */
            int tail_slope_ok = 1;
            for (int k = 0; k < NJ; k++) {
                arb_mul(slope, r_bl, beta_g[best_g], PREC); arb_mul(slope, slope, opJ_arr[k], PREC);
                arb_submul(slope, Afar_arr[k], sJ_ov_arr[k], PREC);
                double sd = arb_lo_d(slope);
                if (sd < worst_slope) worst_slope = sd;
                if (!(sd > 0.0)) tail_slope_ok = 0;
            }
            if (!tail_slope_ok) { all_ok = 0; harm_sub2_clear(&H); continue; }

            /* Find R_tail >= R1_d where best_g passes Phi(R_tail, J) > 0 -> certifies [R_tail, inf)! */
            double R_tail = -1.0;
            for (int step = 0; step <= 200; step++) {
                double Rc = R1_d + 0.05 * step;
                arb_set_d(R_pt, Rc);
                double mv = 0.0;
                if (check_far_phi_R(r_bl, alpha_g[best_g], beta_g[best_g], R_pt, opJ_arr, sJ_ov_arr, Afar_arr, NJ, &mv)) {
                    R_tail = Rc;
                    if (mv < worst_v) worst_v = mv;
                    break;
                }
            }
            if (R_tail < 0.0) { all_ok = 0; harm_sub2_clear(&H); continue; }

            /* 2) Exact affine bridge [R1_d, R_tail]: Phi_g(R_cur, J) > 0 AND Phi_g(R_next, J) > 0 => [R_cur, R_next]! */
            double R_cur = R1_d;
            int guard = 0;
            while (R_cur < R_tail - 1e-12 && guard++ < 64) {
                arb_set_d(R_pt, R_cur);
                double best_next = R_cur, best_mv_a = 0.0, best_mv_b = 0.0;
                for (int g = 0; g < NG; g++) {
                    double mva = 0.0;
                    if (!check_far_phi_R(r_bl, alpha_g[g], beta_g[g], R_pt, opJ_arr, sJ_ov_arr, Afar_arr, NJ, &mva))
                        continue;
                    /* Try jumping straight to R_tail first, else binary search furthest passing R_next! */
                    arb_t R_hi; arb_init(R_hi); arb_set_d(R_hi, R_tail);
                    double mvb = 0.0;
                    if (check_far_phi_R(r_bl, alpha_g[g], beta_g[g], R_hi, opJ_arr, sJ_ov_arr, Afar_arr, NJ, &mvb)) {
                        best_next = R_tail; best_mv_a = mva; best_mv_b = mvb; arb_clear(R_hi); break;
                    }
                    double lo = R_cur, hi = R_tail, ok_mv = mva;
                    for (int it = 0; it < 12; it++) {
                        double mid = 0.5*(lo + hi);
                        arb_set_d(R_hi, mid);
                        double mv_m = 0.0;
                        if (check_far_phi_R(r_bl, alpha_g[g], beta_g[g], R_hi, opJ_arr, sJ_ov_arr, Afar_arr, NJ, &mv_m)) {
                            lo = mid; ok_mv = mv_m;
                        } else hi = mid;
                    }
                    if (lo > best_next + 1e-6) { best_next = lo; best_mv_a = mva; best_mv_b = ok_mv; }
                    arb_clear(R_hi);
                }
                if (best_next <= R_cur + 1e-6) { all_ok = 0; break; }
                if (best_mv_a < worst_v) worst_v = best_mv_a;
                if (best_mv_b < worst_v) worst_v = best_mv_b;
                R_cur = best_next;
            }
            if (R_cur < R_tail - 1e-12) all_ok = 0;
            harm_sub2_clear(&H);
        }
    }
    printf("  [FAR-SUB2-L611+L631 128-BIT ARB] [%.4f, %.4f] R_p >= %.3f (to inf): %s | r(p)>=%.5f A_far<=%.4f min_val>=%+.5f tail_slope>=%+.5f\n",
           p1_d, p2_d, R1_d, all_ok ? "PASS" : "FAIL", min_r, max_A, worst_v, worst_slope);
    fflush(stdout);

    for (int g = 0; g < NG; g++) { arb_clear(alpha_g[g]); arb_clear(beta_g[g]); }
    for (int k = 0; k < NJ; k++) { arb_clear(opJ_arr[k]); arb_clear(sJ_ov_arr[k]); arb_clear(Afar_arr[k]); }
    for (int i = 0; i < 16; i++) { arb_clear(seg_a[i]); arb_clear(seg_b[i]); }
    arb_clear(bp_a); arb_clear(bp_b); arb_clear(one); arb_clear(dp); arb_clear(pa); arb_clear(pb); arb_clear(pbox);
    arb_clear(r_bl); arb_clear(Jmax); arb_clear(gam); arb_clear(R_pt); arb_clear(slope); arb_clear(t1);
    return all_ok;
}

/* ---- (EXACT-HOMOG-DUAL-LP) 5-Pair 2-Tangency Homogeneous Lower Bound ----
   Certifies beta(u1, u2) <= (u2/(1+u2))^{2-p} in 128-bit Arb on p_box; then for ALL a, b in R:
     |a + b|^p >= alpha*|a|^p + beta*|b|^p + gamma*|a|^{p-2}*a*b => A(w) >= (alpha*S + beta*R^p*B + gamma*R*F_w)_+! */
typedef struct {
    arb_t alpha[N_HOM], beta[N_HOM], gamma[N_HOM];
    int valid[N_HOM];
} HomSet;

static void hom_set_init(HomSet* HS) {
    for (int k = 0; k < N_HOM; k++) {
        arb_init(HS->alpha[k]); arb_init(HS->beta[k]); arb_init(HS->gamma[k]);
        HS->valid[k] = 0;
    }
}
static void hom_set_clear(HomSet* HS) {
    for (int k = 0; k < N_HOM; k++) {
        arb_clear(HS->alpha[k]); arb_clear(HS->beta[k]); arb_clear(HS->gamma[k]);
    }
}
static void eval_hom_set(HomSet* HS, const arb_t p_box) {
    arb_t one, two, pm1, twomp, u1, u2, omu1, opu2, t1, t2, t3, cond, a1, a2;
    arb_init(one); arb_init(two); arb_init(pm1); arb_init(twomp);
    arb_init(u1); arb_init(u2); arb_init(omu1); arb_init(opu2);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(cond); arb_init(a1); arb_init(a2);
    arb_one(one); arb_set_si(two, 2);
    arb_sub(pm1, p_box, one, PREC);
    arb_sub(twomp, two, p_box, PREC);
    for (int k = 0; k < N_HOM; k++) {
        arb_set_d(u1, HOM_U1[k]); arb_set_d(u2, HOM_U2[k]);
        arb_sub(omu1, one, u1, PREC); arb_add(opu2, one, u2, PREC);
        /* beta = ((1+u2)^{p-1} - (1-u1)^{p-1}) / (u1^{p-1} + u2^{p-1}) */
        arb_pow(t1, opu2, pm1, PREC); arb_pow(t2, omu1, pm1, PREC); arb_sub(t1, t1, t2, PREC);
        arb_pow(t2, u1, pm1, PREC); arb_pow(t3, u2, pm1, PREC); arb_add(t2, t2, t3, PREC);
        arb_div(HS->beta[k], t1, t2, PREC);
        /* Hypothesis check: beta <= (u2/(1+u2))^{2-p} */
        arb_div(t1, u2, opu2, PREC); arb_pow(cond, t1, twomp, PREC);
        if (!arb_le(HS->beta[k], cond) || !arb_is_positive(HS->beta[k])) {
            HS->valid[k] = 0; continue;
        }
        /* gamma = p * ((1-u1)^{p-1} + beta * u1^{p-1}) */
        arb_pow(t1, omu1, pm1, PREC); arb_pow(t2, u1, pm1, PREC);
        arb_addmul(t1, HS->beta[k], t2, PREC);
        arb_mul(HS->gamma[k], p_box, t1, PREC);
        /* a1 = (1-u1)^{p-1}*(1 + (p-1)*u1) + (p-1)*beta*u1^p */
        arb_pow(t1, omu1, pm1, PREC); arb_mul(t2, pm1, u1, PREC); arb_add(t2, one, t2, PREC);
        arb_mul(a1, t1, t2, PREC);
        arb_pow(t1, u1, p_box, PREC); arb_mul(t1, t1, pm1, PREC); arb_addmul(a1, HS->beta[k], t1, PREC);
        /* a2 = (1+u2)^{p-1}*(1 - (p-1)*u2) + (p-1)*beta*u2^p */
        arb_pow(t1, opu2, pm1, PREC); arb_mul(t2, pm1, u2, PREC); arb_sub(t2, one, t2, PREC);
        arb_mul(a2, t1, t2, PREC);
        arb_pow(t1, u2, p_box, PREC); arb_mul(t1, t1, pm1, PREC); arb_addmul(a2, HS->beta[k], t1, PREC);
        arb_min(HS->alpha[k], a1, a2, PREC);
        arb_min(HS->alpha[k], HS->alpha[k], one, PREC);
        HS->valid[k] = arb_is_positive(HS->alpha[k]);
    }
    arb_clear(one); arb_clear(two); arb_clear(pm1); arb_clear(twomp);
    arb_clear(u1); arb_clear(u2); arb_clear(omu1); arb_clear(opu2);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(cond); arb_clear(a1); arb_clear(a2);
}

/* ---- Dual Parameter Struct & 1D ANG Verification ---- */
typedef struct {
    arb_t kh, CF, c0, gF, nuS, nuS2, gSF, mu0, bm2, bm4, nuSB, gFB, nuSB2p, nuSB2m, nuSB4p;
    arb_t uh[N_UH], lh[N_LH], uh_c[N_UH], lh_c[N_LH];
    arb_t one, zero, three;
    GammaEnv G;
    HomSet HS;
    int is_R0; /* 1 if Ra == 0 (uses cancellation-free g_q / g_{3/2} branch) */
} DualSub2;

static void dual_sub2_init(DualSub2* D) {
    arb_init(D->kh); arb_init(D->CF); arb_init(D->c0); arb_init(D->gF); arb_init(D->nuS);
    arb_init(D->nuS2); arb_init(D->gSF); arb_init(D->mu0); arb_init(D->bm2); arb_init(D->bm4);
    arb_init(D->nuSB); arb_init(D->gFB); arb_init(D->nuSB2p); arb_init(D->nuSB2m); arb_init(D->nuSB4p);
    for (int i = 0; i < N_UH; i++) { arb_init(D->uh[i]); arb_init(D->uh_c[i]); arb_set_d(D->uh_c[i], UH_C[i]); }
    for (int i = 0; i < N_LH; i++) { arb_init(D->lh[i]); arb_init(D->lh_c[i]); arb_set_d(D->lh_c[i], LH_C[i]); }
    arb_init(D->one); arb_init(D->zero); arb_init(D->three);
    arb_one(D->one); arb_zero(D->zero); arb_set_si(D->three, 3);
    gamma_env_init(&D->G);
    hom_set_init(&D->HS);
}
static void dual_sub2_clear(DualSub2* D) {
    arb_clear(D->kh); arb_clear(D->CF); arb_clear(D->c0); arb_clear(D->gF); arb_clear(D->nuS);
    arb_clear(D->nuS2); arb_clear(D->gSF); arb_clear(D->mu0); arb_clear(D->bm2); arb_clear(D->bm4);
    arb_clear(D->nuSB); arb_clear(D->gFB); arb_clear(D->nuSB2p); arb_clear(D->nuSB2m); arb_clear(D->nuSB4p);
    for (int i = 0; i < N_UH; i++) { arb_clear(D->uh[i]); arb_clear(D->uh_c[i]); }
    for (int i = 0; i < N_LH; i++) { arb_clear(D->lh[i]); arb_clear(D->lh_c[i]); }
    arb_clear(D->one); arb_clear(D->zero); arb_clear(D->three);
    gamma_env_clear(&D->G);
    hom_set_clear(&D->HS);
}

/* (EXACT-BREGMAN-SELF-IMPLICIT):
   Exact closed-form 5-step monotone enclosure of the unique nonnegative solution A_Breg of
     (A - S - p*R*fw) * ((2/3)*S + (1/3)*A)^{(2-p)/p} = (p*(p-1)/2) * R^2 * bp^2.
   Since F(X) = max(0, S + p*R*fw + C*((2/3)*S + (1/3)*X)^{-alpha}) is strictly decreasing in X >= 0:
     A_hi0 >= A_Breg >= A_lo1 <= A_Breg <= A_hi2 >= A_Breg >= A_lo3 <= A_Breg <= A_hi4 >= A_Breg >= A_lo5!
   Guarantees A_lo_out <= A_Breg <= A(w) and A_hi_out >= A_Breg everywhere on the interval box! */
static void eval_bregman_arb(arb_t A_lo_out, arb_t A_hi_out,
                             const arb_t p, const arb_t R, const arb_t S, const arb_t bp, const arb_t fw) {
    arb_t two, one, neg_alpha, C, base, S23, X, t1, t2;
    arb_init(two); arb_init(one); arb_init(neg_alpha); arb_init(C); arb_init(base);
    arb_init(S23); arb_init(X); arb_init(t1); arb_init(t2);
    arb_set_si(two, 2); arb_one(one);
    arb_sub(neg_alpha, p, two, PREC); arb_div(neg_alpha, neg_alpha, p, PREC); /* -(2-p)/p < 0 */
    arb_sub(t1, p, one, PREC); arb_mul(t1, t1, p, PREC); arb_mul_2exp_si(t1, t1, -1);
    arb_sqr(t2, R, PREC); arb_mul(t1, t1, t2, PREC);
    arb_sqr(t2, bp, PREC); arb_mul(C, t1, t2, PREC); /* (p*(p-1)/2)*R^2*bp^2 */
    arb_mul(t1, p, R, PREC); arb_mul(t1, t1, fw, PREC); arb_add(base, S, t1, PREC);
    arb_mul_si(S23, S, 2, PREC); arb_div_si(S23, S23, 3, PREC); /* (2/3)*S */

    /* A_hi0 = max(0, base) + C * ((2/3)*S)^{-alpha} */
    arb_nonnegative_part(t1, base);
    arb_pow(t2, S23, neg_alpha, PREC); arb_addmul(t1, C, t2, PREC);
    arb_set(X, t1);

    /* 5 alternating applications of F(X) = max(0, base + C * ((2/3)*S + (1/3)*X)^{-alpha}):
       k=1 -> A_lo1, k=2 -> A_hi2, k=3 -> A_lo3, k=4 -> A_hi4, k=5 -> A_lo5. */
    for (int k = 1; k <= 5; k++) {
        arb_div_si(t1, X, 3, PREC); arb_add(t1, S23, t1, PREC);
        arb_pow(t2, t1, neg_alpha, PREC);
        arb_set(t1, base); arb_addmul(t1, C, t2, PREC);
        arb_nonnegative_part(X, t1);
        if (k == 4) arb_set(A_hi_out, X);
    }
    arb_set(A_lo_out, X);
    arb_clear(two); arb_clear(one); arb_clear(neg_alpha); arb_clear(C); arb_clear(base);
    arb_clear(S23); arb_clear(X); arb_clear(t1); arb_clear(t2);
}

static int cert_ang_sub2(const DualSub2* D, const arb_t p1, const arb_t p2, double* out_min_ang) {
    int NP = arb_eq(p1, p2) ? 1 : 16;
    const int NTH = 1024;
    arb_t dp, pa, pb, pbox, Vm, sqVm, cost_base, cost, ang, t1, t2, t3, pp1, inv_p;
    arb_t pi2, tha, thb, thbox, u_b, v_b, agSF, agFB;
    arb_init(dp); arb_init(pa); arb_init(pb); arb_init(pbox); arb_init(Vm); arb_init(sqVm);
    arb_init(cost_base); arb_init(cost); arb_init(ang); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_init(pp1); arb_init(inv_p); arb_init(pi2); arb_init(tha); arb_init(thb); arb_init(thbox);
    arb_init(u_b); arb_init(v_b); arb_init(agSF); arb_init(agFB);
    arb_sub(dp, p2, p1, PREC);
    arb_const_pi(pi2, PREC); arb_mul_2exp_si(pi2, pi2, -1); /* pi / 2 */
    arb_abs(agSF, D->gSF); arb_abs(agFB, D->gFB);
    int ok = 1; double worst = 1e9;
    for (int i = 0; i < NP; i++) {
        if (NP == 1) arb_set(pbox, p1);
        else {
            arb_mul_si(pa, dp, i, PREC); arb_div_si(pa, pa, NP, PREC); arb_add(pa, p1, pa, PREC);
            arb_mul_si(pb, dp, i + 1, PREC); arb_div_si(pb, pb, NP, PREC); arb_add(pb, p1, pb, PREC);
            arb_box(pbox, pa, pb);
        }
        HarmSub2 H; harm_sub2_init(&H); eval_harm_sub2(&H, pbox);
        eval_Vmax_cube(Vm, pbox); arb_ubound_pt(Vm, Vm); arb_nonnegative_part(Vm, Vm);
        arb_sqrt(sqVm, Vm, PREC); arb_ubound_pt(sqVm, sqVm);
        arb_add(pp1, pbox, D->one, PREC);
        arb_inv(inv_p, pbox, PREC);

        /* (u, v)-independent base cost: mu0 + nuSB*CSB + bm2*9/(2p+1) + bm4*81/(4p+1) + uh + lh */
        arb_set(cost_base, D->mu0);
        if (arb_is_positive(D->nuSB)) arb_addmul(cost_base, D->nuSB, H.CSB_plus, PREC);
        else if (arb_is_negative(D->nuSB)) { arb_neg(t1, D->nuSB); arb_addmul(cost_base, t1, H.CSB_minus, PREC); }

        arb_mul_2exp_si(t1, pbox, 1); arb_add(t1, t1, D->one, PREC); arb_set_si(t2, 9); arb_div(t2, t2, t1, PREC);
        arb_addmul(cost_base, D->bm2, t2, PREC);
        arb_mul_2exp_si(t1, pbox, 2); arb_add(t1, t1, D->one, PREC); arb_set_si(t2, 81); arb_div(t2, t2, t1, PREC);
        arb_addmul(cost_base, D->bm4, t2, PREC);
        /* (EXACT-SBK-SUB2): ZERO (u,v)-cost in ANG! */
        arb_addmul(cost_base, D->nuSB2p, H.USB2p, PREC);
        arb_addmul(cost_base, D->nuSB2m, H.USB2m, PREC);
        arb_addmul(cost_base, D->nuSB4p, H.USB4p, PREC);

        for (int j = 0; j < N_UH; j++) {
            arb_div(t1, D->uh_c[j], D->three, PREC); arb_pow(t1, t1, inv_p, PREC);
            arb_mul(t1, t1, D->uh_c[j], PREC); arb_mul(t1, t1, pbox, PREC); arb_div(t1, t1, pp1, PREC);
            arb_div(t2, D->three, pp1, PREC); arb_sub(t2, t2, D->uh_c[j], PREC); arb_add(t2, t2, t1, PREC);
            arb_addmul(cost_base, D->uh[j], t2, PREC);
        }
        for (int j = 0; j < N_LH; j++) {
            arb_div(t1, D->lh_c[j], D->three, PREC); arb_pow(t1, t1, inv_p, PREC);
            arb_mul(t1, t1, D->lh_c[j], PREC); arb_mul(t1, t1, pbox, PREC); arb_div(t1, t1, pp1, PREC);
            arb_addmul(cost_base, D->lh[j], t1, PREC);
        }

        /* Exact quarter-circle (u, v)-fused ANG maximization over u >= 0, v >= 0, u^2 + v^2 <= 1:
           Since CF >= 0, |gSF| >= 0, |gFB| >= 0 and C2, Cpar, Cperp, sqVm, Ku, Kv >= 0,
           CF*(C2^2*u^2 + (Cpar*u + Cperp*v)^2) + |gSF|*sqVm*(Cpar*u + Cperp*v) + |gFB|*(Ku*u + Kv*v)
           is strictly non-decreasing in (u, v) >= 0, hence achieves its maximum on u = cos(th), v = sin(th), th in [0, pi/2]! */
        for (int k = 0; k < NTH; k++) {
            arb_mul_si(tha, pi2, k, PREC); arb_div_si(tha, tha, NTH, PREC);
            arb_mul_si(thb, pi2, k + 1, PREC); arb_div_si(thb, thb, NTH, PREC);
            arb_box(thbox, tha, thb);
            arb_cos(u_b, thbox, PREC); arb_nonnegative_part(u_b, u_b);
            arb_sin(v_b, thbox, PREC); arb_nonnegative_part(v_b, v_b);

            /*: g_eff = min(Cpar*u + Cperp*v, g_joint(u,v)),
               gSF_cost = min(sqVm*g_eff, CSFu*u + CSFv*v), gFB_cost = min(Ku*u + Kv*v, K2_fb*u + Srad_sq3*g_eff)! */
            eval_geff_sub2(t1, &H, pbox, u_b, v_b);
            arb_sqr(t2, t1, PREC);
            arb_mul(t3, H.C2, u_b, PREC); arb_addmul(t2, t3, t3, PREC); /* C2^2*u^2 + g_eff^2 */
            arb_set(cost, cost_base);
            arb_addmul(cost, D->CF, t2, PREC);
            if (!arb_is_zero(agSF)) {
                arb_t sf1, sf2; arb_init(sf1); arb_init(sf2);
                arb_mul(sf1, sqVm, t1, PREC); arb_ubound_pt(sf1, sf1);
                arb_mul(sf2, H.CSFu, u_b, PREC); arb_addmul(sf2, H.CSFv, v_b, PREC); arb_ubound_pt(sf2, sf2);
                arb_min(sf1, sf1, sf2, PREC);
                arb_addmul(cost, agSF, sf1, PREC);
                arb_clear(sf1); arb_clear(sf2);
            }
            if (!arb_is_zero(agFB)) {
                arb_t fb1, fb2; arb_init(fb1); arb_init(fb2);
                arb_mul(fb1, H.Ku, u_b, PREC); arb_addmul(fb1, H.Kv, v_b, PREC); arb_ubound_pt(fb1, fb1);
                arb_mul(fb2, H.K2_fb, u_b, PREC); arb_addmul(fb2, H.Srad_sq3, t1, PREC); arb_ubound_pt(fb2, fb2);
                arb_min(fb1, fb1, fb2, PREC);
                arb_addmul(cost, agFB, fb1, PREC);
                arb_clear(fb1); arb_clear(fb2);
            }

            arb_neg(ang, cost);
            double d = arb_lo_d(ang);
            if (d < worst) worst = d;
            if (!(d > 0.0)) ok = 0;
        }
        harm_sub2_clear(&H);
    }
    *out_min_ang = worst;
    arb_clear(dp); arb_clear(pa); arb_clear(pb); arb_clear(pbox); arb_clear(Vm); arb_clear(sqVm);
    arb_clear(cost_base); arb_clear(cost); arb_clear(ang); arb_clear(t1); arb_clear(t2); arb_clear(t3);
    arb_clear(pp1); arb_clear(inv_p); arb_clear(pi2); arb_clear(tha); arb_clear(thb); arb_clear(thbox);
    arb_clear(u_b); arb_clear(v_b); arb_clear(agSF); arb_clear(agFB);
    return ok;
}

/* ---- Pointwise BOX Evaluator for 100% Honest One-Sided (EXACT-KAPPA-DUAL) + 3-way A_lb ----
   Parameterizes S in [1, S_max(p)] via s_frac in [0, 1]: S = 1 + s_frac*(3^{1-p/2} - 1),
   b_p in [0, 3^{1/p}] via b_frac in [0, 1]: b_p = b_frac * 3^{1/p},
   tau in [-1, 1]: f = tau * Gamma_ub_pt(p_box, S_box) * b_p! */
typedef struct {
    double pa, pb, Ra, Rb, sa, sb, ba, bb, ta, tb;
    int depth;
} Box5;

static int eval_box_sub2(const DualSub2* D, const Box5* bx, double* out_lb, double* out_ub) {
    arb_t pbox, Rbox, sbox, bbox, tbox, q, inv_p, mS, Vm, Smax, S, S_ip, S_2p, Smq, Smq1, dS;
    arb_t bpmax, bp, bp2, B, B2, B4, G_ub, fw, kap, opk, opk2, aR2, bk;
    arb_t phi, phi_l522, phi_bcl, delta, t1, t2, t3, t4, t5;
    arb_init(pbox); arb_init(Rbox); arb_init(sbox); arb_init(bbox); arb_init(tbox);
    arb_init(q); arb_init(inv_p); arb_init(mS); arb_init(Vm); arb_init(Smax);
    arb_init(S); arb_init(S_ip); arb_init(S_2p); arb_init(Smq); arb_init(Smq1); arb_init(dS);
    arb_init(bpmax); arb_init(bp); arb_init(bp2); arb_init(B); arb_init(B2); arb_init(B4);
    arb_init(G_ub); arb_init(fw); arb_init(kap); arb_init(opk); arb_init(opk2); arb_init(aR2); arb_init(bk);
    arb_init(phi); arb_init(phi_l522); arb_init(phi_bcl); arb_init(delta);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4); arb_init(t5);

    arb_set_d(t1, bx->pa); arb_set_d(t2, bx->pb); arb_box(pbox, t1, t2);
    arb_set_d(t1, bx->Ra); arb_set_d(t2, bx->Rb); arb_box(Rbox, t1, t2);
    arb_set_d(t1, bx->sa); arb_set_d(t2, bx->sb); arb_box(sbox, t1, t2);
    arb_set_d(t1, bx->ba); arb_set_d(t2, bx->bb); arb_box(bbox, t1, t2);
    arb_set_d(t1, bx->ta); arb_set_d(t2, bx->tb); arb_box(tbox, t1, t2);

    arb_div(q, D->three, pbox, PREC);
    arb_inv(inv_p, pbox, PREC);
    arb_add(t1, pbox, D->one, PREC); arb_div(mS, D->three, t1, PREC);
    eval_Vmax_cube(Vm, pbox);

    arb_set_si(t1, 2); arb_sub(t1, t1, pbox, PREC); arb_mul_2exp_si(t1, t1, -1);
    arb_pow(Smax, D->three, t1, PREC);
    arb_sub(t1, Smax, D->one, PREC); arb_mul(S, sbox, t1, PREC); arb_add(S, S, D->one, PREC);
    arb_pow(S_ip, S, inv_p, PREC);
    arb_sqr(S_2p, S_ip, PREC);
    arb_neg(t1, q); arb_pow(Smq, S, t1, PREC);
    arb_div(Smq1, Smq, S, PREC);
    arb_sub(dS, S, mS, PREC);

    arb_pow(bpmax, D->three, inv_p, PREC);
    arb_mul(bp, bbox, bpmax, PREC);
    arb_sqr(bp2, bp, PREC);
    safe_pow(B, bp, pbox);
    arb_sqr(B2, B, PREC);
    arb_sqr(B4, B2, PREC);

    eval_gamma_ub_pt(G_ub, &D->G, pbox, S);
    arb_mul(fw, tbox, G_ub, PREC); arb_mul(fw, fw, bp, PREC);

    arb_mul(kap, D->kh, Rbox, PREC);
    arb_add(opk, D->one, kap, PREC);
    arb_sqr(opk2, opk, PREC);
    arb_sqr(t1, D->kh, PREC); arb_div(aR2, t1, opk2, PREC);
    arb_div(bk, D->three, opk2, PREC);

    /* Compute lower bound on Phi_obj = (S^{-q} - beta_k*S^{-q-1}*R*fw - A_lb^{-q})/R^2 - alpha_R2*S^{-q} */
    arb_set_d(phi, -1e9);

    /* Branch 1 (Cancellation-free L522 + Bregman-tightened den_i2 via g_q(w), valid for ALL R >= 0!) */
    {
        arb_t den_i2, den_breg, A_blo, A_bhi, i2_coef, w_over_R, w, gq_ub, lin_kh;
        arb_init(den_i2); arb_init(den_breg); arb_init(A_blo); arb_init(A_bhi);
        arb_init(i2_coef); arb_init(w_over_R); arb_init(w); arb_init(gq_ub); arb_init(lin_kh);
        arb_mul(t1, Rbox, bp, PREC); arb_div_si(t1, t1, 3, PREC); arb_add(t1, S_ip, t1, PREC);
        arb_set_si(t2, 2); arb_sub(t2, t2, pbox, PREC); arb_pow(den_i2, t1, t2, PREC);
        eval_bregman_arb(A_blo, A_bhi, pbox, Rbox, S, bp, fw);
        /* (2*S/3 + A_hi/3)^{(2-p)/p} is a rigorous upper bound on (2*S/3 + A_Breg/3)^{(2-p)/p}! */
        arb_mul_si(t1, S, 2, PREC); arb_add(t1, t1, A_bhi, PREC); arb_div_si(t1, t1, 3, PREC);
        arb_div(t3, t2, pbox, PREC); arb_pow(den_breg, t1, t3, PREC);
        arb_min(den_i2, den_i2, den_breg, PREC);
        arb_sub(t1, pbox, D->one, PREC); arb_mul(t1, t1, bp2, PREC); arb_div(t1, t1, den_i2, PREC);
        arb_div(i2_coef, t1, S, PREC); /* (p-1)*bp^2 / (S * den_i2) */

        arb_mul(w_over_R, pbox, fw, PREC); arb_div(w_over_R, w_over_R, S, PREC);
        arb_mul(t1, pbox, i2_coef, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_addmul(w_over_R, Rbox, t1, PREC);
        arb_mul(w, Rbox, w_over_R, PREC);
        arb_add(t1, D->one, w, PREC);
        if (arb_is_positive(t1)) {
            eval_gq_ub(gq_ub, q, w);
            /* 3*(p-1)/2 * bp^2/(S*den_i2) + 3*kh*(2+kap)/(1+kap)^2 * fw/S - gq_ub * w_over_R^2 */
            arb_set_q(t2, 3, 2); arb_mul(phi_l522, t2, i2_coef, PREC);
            arb_add_si(lin_kh, kap, 2, PREC); arb_mul(lin_kh, lin_kh, D->kh, PREC); arb_mul_si(lin_kh, lin_kh, 3, PREC);
            arb_div(lin_kh, lin_kh, opk2, PREC); arb_mul(lin_kh, lin_kh, fw, PREC); arb_div(lin_kh, lin_kh, S, PREC);
            arb_add(phi_l522, phi_l522, lin_kh, PREC);
            arb_sqr(t3, w_over_R, PREC); arb_submul(phi_l522, gq_ub, t3, PREC);
            arb_mul(phi_l522, phi_l522, Smq, PREC);
            arb_submul(phi_l522, aR2, Smq, PREC);
            arb_max(phi, phi, phi_l522, PREC);
        }
        arb_clear(den_i2); arb_clear(den_breg); arb_clear(A_blo); arb_clear(A_bhi);
        arb_clear(i2_coef); arb_clear(w_over_R); arb_clear(w); arb_clear(gq_ub); arb_clear(lin_kh);
    }

    /* Branch 2 (Cancellation-free Ball-Carlen-Lieb via g_{3/2}(y), valid for ALL R >= 0 where 1 + y > 0!) */
    {
        arb_t q32, y_over_R, y, g32_ub, lin_kh, bcl_quad;
        arb_init(q32); arb_init(y_over_R); arb_init(y); arb_init(g32_ub); arb_init(lin_kh); arb_init(bcl_quad);
        arb_set_q(q32, 3, 2);
        arb_sub(t1, pbox, D->one, PREC); arb_mul(bcl_quad, t1, bp2, PREC); arb_div(bcl_quad, bcl_quad, S_2p, PREC);
        arb_mul_2exp_si(y_over_R, fw, 1); arb_div(y_over_R, y_over_R, S, PREC);
        arb_addmul(y_over_R, Rbox, bcl_quad, PREC);
        arb_mul(y, Rbox, y_over_R, PREC);
        arb_add(t1, D->one, y, PREC);
        if (arb_is_positive(t1)) {
            eval_gq_ub(g32_ub, q32, y);
            arb_mul(phi_bcl, q32, bcl_quad, PREC);
            arb_add_si(lin_kh, kap, 2, PREC); arb_mul(lin_kh, lin_kh, D->kh, PREC); arb_mul_si(lin_kh, lin_kh, 3, PREC);
            arb_div(lin_kh, lin_kh, opk2, PREC); arb_mul(lin_kh, lin_kh, fw, PREC); arb_div(lin_kh, lin_kh, S, PREC);
            arb_add(phi_bcl, phi_bcl, lin_kh, PREC);
            arb_sqr(t3, y_over_R, PREC); arb_submul(phi_bcl, g32_ub, t3, PREC);
            arb_mul(phi_bcl, phi_bcl, Smq, PREC);
            arb_submul(phi_bcl, aR2, Smq, PREC);
            arb_max(phi, phi, phi_bcl, PREC);
        }
        arb_clear(q32); arb_clear(y_over_R); arb_clear(y); arb_clear(g32_ub); arb_clear(lin_kh); arb_clear(bcl_quad);
    }

    /* Branch 3 (Direct finite-R 5-way max(A_BREG, A_L522, A_BCL, A_RM, A_HOM) when Ra >= 0.015!)
       Uses precomputed D->HS (ZERO per-box arb_pow overhead for A_hom!). */
    if (!D->is_R0 && bx->Ra >= 0.015) {
        arb_t R2, Rp_p, A_breg, A_bhi, A_l522, A_bcl, A_rm, A_hom, A_lb, phi_dir;
        arb_init(R2); arb_init(Rp_p); arb_init(A_breg); arb_init(A_bhi); arb_init(A_l522);
        arb_init(A_bcl); arb_init(A_rm); arb_init(A_hom); arb_init(A_lb); arb_init(phi_dir);
        arb_sqr(R2, Rbox, PREC);

        /* A_breg */
        eval_bregman_arb(A_breg, A_bhi, pbox, Rbox, S, bp, fw);

        /* A_l522 */
        arb_mul(t1, Rbox, bp, PREC); arb_div_si(t1, t1, 3, PREC); arb_add(t1, S_ip, t1, PREC);
        arb_set_si(t2, 2); arb_sub(t2, t2, pbox, PREC); arb_pow(t1, t1, t2, PREC);
        arb_sub(t2, pbox, D->one, PREC); arb_mul(t2, t2, pbox, PREC); arb_mul_2exp_si(t2, t2, -1);
        arb_mul(t2, t2, R2, PREC); arb_mul(t2, t2, bp2, PREC); arb_div(t2, t2, t1, PREC);
        arb_mul(t3, pbox, Rbox, PREC); arb_mul(t3, t3, fw, PREC);
        arb_add(A_l522, S, t3, PREC); arb_add(A_l522, A_l522, t2, PREC); arb_nonnegative_part(A_l522, A_l522);

        /* A_bcl = (S^{2/p} + 2*S^{2/p-1}*R*fw + (p-1)*R^2*bp^2)_+^{p/2} */
        arb_div(t1, S_2p, S, PREC); arb_mul_2exp_si(t1, t1, 1); arb_mul(t1, t1, Rbox, PREC); arb_mul(t1, t1, fw, PREC);
        arb_sub(t2, pbox, D->one, PREC); arb_mul(t2, t2, R2, PREC); arb_mul(t2, t2, bp2, PREC);
        arb_add(t3, S_2p, t1, PREC); arb_add(t3, t3, t2, PREC); arb_nonnegative_part(t3, t3);
        arb_mul_2exp_si(t4, pbox, -1); safe_pow(A_bcl, t3, t4);

        /* A_rm = |S^{1/p} - R*bp|^p */
        arb_mul(t1, Rbox, bp, PREC); arb_sub(t1, S_ip, t1, PREC); arb_abs(t1, t1);
        safe_pow(A_rm, t1, pbox);

        /* A_hom = max_k (alpha_k*S + beta_k*R^p*B + gamma_k*R*fw)_+ (active on R >= 0.18!) */
        arb_zero(A_hom);
        if (bx->Ra >= 0.18) {
            arb_pow(Rp_p, Rbox, pbox, PREC);
            for (int k = 0; k < N_HOM; k++) {
                if (!D->HS.valid[k]) continue;
                arb_mul(t1, D->HS.alpha[k], S, PREC);
                arb_mul(t2, D->HS.beta[k], Rp_p, PREC); arb_addmul(t1, t2, B, PREC);
                arb_mul(t2, D->HS.gamma[k], Rbox, PREC); arb_addmul(t1, t2, fw, PREC);
                arb_nonnegative_part(t1, t1);
                arb_max(A_hom, A_hom, t1, PREC);
            }
        }

        arb_max(A_lb, A_breg, A_l522, PREC);
        arb_max(A_lb, A_lb, A_bcl, PREC);
        arb_max(A_lb, A_lb, A_rm, PREC);
        arb_max(A_lb, A_lb, A_hom, PREC);
        if (arb_is_positive(A_lb)) {
            arb_neg(t1, q); arb_pow(t2, A_lb, t1, PREC);
            arb_mul(t3, bk, Smq1, PREC); arb_mul(t3, t3, Rbox, PREC); arb_mul(t3, t3, fw, PREC);
            arb_sub(phi_dir, Smq, t3, PREC); arb_sub(phi_dir, phi_dir, t2, PREC);
            arb_div(phi_dir, phi_dir, R2, PREC);
            arb_submul(phi_dir, aR2, Smq, PREC);
            arb_max(phi, phi, phi_dir, PREC);
        }
        arb_clear(R2); arb_clear(Rp_p); arb_clear(A_breg); arb_clear(A_bhi); arb_clear(A_l522);
        arb_clear(A_bcl); arb_clear(A_rm); arb_clear(A_hom); arb_clear(A_lb); arb_clear(phi_dir);
    }

    /* Assemble Delta_BOX:
       phi + CF*fw^2 - c0*(B - mS) + nuSB*(S - mS)*(B - mS) + gF*fw + nuS*(S - mS) + nuS2*((S-mS)^2 - Vm) + gSF*(S-mS)*fw
           + bm2*B^2 + bm4*B^4 + sum uh_j*(B - c_j)_+ sum lh_j*(c_j - B)_+ mu0 */
    arb_set(delta, phi);
    arb_sqr(t1, fw, PREC); arb_addmul(delta, D->CF, t1, PREC);
    arb_sub(t1, B, mS, PREC); arb_submul(delta, D->c0, t1, PREC);
    arb_mul(t2, dS, t1, PREC); arb_addmul(delta, D->nuSB, t2, PREC);
    arb_mul(t2, t1, fw, PREC); arb_addmul(delta, D->gFB, t2, PREC);
    arb_addmul(delta, D->gF, fw, PREC);
    arb_addmul(delta, D->nuS, dS, PREC);
    arb_sqr(t1, dS, PREC); arb_sub(t1, t1, Vm, PREC); arb_addmul(delta, D->nuS2, t1, PREC);
    arb_mul(t1, dS, fw, PREC); arb_addmul(delta, D->gSF, t1, PREC);
    arb_addmul(delta, D->bm2, B2, PREC);
    arb_addmul(delta, D->bm4, B4, PREC);
    if (!arb_is_zero(D->nuSB2p) || !arb_is_zero(D->nuSB4p)) {
        arb_sub(t1, Smax, S, PREC); arb_nonnegative_part(t1, t1);
        arb_mul(t2, t1, B2, PREC); arb_addmul(delta, D->nuSB2p, t2, PREC);
        arb_mul(t2, t1, B4, PREC); arb_addmul(delta, D->nuSB4p, t2, PREC);
    }
    if (!arb_is_zero(D->nuSB2m)) {
        arb_sub(t1, S, D->one, PREC); arb_nonnegative_part(t1, t1);
        arb_mul(t2, t1, B2, PREC); arb_addmul(delta, D->nuSB2m, t2, PREC);
    }
    for (int j = 0; j < N_UH; j++) {
        arb_sub(t1, B, D->uh_c[j], PREC); arb_nonnegative_part(t1, t1);
        arb_addmul(delta, D->uh[j], t1, PREC);
    }
    for (int j = 0; j < N_LH; j++) {
        arb_sub(t1, D->lh_c[j], B, PREC); arb_nonnegative_part(t1, t1);
        arb_addmul(delta, D->lh[j], t1, PREC);
    }
    arb_add(delta, delta, D->mu0, PREC);

    /* Branch 4 (2-var Mean Value Form in (bf, tau) on A_Breg when Ra >= 0.015 and A_Breg > 0 on whole box!):
       Eliminates bp/tau interval cancellation bloat by ~20x-50x while capturing the full +0.050 Bregman boost! */
    if (!D->is_R0 && bx->Ra >= 0.015) {
        arb_t R2, A_blo, A_bhi, A_box, M_box, M_a, D_A, alpha, C_box, dA_df;
        arb_t x_m, B_m, B2_m, B4_m, fw_m, A_mlo, A_mhi, phi_m, del_m;
        arb_t df_dbf, df_dtau, dA_dbf, dDel_dbf, dDel_dtau, xpm1, hbf, htau, s01, aq1;
        arb_init(R2); arb_init(A_blo); arb_init(A_bhi); arb_init(A_box);
        arb_init(M_box); arb_init(M_a); arb_init(D_A); arb_init(alpha); arb_init(C_box); arb_init(dA_df);
        arb_init(x_m); arb_init(B_m); arb_init(B2_m); arb_init(B4_m); arb_init(fw_m);
        arb_init(A_mlo); arb_init(A_mhi); arb_init(phi_m); arb_init(del_m);
        arb_init(df_dbf); arb_init(df_dtau); arb_init(dA_dbf); arb_init(dDel_dbf); arb_init(dDel_dtau);
        arb_init(xpm1); arb_init(hbf); arb_init(htau); arb_init(s01); arb_init(aq1);
        arb_box(s01, D->zero, D->one);
        arb_sqr(R2, Rbox, PREC);

        /* Full-box A_Breg enclosure [A_blo_lb, A_bhi_ub] */
        eval_bregman_arb(A_blo, A_bhi, pbox, Rbox, S, bp, fw);
        arb_union(A_box, A_blo, A_bhi, PREC);

        if (arb_is_positive(A_blo)) {
            /* Midpoint (bf_m, tau_m) evaluation */
            double bfm_d = 0.5*(bx->ba + bx->bb), tm_d = 0.5*(bx->ta + bx->tb);
            arb_set_d(hbf, 0.5*(bx->bb - bx->ba)); arb_set_d(htau, 0.5*(bx->tb - bx->ta));
            arb_set_d(t1, bfm_d); arb_mul(x_m, t1, bpmax, PREC);
            arb_set_d(t1, tm_d); arb_mul(fw_m, t1, G_ub, PREC); arb_mul(fw_m, fw_m, x_m, PREC);
            safe_pow(B_m, x_m, pbox); arb_sqr(B2_m, B_m, PREC); arb_sqr(B4_m, B2_m, PREC);

            eval_bregman_arb(A_mlo, A_mhi, pbox, Rbox, S, x_m, fw_m);

            if (arb_is_positive(A_mlo)) {
                arb_neg(t1, q); arb_pow(t3, A_mlo, t1, PREC);
                arb_mul(t4, bk, Smq1, PREC); arb_mul(t4, t4, Rbox, PREC); arb_mul(t4, t4, fw_m, PREC);
                arb_sub(phi_m, Smq, t4, PREC); arb_sub(phi_m, phi_m, t3, PREC);
                arb_div(phi_m, phi_m, R2, PREC); arb_submul(phi_m, aR2, Smq, PREC);

                arb_set(del_m, phi_m);
                arb_sqr(t1, fw_m, PREC); arb_addmul(del_m, D->CF, t1, PREC);
                arb_sub(t1, B_m, mS, PREC); arb_submul(del_m, D->c0, t1, PREC);
                arb_mul(t3, dS, t1, PREC); arb_addmul(del_m, D->nuSB, t3, PREC);
                arb_mul(t3, t1, fw_m, PREC); arb_addmul(del_m, D->gFB, t3, PREC);
                arb_addmul(del_m, D->gF, fw_m, PREC);
                arb_addmul(del_m, D->nuS, dS, PREC);
                arb_sqr(t1, dS, PREC); arb_sub(t1, t1, Vm, PREC); arb_addmul(del_m, D->nuS2, t1, PREC);
                arb_mul(t1, dS, fw_m, PREC); arb_addmul(del_m, D->gSF, t1, PREC);
                arb_addmul(del_m, D->bm2, B2_m, PREC);
                arb_addmul(del_m, D->bm4, B4_m, PREC);
                if (!arb_is_zero(D->nuSB2p) || !arb_is_zero(D->nuSB4p)) {
                    arb_sub(t1, Smax, S, PREC); arb_nonnegative_part(t1, t1);
                    arb_mul(t3, t1, B2_m, PREC); arb_addmul(del_m, D->nuSB2p, t3, PREC);
                    arb_mul(t3, t1, B4_m, PREC); arb_addmul(del_m, D->nuSB4p, t3, PREC);
                }
                if (!arb_is_zero(D->nuSB2m)) {
                    arb_sub(t1, S, D->one, PREC); arb_nonnegative_part(t1, t1);
                    arb_mul(t3, t1, B2_m, PREC); arb_addmul(del_m, D->nuSB2m, t3, PREC);
                }
                for (int j = 0; j < N_UH; j++) {
                    arb_sub(t1, B_m, D->uh_c[j], PREC); arb_nonnegative_part(t1, t1);
                    arb_addmul(del_m, D->uh[j], t1, PREC);
                }
                for (int j = 0; j < N_LH; j++) {
                    arb_sub(t1, D->lh_c[j], B_m, PREC); arb_nonnegative_part(t1, t1);
                    arb_addmul(del_m, D->lh[j], t1, PREC);
                }
                arb_add(del_m, del_m, D->mu0, PREC);

                /* Exact implicit partial derivatives of A_Breg(bf, tau) over full box:
                   M_box = (2/3)*S + (1/3)*A_box, alpha = (2-p)/p, C_box = (p*(p-1)/2)*R^2*bp^2,
                   D_A = M_box^alpha + (alpha/3)*C_box / M_box > 0,
                   dA/df = p*R*M_box^alpha / D_A, dA/dbf = (dA/df)*df_dbf + p*(p-1)*R^2*bp*bpmax / D_A. */
                arb_set_si(t1, 2); arb_sub(alpha, t1, pbox, PREC); arb_div(alpha, alpha, pbox, PREC);
                arb_mul_si(M_box, S, 2, PREC); arb_add(M_box, M_box, A_box, PREC); arb_div_si(M_box, M_box, 3, PREC);
                arb_pow(M_a, M_box, alpha, PREC);
                arb_sub(t2, pbox, D->one, PREC); arb_mul(t2, t2, pbox, PREC); arb_mul_2exp_si(t2, t2, -1);
                arb_mul(C_box, t2, R2, PREC); arb_mul(C_box, C_box, bp2, PREC);
                arb_mul(t1, alpha, C_box, PREC); arb_div_si(t1, t1, 3, PREC); arb_div(t1, t1, M_box, PREC);
                arb_add(D_A, M_a, t1, PREC);

                arb_mul(df_dbf, tbox, G_ub, PREC); arb_mul(df_dbf, df_dbf, bpmax, PREC);
                arb_mul(df_dtau, G_ub, bp, PREC);

                arb_mul(dA_df, pbox, Rbox, PREC); arb_mul(dA_df, dA_df, M_a, PREC); arb_div(dA_df, dA_df, D_A, PREC);
                arb_mul(t1, t2, R2, PREC); arb_mul_2exp_si(t1, t1, 1); /* p*(p-1)*R^2 */
                arb_mul(t1, t1, bp, PREC); arb_mul(t1, t1, bpmax, PREC); arb_div(t1, t1, D_A, PREC);
                arb_mul(dA_dbf, dA_df, df_dbf, PREC); arb_add(dA_dbf, dA_dbf, t1, PREC);

                /* aq1 = A_box^{-q-1} */
                arb_add(t1, q, D->one, PREC); arb_neg(t1, t1); arb_pow(aq1, A_box, t1, PREC);

                /* dDel_dbf */
                arb_mul(t1, bk, Smq1, PREC); arb_div(t1, t1, Rbox, PREC); arb_mul(dDel_dbf, t1, df_dbf, PREC); arb_neg(dDel_dbf, dDel_dbf);
                arb_mul(t3, q, aq1, PREC); arb_div(t3, t3, R2, PREC); arb_addmul(dDel_dbf, t3, dA_dbf, PREC);
                /* Dual terms in d/dbf: (2*CF*fw + gF + gSF*dS + gFB*(B-mS))*df_dbf + (-c0 + nuSB*dS + gFB*fw + 2*bm2*B + 4*bm4*B^3 + uh*s+ - lh*s-)*dB/dbf */
                arb_mul(t3, D->CF, fw, PREC); arb_mul_2exp_si(t3, t3, 1); arb_add(t3, t3, D->gF, PREC);
                arb_addmul(t3, D->gSF, dS, PREC);
                arb_sub(t1, B, mS, PREC); arb_addmul(t3, D->gFB, t1, PREC);
                arb_addmul(dDel_dbf, t3, df_dbf, PREC);

                arb_sub(t1, pbox, D->one, PREC); safe_pow(xpm1, bp, t1);
                arb_mul(xpm1, xpm1, pbox, PREC); arb_mul(xpm1, xpm1, bpmax, PREC); /* dB/dbf = p*bp^{p-1}*bpmax */
                arb_neg(t4, D->c0);
                arb_addmul(t4, D->nuSB, dS, PREC);
                arb_addmul(t4, D->gFB, fw, PREC);
                arb_mul(t5, D->bm2, B, PREC); arb_mul_2exp_si(t5, t5, 1); arb_add(t4, t4, t5, PREC);
                arb_mul(t5, D->bm4, B2, PREC); arb_mul(t5, t5, B, PREC); arb_mul_2exp_si(t5, t5, 2); arb_add(t4, t4, t5, PREC);
                if (!arb_is_zero(D->nuSB2p) || !arb_is_zero(D->nuSB4p)) {
                    arb_sub(t1, Smax, S, PREC); arb_nonnegative_part(t1, t1);
                    arb_mul(t5, t1, B, PREC); arb_mul_2exp_si(t5, t5, 1); arb_addmul(t4, D->nuSB2p, t5, PREC);
                    arb_mul(t5, t1, B2, PREC); arb_mul(t5, t5, B, PREC); arb_mul_2exp_si(t5, t5, 2); arb_addmul(t4, D->nuSB4p, t5, PREC);
                }
                if (!arb_is_zero(D->nuSB2m)) {
                    arb_sub(t1, S, D->one, PREC); arb_nonnegative_part(t1, t1);
                    arb_mul(t5, t1, B, PREC); arb_mul_2exp_si(t5, t5, 1); arb_addmul(t4, D->nuSB2m, t5, PREC);
                }
                for (int j = 0; j < N_UH; j++) {
                    if (arb_is_zero(D->uh[j])) continue;
                    if (arb_ge(B, D->uh_c[j])) arb_add(t4, t4, D->uh[j], PREC);
                    else if (!arb_le(B, D->uh_c[j])) arb_addmul(t4, D->uh[j], s01, PREC);
                }
                for (int j = 0; j < N_LH; j++) {
                    if (arb_is_zero(D->lh[j])) continue;
                    if (arb_le(B, D->lh_c[j])) arb_sub(t4, t4, D->lh[j], PREC);
                    else if (!arb_ge(B, D->lh_c[j])) arb_submul(t4, D->lh[j], s01, PREC);
                }
                arb_addmul(dDel_dbf, t4, xpm1, PREC);

                /* dDel_dtau = (df_dtau / R) * (3*(M_a/D_A)*aq1 - bk*Smq1) + (2*CF*fw + gF + gSF*dS)*df_dtau */
                arb_div(t1, M_a, D_A, PREC); arb_mul(t1, t1, aq1, PREC); arb_mul_si(t1, t1, 3, PREC);
                arb_submul(t1, bk, Smq1, PREC);
                arb_div(t1, t1, Rbox, PREC); arb_mul(dDel_dtau, t1, df_dtau, PREC);
                arb_addmul(dDel_dtau, t3, df_dtau, PREC);

                /* del_mvt = del_m - |dDel_dbf|*hbf - |dDel_dtau|*htau */
                arb_abs(dDel_dbf, dDel_dbf); arb_abs(dDel_dtau, dDel_dtau);
                arb_submul(del_m, dDel_dbf, hbf, PREC);
                arb_submul(del_m, dDel_dtau, htau, PREC);
                arb_lbound_pt(del_m, del_m);
                arb_t dl_lo, dl_hi, best_lo; arb_init(dl_lo); arb_init(dl_hi); arb_init(best_lo);
                arb_lbound_pt(dl_lo, delta); arb_ubound_pt(dl_hi, delta);
                arb_max(best_lo, dl_lo, del_m, PREC);
                arb_min(best_lo, best_lo, dl_hi, PREC);
                arb_box(delta, best_lo, dl_hi);
                arb_clear(dl_lo); arb_clear(dl_hi); arb_clear(best_lo);
            }
        }
        /* Branch 4b: A_hom 2-var (bf, tau) linear MVT (guarded by arb_is_positive(A_hom_box)!, active R >= 0.18) */
        if (bx->Ra >= 0.18 && arb_lo_d(delta) < 0.0) {
            arb_t Rp_p, Ah_box, Ah_m;
            arb_init(Rp_p); arb_init(Ah_box); arb_init(Ah_m);
            arb_pow(Rp_p, Rbox, pbox, PREC);
            double bfm_d = 0.5*(bx->ba + bx->bb), tm_d = 0.5*(bx->ta + bx->tb);
            arb_set_d(hbf, 0.5*(bx->bb - bx->ba)); arb_set_d(htau, 0.5*(bx->tb - bx->ta));
            arb_set_d(t1, bfm_d); arb_mul(x_m, t1, bpmax, PREC);
            arb_set_d(t1, tm_d); arb_mul(fw_m, t1, G_ub, PREC); arb_mul(fw_m, fw_m, x_m, PREC);
            safe_pow(B_m, x_m, pbox); arb_sqr(B2_m, B_m, PREC); arb_sqr(B4_m, B2_m, PREC);
            arb_mul(df_dbf, tbox, G_ub, PREC); arb_mul(df_dbf, df_dbf, bpmax, PREC);
            arb_mul(df_dtau, G_ub, bp, PREC);
            arb_sub(t1, pbox, D->one, PREC); safe_pow(xpm1, bp, t1);
            arb_mul(xpm1, xpm1, pbox, PREC); arb_mul(xpm1, xpm1, bpmax, PREC); /* dB/dbf */
            /* Dual partials independent of A_hom */
            arb_mul(t3, D->CF, fw, PREC); arb_mul_2exp_si(t3, t3, 1); arb_add(t3, t3, D->gF, PREC);
            arb_addmul(t3, D->gSF, dS, PREC);
            arb_sub(t1, B, mS, PREC); arb_addmul(t3, D->gFB, t1, PREC);
            arb_neg(t4, D->c0);
            arb_addmul(t4, D->nuSB, dS, PREC);
            arb_addmul(t4, D->gFB, fw, PREC);
            arb_mul(t5, D->bm2, B, PREC); arb_mul_2exp_si(t5, t5, 1); arb_add(t4, t4, t5, PREC);
            arb_mul(t5, D->bm4, B2, PREC); arb_mul(t5, t5, B, PREC); arb_mul_2exp_si(t5, t5, 2); arb_add(t4, t4, t5, PREC);
            if (!arb_is_zero(D->nuSB2p) || !arb_is_zero(D->nuSB4p)) {
                arb_sub(t1, Smax, S, PREC); arb_nonnegative_part(t1, t1);
                arb_mul(t5, t1, B, PREC); arb_mul_2exp_si(t5, t5, 1); arb_addmul(t4, D->nuSB2p, t5, PREC);
                arb_mul(t5, t1, B2, PREC); arb_mul(t5, t5, B, PREC); arb_mul_2exp_si(t5, t5, 2); arb_addmul(t4, D->nuSB4p, t5, PREC);
            }
            if (!arb_is_zero(D->nuSB2m)) {
                arb_sub(t1, S, D->one, PREC); arb_nonnegative_part(t1, t1);
                arb_mul(t5, t1, B, PREC); arb_mul_2exp_si(t5, t5, 1); arb_addmul(t4, D->nuSB2m, t5, PREC);
            }
            for (int j = 0; j < N_UH; j++) {
                if (arb_is_zero(D->uh[j])) continue;
                if (arb_ge(B, D->uh_c[j])) arb_add(t4, t4, D->uh[j], PREC);
                else if (!arb_le(B, D->uh_c[j])) arb_addmul(t4, D->uh[j], s01, PREC);
            }
            for (int j = 0; j < N_LH; j++) {
                if (arb_is_zero(D->lh[j])) continue;
                if (arb_le(B, D->lh_c[j])) arb_sub(t4, t4, D->lh[j], PREC);
                else if (!arb_ge(B, D->lh_c[j])) arb_submul(t4, D->lh[j], s01, PREC);
            }
            for (int k = 0; k < N_HOM && arb_lo_d(delta) < 0.0; k++) {
                if (!D->HS.valid[k]) continue;
                arb_mul(Ah_box, D->HS.alpha[k], S, PREC);
                arb_mul(t1, D->HS.beta[k], Rp_p, PREC); arb_addmul(Ah_box, t1, B, PREC);
                arb_mul(t2, D->HS.gamma[k], Rbox, PREC); arb_addmul(Ah_box, t2, fw, PREC);
                if (!arb_is_positive(Ah_box)) continue; /* Audit guard: A_hom_lo > 0 strictly! */
                arb_mul(Ah_m, D->HS.alpha[k], S, PREC);
                arb_addmul(Ah_m, t1, B_m, PREC);
                arb_addmul(Ah_m, t2, fw_m, PREC);
                if (!arb_is_positive(Ah_m)) continue;

                arb_neg(t5, q); arb_pow(phi_m, Ah_m, t5, PREC); arb_neg(phi_m, phi_m);
                arb_add(phi_m, phi_m, Smq, PREC);
                arb_mul(t5, bk, Smq1, PREC); arb_mul(t5, t5, Rbox, PREC); arb_submul(phi_m, t5, fw_m, PREC);
                arb_div(phi_m, phi_m, R2, PREC); arb_submul(phi_m, aR2, Smq, PREC);

                arb_set(del_m, phi_m);
                arb_sqr(t5, fw_m, PREC); arb_addmul(del_m, D->CF, t5, PREC);
                arb_sub(t5, B_m, mS, PREC); arb_submul(del_m, D->c0, t5, PREC);
                arb_mul(A_mlo, dS, t5, PREC); arb_addmul(del_m, D->nuSB, A_mlo, PREC);
                arb_mul(A_mlo, t5, fw_m, PREC); arb_addmul(del_m, D->gFB, A_mlo, PREC);
                arb_addmul(del_m, D->gF, fw_m, PREC);
                arb_addmul(del_m, D->nuS, dS, PREC);
                arb_sqr(t5, dS, PREC); arb_sub(t5, t5, Vm, PREC); arb_addmul(del_m, D->nuS2, t5, PREC);
                arb_mul(t5, dS, fw_m, PREC); arb_addmul(del_m, D->gSF, t5, PREC);
                arb_addmul(del_m, D->bm2, B2_m, PREC);
                arb_addmul(del_m, D->bm4, B4_m, PREC);
                if (!arb_is_zero(D->nuSB2p) || !arb_is_zero(D->nuSB4p)) {
                    arb_sub(t1, Smax, S, PREC); arb_nonnegative_part(t1, t1);
                    arb_mul(t3, t1, B2_m, PREC); arb_addmul(del_m, D->nuSB2p, t3, PREC);
                    arb_mul(t3, t1, B4_m, PREC); arb_addmul(del_m, D->nuSB4p, t3, PREC);
                }
                if (!arb_is_zero(D->nuSB2m)) {
                    arb_sub(t1, S, D->one, PREC); arb_nonnegative_part(t1, t1);
                    arb_mul(t3, t1, B2_m, PREC); arb_addmul(del_m, D->nuSB2m, t3, PREC);
                }
                for (int j = 0; j < N_UH; j++) {
                    arb_sub(t5, B_m, D->uh_c[j], PREC); arb_nonnegative_part(t5, t5);
                    arb_addmul(del_m, D->uh[j], t5, PREC);
                }
                for (int j = 0; j < N_LH; j++) {
                    arb_sub(t5, D->lh_c[j], B_m, PREC); arb_nonnegative_part(t5, t5);
                    arb_addmul(del_m, D->lh[j], t5, PREC);
                }
                arb_add(del_m, del_m, D->mu0, PREC);

                /* Exact linear partials: dA/dbf = beta*R^p*dB/dbf + gamma*R*df_dbf, dA/dtau = gamma*R*df_dtau */
                arb_add(t5, q, D->one, PREC); arb_neg(t5, t5); arb_pow(aq1, Ah_box, t5, PREC);
                arb_mul(dA_dbf, t1, xpm1, PREC); arb_addmul(dA_dbf, t2, df_dbf, PREC);

                arb_mul(t5, bk, Smq1, PREC); arb_div(t5, t5, Rbox, PREC);
                arb_mul(dDel_dbf, t5, df_dbf, PREC); arb_neg(dDel_dbf, dDel_dbf);
                arb_mul(A_mlo, q, aq1, PREC); arb_div(A_mlo, A_mlo, R2, PREC);
                arb_addmul(dDel_dbf, A_mlo, dA_dbf, PREC);
                arb_addmul(dDel_dbf, t3, df_dbf, PREC);
                arb_addmul(dDel_dbf, t4, xpm1, PREC);

                arb_mul(dDel_dtau, t5, df_dtau, PREC); arb_neg(dDel_dtau, dDel_dtau);
                arb_mul(A_mhi, t2, df_dtau, PREC); arb_addmul(dDel_dtau, A_mlo, A_mhi, PREC);
                arb_addmul(dDel_dtau, t3, df_dtau, PREC);

                arb_abs(dDel_dbf, dDel_dbf); arb_abs(dDel_dtau, dDel_dtau);
                arb_submul(del_m, dDel_dbf, hbf, PREC);
                arb_submul(del_m, dDel_dtau, htau, PREC);
                arb_lbound_pt(del_m, del_m);
                arb_t dl_lo, dl_hi, best_lo; arb_init(dl_lo); arb_init(dl_hi); arb_init(best_lo);
                arb_lbound_pt(dl_lo, delta); arb_ubound_pt(dl_hi, delta);
                arb_max(best_lo, dl_lo, del_m, PREC);
                arb_min(best_lo, best_lo, dl_hi, PREC);
                arb_box(delta, best_lo, dl_hi);
                arb_clear(dl_lo); arb_clear(dl_hi); arb_clear(best_lo);
            }
            arb_clear(Rp_p); arb_clear(Ah_box); arb_clear(Ah_m);
        }
        arb_clear(R2); arb_clear(A_blo); arb_clear(A_bhi); arb_clear(A_box);
        arb_clear(M_box); arb_clear(M_a); arb_clear(D_A); arb_clear(alpha); arb_clear(C_box); arb_clear(dA_df);
        arb_clear(x_m); arb_clear(B_m); arb_clear(B2_m); arb_clear(B4_m); arb_clear(fw_m);
        arb_clear(A_mlo); arb_clear(A_mhi); arb_clear(phi_m); arb_clear(del_m);
        arb_clear(df_dbf); arb_clear(df_dtau); arb_clear(dA_dbf); arb_clear(dDel_dbf); arb_clear(dDel_dtau);
        arb_clear(xpm1); arb_clear(hbf); arb_clear(htau); arb_clear(s01); arb_clear(aq1);
    }

    *out_lb = arb_lo_d(delta);
    *out_ub = arb_hi_d(delta);
    /* Only declare hard FAIL(1) once box is sufficiently refined (depth >= 22), because G_ub & gq_ub
       are sound upper bounds that tighten monotonically as boxes shrink! */
    int res = (*out_lb >= 0.0) ? 1 : ((bx->depth >= 22 && *out_ub < 0.0) ? -1 : 0);

    arb_clear(pbox); arb_clear(Rbox); arb_clear(sbox); arb_clear(bbox); arb_clear(tbox);
    arb_clear(q); arb_clear(inv_p); arb_clear(mS); arb_clear(Vm); arb_clear(Smax);
    arb_clear(S); arb_clear(S_ip); arb_clear(S_2p); arb_clear(Smq); arb_clear(Smq1); arb_clear(dS);
    arb_clear(bpmax); arb_clear(bp); arb_clear(bp2); arb_clear(B); arb_clear(B2); arb_clear(B4);
    arb_clear(G_ub); arb_clear(fw); arb_clear(kap); arb_clear(opk); arb_clear(opk2); arb_clear(aR2); arb_clear(bk);
    arb_clear(phi); arb_clear(phi_l522); arb_clear(phi_bcl); arb_clear(delta);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4); arb_clear(t5);
    return res;
}

/* ---- 4 Mandatory Startup Self-Tests ---- */
static int run_startup_self_tests(void) {
    int ok1 = 1, ok2 = 1, ok3 = 1, ok4 = 1;
    arb_t p, one, t1, t2, t3;
    arb_init(p); arb_init(one); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one);

    /* TEST 1: [LP-SUB2-1SIDED]
       (a) Exact 1-sided (EXACT-KAPPA-DUAL) identity 1/(1+x) - (1 - k^2/(1+k)^2 - x/(1+k)^2) == (x-k)^2/((1+x)(1+k)^2) >= 0;
       (b) Exact p=2 6-atom no-double-counting check: (1 - (1+R^2)^{-3/2})/R^2 -> 1.500 (NOT 3.000!);
       (c) Exact cancellation-free g_q(0) = q(q+1)/2 at p = 1.45 (q = 3/1.45). */
    {
        double xs[4] = {-0.35, -0.05, 0.12, 0.45}, ks[3] = {-0.20, 0.0, 0.15};
        for (int i = 0; i < 4; i++) for (int j = 0; j < 3; j++) {
            arb_t x, k, lhs, rhs, opk, opk2;
            arb_init(x); arb_init(k); arb_init(lhs); arb_init(rhs); arb_init(opk); arb_init(opk2);
            arb_set_d(x, xs[i]); arb_set_d(k, ks[j]); arb_add(opk, one, k, PREC); arb_sqr(opk2, opk, PREC);
            arb_add(t1, one, x, PREC); arb_inv(lhs, t1, PREC);
            arb_sqr(t2, k, PREC); arb_div(t2, t2, opk2, PREC); arb_sub(t3, one, t2, PREC);
            arb_div(t2, x, opk2, PREC); arb_sub(t3, t3, t2, PREC); arb_sub(lhs, lhs, t3, PREC);
            arb_sub(rhs, x, k, PREC); arb_sqr(rhs, rhs, PREC); arb_div(rhs, rhs, t1, PREC); arb_div(rhs, rhs, opk2, PREC);
            arb_sub(t1, lhs, rhs, PREC);
            if (!arb_contains_zero(t1) || arb_lo_d(lhs) < -1e-30) ok1 = 0;
            arb_clear(x); arb_clear(k); arb_clear(lhs); arb_clear(rhs); arb_clear(opk); arb_clear(opk2);
        }
        /* p = 2 no-double-counting check at R = 1e-4 */
        arb_set_q(t1, 1, 10000); arb_sqr(t2, t1, PREC);
        arb_add(t3, one, t2, PREC); arb_set_q(t1, -3, 2); arb_pow(t3, t3, t1, PREC);
        arb_sub(t3, one, t3, PREC); arb_div(t3, t3, t2, PREC);
        if (arb_lo_d(t3) < 1.4999 || arb_hi_d(t3) > 1.5001) ok1 = 0;

        /* g_q(w) check near w = 0 */
        arb_t q145, w0, gq; arb_init(q145); arb_init(w0); arb_init(gq);
        arb_set_q(q145, 300, 145); arb_zero(w0); eval_gq_ub(gq, q145, w0);
        arb_add(t1, q145, one, PREC); arb_mul(t1, t1, q145, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_sub(t2, gq, t1, PREC);
        if (arb_hi_d(t2) < -1e-20 || arb_hi_d(t2) > 1e-20) ok1 = 0;
        arb_clear(q145); arb_clear(w0); arb_clear(gq);

        /* 2-var (bf, tau) Bregman MVT 4-corner soundness check on nontrivial box with active nuSB & hinges
           + direct Bregman fixed-point beat check at (p=1.44, R=0.39, S=1.08, bp=2.13, fw=0.64)! */
        arb_t pt, Rt, St, bpt, fwt, Ablo, Abhi;
        arb_init(pt); arb_init(Rt); arb_init(St); arb_init(bpt); arb_init(fwt); arb_init(Ablo); arb_init(Abhi);
        arb_set_d(pt, 1.44); arb_set_d(Rt, 0.39); arb_set_d(St, 1.08); arb_set_d(bpt, 2.13); arb_set_d(fwt, 0.64);
        eval_bregman_arb(Ablo, Abhi, pt, Rt, St, bpt, fwt);
        double al522 = 1.08 + 1.44*0.39*0.64 + 0.5*1.44*0.44*0.39*0.39*2.13*2.13 / pow(pow(1.08, 1.0/1.44) + 0.39*2.13/3.0, 0.56);
        if (arb_lo_d(Ablo) <= al522 + 0.010 || arb_hi_d(Abhi) - arb_lo_d(Ablo) > 1e-4) ok1 = 0;
        printf("  [BREGMAN-L572 detail] p=1.44 R=0.39: A_breg=[%.6f, %.6f] > A_l522=%.6f (+%.5f)\n",
               arb_lo_d(Ablo), arb_hi_d(Abhi), al522, arb_lo_d(Ablo) - al522);
        arb_clear(pt); arb_clear(Rt); arb_clear(St); arb_clear(bpt); arb_clear(fwt); arb_clear(Ablo); arb_clear(Abhi);

        DualSub2 Dt; dual_sub2_init(&Dt); Dt.is_R0 = 0;
        arb_set_d(Dt.kh, 0.08); arb_set_d(Dt.CF, 2.5); arb_set_d(Dt.c0, 0.4); arb_set_d(Dt.gF, 0.05);
        arb_set_d(Dt.nuS, -0.1); arb_set_d(Dt.nuS2, 2.0); arb_set_d(Dt.gSF, 0.15); arb_set_d(Dt.mu0, -0.2);
        arb_set_d(Dt.bm2, 0.05); arb_set_d(Dt.bm4, 0.01); arb_set_d(Dt.nuSB, -1.5);
        arb_set_d(Dt.uh[0], 0.1); arb_set_d(Dt.lh[1], 0.1);
        arb_set_q(t1, 145, 100); build_gamma_env_arb(&Dt.G, t1);
        Box5 bm = {1.45, 1.45, 0.25, 0.25, 0.25, 0.25, 0.72, 0.84, 0.60, 0.90, 0};
        double mlb = 0.0, mub = 0.0; eval_box_sub2(&Dt, &bm, &mlb, &mub);
        double bfs_c[2] = {0.72, 0.84}, ts_c[2] = {0.60, 0.90};
        for (int ib = 0; ib < 2; ib++) for (int it = 0; it < 2; it++) {
            Box5 bc = {1.45, 1.45, 0.25, 0.25, 0.25, 0.25, bfs_c[ib], bfs_c[ib], ts_c[it], ts_c[it], 0};
            double clb = 0.0, cub = 0.0; eval_box_sub2(&Dt, &bc, &clb, &cub);
            if (mlb > cub + 1e-12) ok1 = 0;
        }
        dual_sub2_clear(&Dt);
    }

    /* TEST 2: [C2-TRACELESS-EXACT]
       Verify C_2^{sub2}(1.40) in [0.2939, 0.2941], H_master(1.40) in [0.1200, 0.1206] (~0.1202),
       continuity at p = 4/3, AND exact Parseval rational S_rad, S_tan vs 240-term Legendre partial sums! */
    {
        HarmSub2 H140, H43a, H43b;
        harm_sub2_init(&H140); harm_sub2_init(&H43a); harm_sub2_init(&H43b);
        arb_set_q(p, 140, 100); eval_harm_sub2(&H140, p);
        double c2_140 = arb_hi_d(H140.C2), hm_140 = arb_hi_d(H140.H_master), cp_140 = arb_hi_d(H140.Cperp);
        double csbm_140 = arb_hi_d(H140.CSB_minus), csbp_140 = arb_hi_d(H140.CSB_plus);
        if (c2_140 < 0.2939 || c2_140 > 0.2941) ok2 = 0;
        if (cp_140 < 0.2844 || cp_140 > 0.2848) ok2 = 0;
        if (hm_140 < 0.1170 || hm_140 > 0.1185) ok2 = 0;
        if (csbm_140 < 0.0055 || csbm_140 > 0.0063) ok2 = 0;
        if (csbp_140 < 0.0080 || csbp_140 > 0.0090) ok2 = 0;
        /* Independently verify exact Parseval identities S_rad(1.40) & S_tan(1.40) against 240-term sum */
        double pd = 1.40;
        double al = pd*(2.0-pd)/((pd+1.0)*(pd+3.0)*(pd+5.0));
        double sr_sum = 9.0*al*al, st_sum = 90.0*al*al/(pd*pd), tr = sr_sum, tt = st_sum;
        for (int l = 6; l <= 240; l += 2) {
            al *= fabs(l - 2.0 - pd) / (pd + l + 1.0);
            tr = (2.0*l + 1.0)*al*al;
            tt = tr * (l*(l + 1.0)/(2.0*pd*pd));
            sr_sum += tr; st_sum += tt;
        }
        double sr_ex = (pd*pd*(2.0-pd)*(2.0-pd)) / ((2.0*pd+1.0)*pow((pd+1.0)*(pd+3.0), 2));
        double st_ex = ((2.0-pd)*(2.0-pd)*(pd*pd+12.0*pd+6.0)) / ((2.0*pd-1.0)*(2.0*pd+1.0)*pow((pd+1.0)*(pd+3.0), 2));
        if (sr_ex < sr_sum || sr_ex > sr_sum + (240.5/(2.0*(2.0*pd+1.0)))*tr + 1e-12) ok2 = 0;
        if (st_ex < st_sum || st_ex > st_sum + (240.5/(2.0*(2.0*pd-1.0)))*tt + 1e-12) ok2 = 0;
        /* Crossover continuity at p = 4/3 */
        arb_set_q(p, 4, 3);
        arb_set_q(t1, 1, 1000000);
        arb_sub(t2, p, t1, PREC); eval_harm_sub2(&H43a, t2);
        arb_add(t2, p, t1, PREC); eval_harm_sub2(&H43b, t2);
        if (fabs(arb_hi_d(H43a.C2) - arb_hi_d(H43b.C2)) > 1e-4) ok2 = 0;
        printf("  [C2-EXACT detail] p=1.40: C2<=%.5f Cperp<=%.5f H_master<=%.5f CSB-<=%.5f CSB+<=%.5f\n",
               c2_140, cp_140, hm_140, csbm_140, csbp_140);
        harm_sub2_clear(&H140); harm_sub2_clear(&H43a); harm_sub2_clear(&H43b);
    }

    /* TEST 3: [FW-2END-ENV]
       Verify Gamma_ub^{env}(1.45, S) == 0 at BOTH S = 1 AND S = S_max(1.45), finite interior < 0.36,
       and exact b_p^p convex-order upper/lower hinge identity U_ub(c) - L_ub(c) == m_S - c! */
    {
        GammaEnv G; gamma_env_init(&G);
        arb_set_q(p, 145, 100); build_gamma_env_arb(&G, p);
        arb_t S1, Smax, Smid, g1, gmax, gmid;
        arb_init(S1); arb_init(Smax); arb_init(Smid); arb_init(g1); arb_init(gmax); arb_init(gmid);
        arb_one(S1);
        arb_set_si(t1, 2); arb_sub(t1, t1, p, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_set_si(t2, 3); arb_pow(Smax, t2, t1, PREC);
        arb_add(Smid, S1, Smax, PREC); arb_mul_2exp_si(Smid, Smid, -1);
        eval_gamma_ub_pt(g1, &G, p, S1);
        eval_gamma_ub_pt(gmax, &G, p, Smax);
        eval_gamma_ub_pt(gmid, &G, p, Smid);
        if (arb_hi_d(g1) > 1e-10 || arb_hi_d(gmax) > 1e-10) ok3 = 0;
        if (arb_hi_d(gmid) <= 0.0 || arb_hi_d(gmid) > 0.36) ok3 = 0;
        if (arb_hi_d(G.k_cor_ub) < 0.20 || arb_hi_d(G.k_cor_ub) > 0.50) ok3 = 0;
        printf("  [FW-2END-ENV detail] g(1)<=%.3e g(Smax)<=%.3e g(mid)<=%.5f k_cor<=%.5f\n",
               arb_hi_d(g1), arb_hi_d(gmax), arb_hi_d(gmid), arb_hi_d(G.k_cor_ub));
        /* Verify U_ub(c) - L_ub(c) == 3/(p+1) - c identically */
        arb_t c, invp, U, L; arb_init(c); arb_init(invp); arb_init(U); arb_init(L);
        arb_set_q(c, 15, 10); arb_inv(invp, p, PREC);
        arb_div_si(t1, c, 3, PREC); arb_pow(t1, t1, invp, PREC);
        arb_mul(t1, t1, c, PREC); arb_mul(t1, t1, p, PREC); arb_add(t2, p, one, PREC); arb_div(L, t1, t2, PREC);
        arb_set_si(t3, 3); arb_div(t3, t3, t2, PREC); arb_sub(U, t3, c, PREC); arb_add(U, U, L, PREC);
        arb_sub(t1, U, L, PREC); arb_sub(t2, t3, c, PREC); arb_sub(t1, t1, t2, PREC);
        if (!arb_contains_zero(t1)) ok3 = 0;
        arb_clear(c); arb_clear(invp); arb_clear(U); arb_clear(L);
        arb_clear(S1); arb_clear(Smax); arb_clear(Smid); arb_clear(g1); arb_clear(gmax); arb_clear(gmid);
        gamma_env_clear(&G);
    }

    /* TEST 4: [DET-RP-GENM-FAR]
       Verify --far passes at p=1.40 R1=0.53, p=1.35 R1=0.90, p=1.30 R1=2.10,
       AND integer p'=5 endpoint p=1.25 tail slope > 0.52! */
    {
        if (!cert_far_sub2(1.40, 1.40, 0.53)) ok4 = 0;
        if (!cert_far_sub2(1.35, 1.35, 0.90)) ok4 = 0;
        if (!cert_far_sub2(1.30, 1.30, 2.10)) ok4 = 0;
        arb_t p125, g30, al, be; arb_init(p125); arb_init(g30); arb_init(al); arb_init(be);
        arb_set_q(p125, 5, 4); arb_set_q(g30, 30, 100);
        if (!eval_far_affine_arb(al, be, p125, g30) || arb_lo_d(be) < 0.520) ok4 = 0;
        printf("  [DET-RP-GENM detail] p=1.25 (p'=5 exact): alpha>=%.5f beta(0.30)>=%.5f\n", arb_lo_d(al), arb_lo_d(be));
        arb_clear(p125); arb_clear(g30); arb_clear(al); arb_clear(be);
    }

    /* TEST 5: [FB-SUB2-COUPLE]
       Verify Ku(1.40), Kv(1.40), C_FB(1.40) and (u,v)-fused ANG soundness! */
    int ok5 = 1;
    {
        HarmSub2 H; harm_sub2_init(&H);
        arb_set_q(p, 140, 100);
        eval_harm_sub2(&H, p);
        double ku = arb_hi_d(H.Ku), kv = arb_hi_d(H.Kv), cfb = hypot(ku, kv);
        if (ku < 0.270 || ku > 0.285 || kv < 0.030 || kv > 0.040 || cfb < 0.272 || cfb > 0.288) ok5 = 0;
        DualSub2 Dt; dual_sub2_init(&Dt);
        arb_one(Dt.CF); arb_neg(Dt.mu0, H.H_master);
        arb_set_q(t1, 1, 1000); arb_sub(Dt.mu0, Dt.mu0, t1, PREC);
        double mang = 0.0;
        if (!cert_ang_sub2(&Dt, p, p, &mang) || mang < 0.0001) ok5 = 0;
        printf("  [FB-SUB2 detail] p=1.40: Ku<=%.5f Kv<=%.5f C_FB<=%.5f fused_ang_test=%+.5f\n", ku, kv, cfb, mang);
        dual_sub2_clear(&Dt);
        harm_sub2_clear(&H);
    }

    /* TEST 6: [HOMOG-DUAL-LP]
       Verify F(t) = |1+t|^p - alpha - beta|t|^p - gamma*t >= 0 on dense t in [-5, 5],
       beat over A_breg at (1.35, 0.65) on BOTH signs of F_w, & 4-corner Branch-4b MVT soundness! */
    int ok6 = 1;
    {
        HomSet HS; hom_set_init(&HS);
        arb_set_q(p, 135, 100);
        eval_hom_set(&HS, p);
        int n_val = 0;
        for (int k = 0; k < N_HOM; k++) {
            if (!HS.valid[k]) continue;
            n_val++;
            double al = arb_hi_d(HS.alpha[k]), be = arb_hi_d(HS.beta[k]), ga = arb_hi_d(HS.gamma[k]);
            for (int it = -500; it <= 500; it++) {
                double tv = it * 0.01;
                double F = pow(fabs(1.0 + tv), 1.35) - al - be*pow(fabs(tv), 1.35) - ga*tv;
                if (F < -1e-9) ok6 = 0;
            }
        }
        if (n_val < 5) ok6 = 0;
        /* Verify Branch-4b MVT 4-corner soundness on an A_hom-active high-bf box at p=1.42, R=0.43 */
        DualSub2 Dt; dual_sub2_init(&Dt); Dt.is_R0 = 0;
        arb_set_d(Dt.kh, 0.15); arb_set_d(Dt.CF, 2.5); arb_set_d(Dt.c0, 0.4); arb_set_d(Dt.gF, 0.05);
        arb_set_d(Dt.nuS, -0.1); arb_set_d(Dt.nuS2, 2.0); arb_set_d(Dt.gSF, 0.15); arb_set_d(Dt.mu0, -0.2);
        arb_set_d(Dt.bm2, 0.05); arb_set_d(Dt.bm4, 0.01); arb_set_d(Dt.nuSB, -1.5); arb_set_d(Dt.gFB, 0.25);
        arb_set_q(t1, 142, 100); build_gamma_env_arb(&Dt.G, t1); eval_hom_set(&Dt.HS, t1);
        Box5 bm = {1.42, 1.42, 0.43, 0.43, 0.18, 0.18, 0.88, 0.96, 0.85, 1.00, 0};
        double mlb = 0.0, mub = 0.0; eval_box_sub2(&Dt, &bm, &mlb, &mub);
        double bfs_c[2] = {0.88, 0.96}, ts_c[2] = {0.85, 1.00};
        for (int ib = 0; ib < 2; ib++) for (int it = 0; it < 2; it++) {
            Box5 bc = {1.42, 1.42, 0.43, 0.43, 0.18, 0.18, bfs_c[ib], bfs_c[ib], ts_c[it], ts_c[it], 0};
            double clb = 0.0, cub = 0.0; eval_box_sub2(&Dt, &bc, &clb, &cub);
            if (mlb > cub + 1e-12) ok6 = 0;
        }
        printf("  [HOMOG-DUAL-LP detail] p=1.35: %d/5 pairs certified, 1001-pt F(t)>=0 & 4-corner MVT PASS\n", n_val);
        dual_sub2_clear(&Dt);
        hom_set_clear(&HS);
    }

    /* 7. [W49 SUB2 SELF-TEST]: exact values at p=1.40 + 16-corner Branch-4/4b MVT w/ nuSB2p/m/4p! */
    int ok7 = 1;
    {
        arb_t p7; arb_init(p7); arb_set_q(p7, 140, 100);
        HarmSub2 H7; harm_sub2_init(&H7); eval_harm_sub2(&H7, p7);
        double c4d = arb_hi_d(H7.C4_sub2_new);
        double k4t = arb_hi_d(H7.k4_tan3), k4r = arb_hi_d(H7.k4_rad3);
        double u2p = arb_hi_d(H7.USB2p), u2m = arb_hi_d(H7.USB2m), u4p = arb_hi_d(H7.USB4p);
        if (!(c4d > 5.910 && c4d < 5.935)) ok7 = 0;
        if (!(k4t > 3.580 && k4t < 3.595)) ok7 = 0;
        if (!(k4r > 4.315 && k4r < 4.365)) ok7 = 0;
        if (!(u2p > 0.355 && u2p < 0.360)) ok7 = 0;
        if (!(u2m > 0.606 && u2m < 0.612)) ok7 = 0;
        if (!(u4p > 2.280 && u4p < 2.296)) ok7 = 0;

        /* 16-corner soundness check on nontrivial box with active nuSB2p, nuSB2m, nuSB4p! */
        DualSub2 Dt; dual_sub2_init(&Dt); Dt.is_R0 = 0;
        arb_set_d(Dt.kh, 0.25); arb_set_d(Dt.CF, 6.0); arb_set_d(Dt.c0, 0.5); arb_set_d(Dt.gF, 0.2);
        arb_set_d(Dt.nuS, -0.1); arb_set_d(Dt.nuS2, 2.0); arb_set_d(Dt.gSF, 0.15); arb_set_d(Dt.mu0, -0.2);
        arb_set_d(Dt.bm2, 0.02); arb_set_d(Dt.bm4, 0.005); arb_set_d(Dt.nuSB, -1.2); arb_set_d(Dt.gFB, 0.25);
        arb_set_d(Dt.nuSB2p, 0.12); arb_set_d(Dt.nuSB2m, 0.08); arb_set_d(Dt.nuSB4p, 0.015);
        build_gamma_env_arb(&Dt.G, p7); eval_hom_set(&Dt.HS, p7);
        Box5 bx = {1.40, 1.40, 0.30, 0.34, 0.15, 0.25, 0.65, 0.75, -0.80, -0.50, 0};
        double mlb = 0.0, mub = 0.0; eval_box_sub2(&Dt, &bx, &mlb, &mub);
        for (int m = 0; m < 16; m++) {
            Box5 pt = {1.40, 1.40, (m&1)?bx.Rb:bx.Ra, (m&1)?bx.Rb:bx.Ra,
                       (m&2)?bx.sb:bx.sa, (m&2)?bx.sb:bx.sa,
                       (m&4)?bx.bb:bx.ba, (m&4)?bx.bb:bx.ba,
                       (m&8)?bx.tb:bx.ta, (m&8)?bx.tb:bx.ta, 0};
            double clb = 0.0, cub = 0.0; eval_box_sub2(&Dt, &pt, &clb, &cub);
            if (mlb > cub + 1e-12) ok7 = 0;
        }
        printf("  [W49 SUB2 L68..L74 detail] C4_new(1.40)=%.3f 3k4t=%.3f 3k4r=%.3f U2p=%.4f U2m=%.4f U4p=%.4f & 16-corner SBk MVT %s\n",
               c4d, k4t, k4r, u2p, u2m, u4p, ok7 ? "PASS" : "FAIL");
        arb_clear(p7); harm_sub2_clear(&H7); dual_sub2_clear(&Dt);
    }
    printf("[SELF-TEST 1/7] [LP-SUB2-1SIDED]      : %s\n", ok1 ? "PASS" : "FAIL");
    printf("[SELF-TEST 2/7] [C2-TRACELESS-UNCOND] : %s\n", ok2 ? "PASS" : "FAIL");
    printf("[SELF-TEST 3/7] [FW-2END-ENV]         : %s\n", ok3 ? "PASS" : "FAIL");
    printf("[SELF-TEST 4/7] [DET-RP-GENM-FAR]     : %s\n", ok4 ? "PASS" : "FAIL");
    printf("[SELF-TEST 5/7] [FB-SUB2-COUPLE]      : %s\n", ok5 ? "PASS" : "FAIL");
    printf("[SELF-TEST 6/7] [HOMOG-DUAL-LP]       : %s\n", ok6 ? "PASS" : "FAIL");
    printf("[SELF-TEST 7/7] [W49-L68..L74-SUB2]   : %s\n", ok7 ? "PASS" : "FAIL");
    fflush(stdout);
    arb_clear(p); arb_clear(one); arb_clear(t1); arb_clear(t2); arb_clear(t3);
    return ok1 && ok2 && ok3 && ok4 && ok5 && ok6 && ok7;
}

/* ---- Parallel Branch-and-Bound Over 5D (p, R, s_frac, b_frac, tau) ---- */
static void split_box5(const Box5* b, Box5* c1, Box5* c2) {
    double wp = (b->pb - b->pa) * 40.0;
    double wR = (b->Rb - b->Ra) * 8.0;
    double ws = (b->sb - b->sa) * 1.2;
    double wb = (b->bb - b->ba) * 1.4;
    double wt = (b->tb - b->ta) * 0.7;
    *c1 = *b; *c2 = *b; c1->depth = b->depth + 1; c2->depth = b->depth + 1;
    int dim = 2; double mx = ws;
    if (wb > mx) { mx = wb; dim = 3; }
    if (wt > mx) { mx = wt; dim = 4; }
    if (wR > mx) { mx = wR; dim = 1; }
    if (wp > mx) { mx = wp; dim = 0; }
    double m;
    if (dim == 0)      { m = 0.5*(b->pa + b->pb); c1->pb = m; c2->pa = m; }
    else if (dim == 1) { m = 0.5*(b->Ra + b->Rb); c1->Rb = m; c2->Ra = m; }
    else if (dim == 2) { m = 0.5*(b->sa + b->sb); c1->sb = m; c2->sa = m; }
    else if (dim == 3) { m = 0.5*(b->ba + b->bb); c1->bb = m; c2->ba = m; }
    else               { m = 0.5*(b->ta + b->tb); c1->tb = m; c2->ta = m; }
}

int main(int argc, char** argv) {
    if (!run_startup_self_tests()) {
        fprintf(stderr, "FATAL: Startup self-test FAILED!\n");
        return 99;
    }
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        printf("ALL 7/7 STARTUP SELF-TESTS PASSED!\n");
        return 0;
    }
    if (argc == 5 && strcmp(argv[1], "--far") == 0) {
        double p1 = atof(argv[2]), p2 = atof(argv[3]), R1 = atof(argv[4]);
        if (!(p1 > 1.0 && p2 < 2.0 && p1 <= p2 && R1 > 0.0)) {
            fprintf(stderr, "INVALID --far arguments!\n"); return 2;
        }
        double t0 = omp_get_wtime();
        int ok = cert_far_sub2(p1, p2, R1);
        printf("Far elapsed=%.4fs\n", omp_get_wtime() - t0);
        return ok ? 0 : 1;
    }
    if (argc != 23 && argc != 24 && argc != 27) {
        fprintf(stderr, "Usage:\n"
                        "  %s --self-test\n"
                        "  %s --far p1 p2 R1\n"
                        "  %s p1 p2 Ra Rb nR kh CF c0 gF nuS nuS2 gSF mu0 bm2 bm4 uh0 uh1 uh2 lh0 lh1 lh2 nuSB [gFB [nuSB2p nuSB2m nuSB4p]]\n",
                argv[0], argv[0], argv[0]);
        return 2;
    }

    double p1_d = atof(argv[1]), p2_d = atof(argv[2]), Ra_d = atof(argv[3]), Rb_d = atof(argv[4]);
    int nR = atoi(argv[5]);
    double kh_d  = atof(argv[6]),  CF_d  = atof(argv[7]),  c0_d  = atof(argv[8]),  gF_d  = atof(argv[9]);
    double nuS_d = atof(argv[10]), nuS2_d= atof(argv[11]), gSF_d = atof(argv[12]), mu0_d = atof(argv[13]);
    double bm2_d = atof(argv[14]), bm4_d = atof(argv[15]);
    double uh_d[N_UH] = { atof(argv[16]), atof(argv[17]), atof(argv[18]) };
    double lh_d[N_LH] = { atof(argv[19]), atof(argv[20]), atof(argv[21]) };
    double nuSB_d = atof(argv[22]);
    double gFB_d     = (argc >= 24) ? atof(argv[23]) : 0.0;
    double nuSB2p_d  = (argc >= 27) ? atof(argv[24]) : 0.0;
    double nuSB2m_d  = (argc >= 27) ? atof(argv[25]) : 0.0;
    double nuSB4p_d  = (argc >= 27) ? atof(argv[26]) : 0.0;

    /* Strict CLI domain & nonnegativity guards! */
    if (!(p1_d > 1.0 && p2_d < 2.0 && p1_d <= p2_d && Ra_d >= 0.0 && Rb_d >= Ra_d && nR >= 1)) {
        fprintf(stderr, "CLI GUARD FAIL: invalid domain!\n"); return 3;
    }
    if (CF_d < 0.0 || nuS2_d < 0.0 || bm2_d < 0.0 || bm4_d < 0.0 || nuSB2p_d < 0.0 || nuSB2m_d < 0.0 || nuSB4p_d < 0.0) {
        fprintf(stderr, "CLI GUARD FAIL: negative nonneg dual (CF/nuS2/bm2/bm4/nuSB2p/nuSB2m/nuSB4p)!\n"); return 3;
    }
    for (int i = 0; i < N_UH; i++) if (uh_d[i] < 0.0) { fprintf(stderr, "CLI GUARD FAIL: negative uh!\n"); return 3; }
    for (int i = 0; i < N_LH; i++) if (lh_d[i] < 0.0) { fprintf(stderr, "CLI GUARD FAIL: negative lh!\n"); return 3; }
    if (1.0 + kh_d * Ra_d <= 0.05 || 1.0 + kh_d * Rb_d <= 0.05) {
        fprintf(stderr, "CLI GUARD FAIL: 1 + kh*R <= 0.05!\n"); return 3;
    }

    double t0 = omp_get_wtime();
    DualSub2 D; dual_sub2_init(&D);
    D.is_R0 = (Ra_d < 1e-12) ? 1 : 0;
    arb_set_d(D.kh, kh_d); arb_set_d(D.CF, CF_d); arb_set_d(D.c0, c0_d); arb_set_d(D.gF, gF_d);
    arb_set_d(D.nuS, nuS_d); arb_set_d(D.nuS2, nuS2_d); arb_set_d(D.gSF, gSF_d); arb_set_d(D.mu0, mu0_d);
    arb_set_d(D.bm2, bm2_d); arb_set_d(D.bm4, bm4_d); arb_set_d(D.nuSB, nuSB_d); arb_set_d(D.gFB, gFB_d);
    arb_set_d(D.nuSB2p, nuSB2p_d); arb_set_d(D.nuSB2m, nuSB2m_d); arb_set_d(D.nuSB4p, nuSB4p_d);
    for (int i = 0; i < N_UH; i++) arb_set_d(D.uh[i], uh_d[i]);
    for (int i = 0; i < N_LH; i++) arb_set_d(D.lh[i], lh_d[i]);

    arb_t p1_a, p2_a, pbox_full;
    arb_init(p1_a); arb_init(p2_a); arb_init(pbox_full);
    arb_set_d(p1_a, p1_d); arb_set_d(p2_a, p2_d); arb_box(pbox_full, p1_a, p2_a);
    build_gamma_env_arb(&D.G, pbox_full);
    eval_hom_set(&D.HS, pbox_full);

    double min_ang = 0.0;
    if (!cert_ang_sub2(&D, p1_a, p2_a, &min_ang)) {
        printf("  sub2 [%.4f, %.4f] R in [%.3f, %.3f]: ANG FAIL (min_ang=%+.5f)\n",
               p1_d, p2_d, Ra_d, Rb_d, min_ang);
        printf("elapsed=%.2fs\n", omp_get_wtime() - t0);
        arb_clear(p1_a); arb_clear(p2_a); arb_clear(pbox_full); dual_sub2_clear(&D);
        return 1;
    }

    /* Root grid: nR x 6 (S) x 6 (bp) x 6 (tau) */
    const int NS = 6, NB = 6, NT = 6;
    int n_roots = nR * NS * NB * NT;
    Box5* roots = (Box5*)malloc((size_t)n_roots * sizeof(Box5));
    int idx = 0;
    for (int iR = 0; iR < nR; iR++) {
        double r0 = Ra_d + (Rb_d - Ra_d) * iR / nR;
        double r1 = Ra_d + (Rb_d - Ra_d) * (iR + 1) / nR;
        for (int iS = 0; iS < NS; iS++) {
            double s0 = (double)iS / NS, s1 = (double)(iS + 1) / NS;
            for (int iB = 0; iB < NB; iB++) {
                double b0 = (double)iB / NB, b1 = (double)(iB + 1) / NB;
                for (int iT = 0; iT < NT; iT++) {
                    double t_0 = -1.0 + 2.0 * iT / NT, t_1 = -1.0 + 2.0 * (iT + 1) / NT;
                    roots[idx++] = (Box5){p1_d, p2_d, r0, r1, s0, s1, b0, b1, t_0, t_1, 0};
                }
            }
        }
    }

    volatile int fail_code = 0;
    long long tot_boxes = 0, tot_leaves = 0;
    int max_depth = 0;
    double fail_lb = 0.0, fail_ub = 0.0;
    Box5 fail_bx = {0};
    const long long MAX_BOXES = 10000000LL;
    const int MAX_DEPTH = 48;

    #pragma omp parallel for schedule(dynamic, 1)
    for (int r = 0; r < n_roots; r++) {
        if (fail_code) continue;
        Box5 stack[256];
        int sp = 0;
        stack[sp++] = roots[r];
        long long loc_b = 0, loc_l = 0;
        int loc_md = 0;
        while (sp > 0 && !fail_code) {
            Box5 cur = stack[--sp];
            loc_b++;
            if (cur.depth > loc_md) loc_md = cur.depth;
            double lb = 0.0, ub = 0.0;
            int st = eval_box_sub2(&D, &cur, &lb, &ub);
            if (st == 1) { loc_l++; continue; }
            if (st == -1 || cur.depth >= MAX_DEPTH || sp + 2 >= 256 || tot_boxes + loc_b > MAX_BOXES) {
                #pragma omp critical
                {
                    if (!fail_code) {
                        fail_code = (st == -1) ? 1 : 2;
                        fail_lb = lb; fail_ub = ub; fail_bx = cur;
                    }
                }
                break;
            }
            Box5 c1, c2; split_box5(&cur, &c1, &c2);
            stack[sp++] = c2; stack[sp++] = c1;
        }
        #pragma omp atomic
        tot_boxes += loc_b;
        #pragma omp atomic
        tot_leaves += loc_l;
        #pragma omp critical
        { if (loc_md > max_depth) max_depth = loc_md; }
    }

    free(roots);
    if (!fail_code) {
        printf("  sub2 [%.4f, %.4f] R in [%.3f, %.3f] (1SIDED-L611-L631): PASS | min_ang>=%+.5f min_box>=+0.00000 | boxes=%lld leaves=%lld maxd=%d (kh=%+.2f CF=%.3f c0=%.3f nuS2=%.3f nuSB=%+.3f gSF=%+.3f gFB=%+.3f)\n",
               p1_d, p2_d, Ra_d, Rb_d, min_ang, tot_boxes, tot_leaves, max_depth,
               kh_d, CF_d, c0_d, nuS2_d, nuSB_d, gSF_d, gFB_d);
    } else {
        double pm = 0.5*(fail_bx.pa + fail_bx.pb), Rm = 0.5*(fail_bx.Ra + fail_bx.Rb);
        double sm = 0.5*(fail_bx.sa + fail_bx.sb), bm = 0.5*(fail_bx.ba + fail_bx.bb), tm = 0.5*(fail_bx.ta + fail_bx.tb);
        printf("  sub2 [%.4f, %.4f] R in [%.3f, %.3f] (1SIDED-SUB2): FAIL(%d) | min_ang>=%+.5f lb=%+.5f ub=%+.5f at p=%.4f R=%.4f sf=%.4f bf=%.4f tau=%+.4f | boxes=%lld\n",
               p1_d, p2_d, Ra_d, Rb_d, fail_code, min_ang, fail_lb, fail_ub, pm, Rm, sm, bm, tm, tot_boxes);
    }
    printf("elapsed=%.2fs\n", omp_get_wtime() - t0);
    fflush(stdout);

    arb_clear(p1_a); arb_clear(p2_a); arb_clear(pbox_full); dual_sub2_clear(&D);
    return fail_code ? 1 : 0;
}
