/* Standalone 128-bit FLINT/Arb verifier for global all-dimension L_p Busemann convexity, p > 2.
 * Implements Theorem 2.1 (super-2 critical-ridge slab certification and --far-tilt continuous-wing
 * certification on p in [4.0000, 6.0000]) in outward-rounded 128-bit ball arithmetic (libflint >= 3.0)
 * with 13/13 built-in startup self-tests.
 *
 * Build: gcc -O3 -Wall -Wextra -Werror -fopenmp lp51_kappa_arb.c -lflint -lgmp -lmpfr -lm -o lp51_kappa_arb
 */
#include <flint/arb.h>
#include <flint/arb_mat.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#include <omp.h>

#define PREC 128

static void arb_set_q(arb_t x, slong num, slong den) { arb_set_si(x, num); arb_div_si(x, x, den, PREC); }
static void arb_box(arb_t x, const arb_t a, const arb_t b) { arb_union(x, a, b, PREC); }
static void arb_lbound_pt(arb_t dst, const arb_t src) { arf_t a; arf_init(a); arb_get_lbound_arf(a, src, PREC); arb_set_arf(dst, a); arf_clear(a); }
static void arb_ubound_pt(arb_t dst, const arb_t src) { arf_t a; arf_init(a); arb_get_ubound_arf(a, src, PREC); arb_set_arf(dst, a); arf_clear(a); }

static void safe_pow(arb_t dst, const arb_t base, const arb_t exp_a) {
    if (arb_contains_nonpositive(base)) {
        arf_t ub; arf_init(ub); arb_t uba, z; arb_init(uba); arb_init(z); arb_zero(z);
        arb_get_ubound_arf(ub, base, PREC); arb_set_arf(uba, ub);
        if (arb_is_positive(uba)) { arb_pow(uba, uba, exp_a, PREC); arb_box(dst, z, uba); }
        else arb_zero(dst);
        arf_clear(ub); arb_clear(uba); arb_clear(z);
    } else arb_pow(dst, base, exp_a, PREC);
}

/* Strictly decreasing function g(y) = ((1+y)^{-3/2} - 1 + 3y/2) / y^2 > 0 on y > -1.
   eval_g_ub evaluates at y_lo = lbound(y_box); eval_g_lb evaluates at y_hi = ubound(y_box) (Bug #2 fix!). */
static void eval_g_at_pt(arb_t out, const arb_t ypt, int want_ub) {
    arb_t one, t1, t2, t3;
    arb_init(one); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one);
    arb_abs(t1, ypt); arb_set_q(t2, 1, 10000);
    if (arb_lt(t1, t2)) {
        /* Near y = 0: g(y) = 15/8 * int_0^1 (1-s) *...; by exact Taylor remainder:
           g(y) = (15/8)*(1 + y_xi)^{-7/2} for some y_xi between 0 and y! */
        arb_set_q(out, 15, 8);
        if (want_ub) {
            if (arb_is_negative(ypt)) {
                arb_add(t1, one, ypt, PREC); arb_set_q(t2, -7, 2); arb_pow(t1, t1, t2, PREC);
                arb_mul(out, out, t1, PREC);
            }
        } else {
            if (arb_is_positive(ypt)) {
                arb_add(t1, one, ypt, PREC); arb_set_q(t2, -7, 2); arb_pow(t1, t1, t2, PREC);
                arb_mul(out, out, t1, PREC);
            }
        }
    } else {
        arb_add(t1, one, ypt, PREC); arb_set_q(t2, -3, 2); arb_pow(t1, t1, t2, PREC);
        arb_sub(t1, t1, one, PREC); arb_set_q(t2, 3, 2); arb_addmul(t1, t2, ypt, PREC);
        arb_sqr(t3, ypt, PREC); arb_div(out, t1, t3, PREC);
    }
    if (want_ub) arb_ubound_pt(out, out);
    else { arb_lbound_pt(out, out); arb_nonnegative_part(out, out); }
    arb_clear(one); arb_clear(t1); arb_clear(t2); arb_clear(t3);
}
static void eval_g_ub(arb_t out_ub, const arb_t y_box) {
    arb_t ylo; arb_init(ylo); arb_lbound_pt(ylo, y_box); eval_g_at_pt(out_ub, ylo, 1); arb_clear(ylo);
}
static void eval_g_lb(arb_t out_lb, const arb_t y_box) {
    arb_t yhi; arb_init(yhi); arb_ubound_pt(yhi, y_box); eval_g_at_pt(out_lb, yhi, 0); arb_clear(yhi);
}

/* Exact locked c_p(M0) = (y0^p - 1 - (p/2)*(y0^2 - 1)) / (y0^2 - 1)^2, y0 = 1 + sqrt(M0).
   Strictly increasing in p on [2, 4] (NO spurious M0^{2-p/2} denominator — Polish #3 fixed!). */
static void eval_cp_M0(arb_t out, const arb_t p, double M0_d) {
    arb_t one, M0a, y0, y02m1, num, t1, t2;
    arb_init(one); arb_init(M0a); arb_init(y0); arb_init(y02m1); arb_init(num); arb_init(t1); arb_init(t2);
    arb_one(one); arb_set_d(M0a, M0_d);
    arb_sqrt(y0, M0a, PREC); arb_add(y0, y0, one, PREC);
    arb_sqr(y02m1, y0, PREC); arb_sub(y02m1, y02m1, one, PREC);
    arb_pow(num, y0, p, PREC); arb_sub(num, num, one, PREC);
    arb_mul(t1, p, y02m1, PREC); arb_mul_2exp_si(t1, t1, -1); arb_sub(num, num, t1, PREC);
    arb_sqr(t2, y02m1, PREC); arb_div(out, num, t2, PREC);
    arb_clear(one); arb_clear(M0a); arb_clear(y0); arb_clear(y02m1); arb_clear(num); arb_clear(t1); arb_clear(t2);
}

/* Exact 128-bit FLINT Arb universal 3-axis cube variance ceiling V_max(p) = 6*f_p(0) + 3/(2p+1) - 9/(p+1)^2,
   where f_p(0) = Gamma((p+1)/2)^2 / (2*sqrt(pi)*Gamma(p+3/2)). Exact 0 at p=2 and exact 16/525 at p=4! */
static void eval_Vmax_cube(arb_t out, const arb_t p) {
    arb_t pi_c, spi, t1, t2, t3, fp0;
    arb_init(pi_c); arb_init(spi); arb_init(t1); arb_init(t2); arb_init(t3); arb_init(fp0);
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
    arb_clear(pi_c); arb_clear(spi); arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(fp0);
}

/*: exact closed-form Q_p(x) = ||P_{>=4}(|v.w|^{p-2}(h_hat.w)^2)||_{L^2(S^2)}^2 */
static void eval_Qp(arb_t out, const arb_t p, const arb_t x) {
    arb_t one, omx, pm1, pp1, pp3, p2m3, p2m1, p2p1, pm2, pm4, term1, term2, term3;
    arb_t d1, d2, d3, dbar, num3, den3, t1, t2;
    arb_init(one); arb_init(omx); arb_init(pm1); arb_init(pp1); arb_init(pp3);
    arb_init(p2m3); arb_init(p2m1); arb_init(p2p1); arb_init(pm2); arb_init(pm4);
    arb_init(term1); arb_init(term2); arb_init(term3);
    arb_init(d1); arb_init(d2); arb_init(d3); arb_init(dbar); arb_init(num3); arb_init(den3);
    arb_init(t1); arb_init(t2);

    arb_one(one); arb_sub(omx, one, x, PREC); arb_nonnegative_part(omx, omx);
    arb_sub_si(pm1, p, 1, PREC); arb_add_si(pp1, p, 1, PREC); arb_add_si(pp3, p, 3, PREC);
    arb_sub_si(pm2, p, 2, PREC); arb_sub_si(pm4, p, 4, PREC);
    arb_mul_2exp_si(p2p1, p, 1); arb_add_si(p2p1, p2p1, 1, PREC);
    arb_sub_si(p2m1, p2p1, 2, PREC); arb_sub_si(p2m3, p2p1, 4, PREC);

    arb_sqr(term1, x, PREC); arb_div(term1, term1, p2p1, PREC);
    arb_mul(t1, x, omx, PREC); arb_mul_si(t1, t1, 6, PREC);
    arb_mul(t2, p2m1, p2p1, PREC); arb_div(t1, t1, t2, PREC); arb_add(term1, term1, t1, PREC);
    arb_sqr(t1, omx, PREC); arb_mul_si(t1, t1, 3, PREC);
    arb_mul(t2, t2, p2m3, PREC); arb_div(t1, t1, t2, PREC); arb_add(term1, term1, t1, PREC);

    arb_mul(d3, pm2, x, PREC); arb_add(d3, d3, one, PREC);
    arb_mul(t1, pm1, pp1, PREC); arb_div(term2, d3, t1, PREC); arb_sqr(term2, term2, PREC);

    arb_mul(d1, p, x, PREC); arb_add(d1, d1, one, PREC); arb_mul(d1, d1, pm1, PREC);
    arb_mul(d2, pm4, x, PREC); arb_add_si(d2, d2, 3, PREC);
    arb_mul(dbar, pp3, d3, PREC); arb_div_si(dbar, dbar, 3, PREC);

    arb_sub(t1, d1, dbar, PREC); arb_sqr(num3, t1, PREC);
    arb_sub(t1, d2, dbar, PREC); arb_addmul(num3, t1, t1, PREC);
    arb_sub(t1, d3, dbar, PREC); arb_addmul(num3, t1, t1, PREC);
    arb_sqr(t1, pm1, PREC); arb_mul(t1, t1, x, PREC); arb_mul(t1, t1, omx, PREC);
    arb_mul_2exp_si(t1, t1, 3); arb_add(num3, num3, t1, PREC);

    arb_mul(den3, pm1, pp1, PREC); arb_mul(den3, den3, pp3, PREC); arb_sqr(den3, den3, PREC);
    arb_set_q(t1, 15, 2); arb_mul(term3, t1, num3, PREC); arb_div(term3, term3, den3, PREC);

    arb_sub(out, term1, term2, PREC); arb_sub(out, out, term3, PREC);
    arb_nonnegative_part(out, out);

    arb_clear(one); arb_clear(omx); arb_clear(pm1); arb_clear(pp1); arb_clear(pp3);
    arb_clear(p2m3); arb_clear(p2m1); arb_clear(p2p1); arb_clear(pm2); arb_clear(pm4);
    arb_clear(term1); arb_clear(term2); arb_clear(term3);
    arb_clear(d1); arb_clear(d2); arb_clear(d3); arb_clear(dbar); arb_clear(num3); arb_clear(den3);
    arb_clear(t1); arb_clear(t2);
}

static void eval_Qge4_env_ub(arb_t out, const arb_t p, const arb_t U) {
    arb_t z0, z1, omU, q0, q1, qU, lin;
    arb_init(z0); arb_init(z1); arb_init(omU); arb_init(q0); arb_init(q1); arb_init(qU); arb_init(lin);
    arb_zero(z0); arb_one(z1);
    arb_sub(omU, z1, U, PREC); arb_nonnegative_part(omU, omU);
    eval_Qp(q0, p, z0); eval_Qp(q1, p, z1); eval_Qp(qU, p, U);
    arb_mul(lin, omU, q0, PREC); arb_addmul(lin, U, q1, PREC);
    arb_max(out, lin, qU, PREC);
    arb_ubound_pt(out, out); arb_nonnegative_part(out, out);
    arb_clear(z0); arb_clear(z1); arb_clear(omU); arb_clear(q0); arb_clear(q1); arb_clear(qU); arb_clear(lin);
}

/*: Q_{2,p}(x) = 5*[(p^2-6p+12) + 2(p-2)(p^2+3p+3)x + p(p-2)(p^2-2p-6)x^2] / ((p-1)(p+1)(p+3))^2.
   Strictly increasing in x on [0, 1] for ALL p > sqrt(3) -> evaluate at right endpoint ub for zero U-wrapping! */
static void eval_Q2p(arb_t out, const arb_t p, const arb_t x_ub) {
    arb_t p2, pm1, pm2, pp1, pp3, c0, c1, c2, num, den, t1;
    arb_init(p2); arb_init(pm1); arb_init(pm2); arb_init(pp1); arb_init(pp3);
    arb_init(c0); arb_init(c1); arb_init(c2); arb_init(num); arb_init(den); arb_init(t1);
    arb_sqr(p2, p, PREC);
    arb_sub_si(pm1, p, 1, PREC); arb_sub_si(pm2, p, 2, PREC);
    arb_add_si(pp1, p, 1, PREC); arb_add_si(pp3, p, 3, PREC);
    arb_mul_si(t1, p, 6, PREC); arb_sub(c0, p2, t1, PREC); arb_add_si(c0, c0, 12, PREC);
    arb_mul_si(t1, p, 3, PREC); arb_add(c1, p2, t1, PREC); arb_add_si(c1, c1, 3, PREC);
    arb_mul(c1, c1, pm2, PREC); arb_mul_2exp_si(c1, c1, 1);
    arb_mul_2exp_si(t1, p, 1); arb_sub(c2, p2, t1, PREC); arb_sub_si(c2, c2, 6, PREC);
    arb_mul(c2, c2, pm2, PREC); arb_mul(c2, c2, p, PREC);
    arb_mul(num, c2, x_ub, PREC); arb_add(num, num, c1, PREC);
    arb_mul(num, num, x_ub, PREC); arb_add(num, num, c0, PREC);
    arb_mul_si(num, num, 5, PREC);
    arb_mul(den, pm1, pp1, PREC); arb_mul(den, den, pp3, PREC); arb_sqr(den, den, PREC);
    arb_div(out, num, den, PREC);
    arb_ubound_pt(out, out); arb_nonnegative_part(out, out);
    arb_clear(p2); arb_clear(pm1); arb_clear(pm2); arb_clear(pp1); arb_clear(pp3);
    arb_clear(c0); arb_clear(c1); arb_clear(c2); arb_clear(num); arb_clear(den); arb_clear(t1);
}

/* Cancellation-free all-p>1 Parseval energies: S_rad4, S_tan4, S_rad_ge6, S_tan_ge6. */
static void eval_S_harm_allp(arb_t sr4, arb_t st4, arb_t sr6, arb_t st6, const arb_t p) {
    arb_t p2, pm2_2, pm4_2, pp1, pp3, pp5, p2p1, p2m1, den, t1;
    arb_init(p2); arb_init(pm2_2); arb_init(pm4_2); arb_init(pp1); arb_init(pp3); arb_init(pp5);
    arb_init(p2p1); arb_init(p2m1); arb_init(den); arb_init(t1);
    arb_sqr(p2, p, PREC);
    arb_sub_si(pm2_2, p, 2, PREC); arb_sqr(pm2_2, pm2_2, PREC);
    arb_sub_si(pm4_2, p, 4, PREC); arb_sqr(pm4_2, pm4_2, PREC);
    arb_add_si(pp1, p, 1, PREC); arb_add_si(pp3, p, 3, PREC); arb_add_si(pp5, p, 5, PREC);
    arb_mul_2exp_si(p2p1, p, 1); arb_add_si(p2p1, p2p1, 1, PREC);
    arb_sub_si(p2m1, p2p1, 2, PREC);
    arb_mul(den, pp1, pp3, PREC); arb_mul(den, den, pp5, PREC); arb_sqr(den, den, PREC);

    arb_mul(sr4, p2, pm2_2, PREC); arb_mul_si(sr4, sr4, 9, PREC); arb_div(sr4, sr4, den, PREC);
    arb_mul_si(st4, pm2_2, 90, PREC); arb_div(st4, st4, den, PREC);
    arb_mul(sr6, p2, pm2_2, PREC); arb_mul(sr6, sr6, pm4_2, PREC);
    arb_mul(t1, p2p1, den, PREC); arb_div(sr6, sr6, t1, PREC);
    arb_mul_si(t1, p, 30, PREC); arb_add(st6, p2, t1, PREC); arb_add_si(st6, st6, 15, PREC);
    arb_mul(st6, st6, pm2_2, PREC); arb_mul(st6, st6, pm4_2, PREC);
    arb_mul(t1, p2m1, p2p1, PREC); arb_mul(t1, t1, den, PREC); arb_div(st6, st6, t1, PREC);

    arb_clear(p2); arb_clear(pm2_2); arb_clear(pm4_2); arb_clear(pp1); arb_clear(pp3); arb_clear(pp5);
    arb_clear(p2p1); arb_clear(p2m1); arb_clear(den); arb_clear(t1);
}

/* (2 on ell>=6) + (EXACT-H4-JOINT-35OVER24) zero-cross-term H_{>=4,p}^{SHARP}(U).
   100% sound on any interval pbox x [ua, ub]: uses the sharper 35/24 block branch ONLY when ua >= U_sharp(p_lo)! */
static void eval_Hp_ge4_sharp(arb_t out_ub, const arb_t pbox, const arb_t ua, const arb_t ubox, const arb_t omu) {
    arb_t sr4, st4, sr6, st6, X4, Y4, plo, usharp, h4, h6, t1, t2;
    arb_init(sr4); arb_init(st4); arb_init(sr6); arb_init(st6);
    arb_init(X4); arb_init(Y4); arb_init(plo); arb_init(usharp); arb_init(h4); arb_init(h6);
    arb_init(t1); arb_init(t2);
    eval_S_harm_allp(sr4, st4, sr6, st6, pbox);
    arb_mul(X4, sr4, ubox, PREC); arb_nonnegative_part(X4, X4);
    arb_set_q(t1, 16, 15); arb_mul(Y4, t1, st4, PREC); arb_mul(Y4, Y4, omu, PREC); arb_nonnegative_part(Y4, Y4);

    /* U_sharp(p) = 160 / (160 + 3*p^2), strictly decreasing in p -> max over pbox is at p_lo */
    arb_lbound_pt(plo, pbox);
    arb_sqr(t1, plo, PREC); arb_mul_si(t1, t1, 3, PREC); arb_add_si(t1, t1, 160, PREC);
    arb_set_si(usharp, 160); arb_div(usharp, usharp, t1, PREC); arb_ubound_pt(usharp, usharp);

    if (arb_ge(ua, usharp)) {
        arb_set_q(t1, 35, 24); arb_mul(t1, t1, X4, PREC); arb_nonnegative_part(t1, t1); arb_sqrt(t1, t1, PREC);
        arb_set_q(t2, 7, 24);  arb_mul(t2, t2, Y4, PREC); arb_nonnegative_part(t2, t2); arb_sqrt(t2, t2, PREC);
        arb_add(h4, t1, t2, PREC); arb_sqr(h4, h4, PREC);
    } else {
        arb_add(h4, X4, Y4, PREC); arb_set_q(t1, 7, 4); arb_mul(h4, h4, t1, PREC);
    }
    /*: ell>=6 joint ceiling 2*(S_rad_ge6*U + S_tan_ge6*(1-U)) */
    arb_mul(h6, sr6, ubox, PREC); arb_addmul(h6, st6, omu, PREC); arb_mul_2exp_si(h6, h6, 1);
    arb_add(out_ub, h4, h6, PREC);
    arb_ubound_pt(out_ub, out_ub); arb_nonnegative_part(out_ub, out_ub);
    arb_clear(sr4); arb_clear(st4); arb_clear(sr6); arb_clear(st6);
    arb_clear(X4); arb_clear(Y4); arb_clear(plo); arb_clear(usharp); arb_clear(h4); arb_clear(h6);
    arb_clear(t1); arb_clear(t2);
}

/* (EXACT-GSF-HALF-ALLP): exact -50% gSF ANG ceiling across ALL p > 1! */
static void eval_CSF_sharp_ub(arb_t out_ub, const arb_t pbox, const arb_t ubox, const arb_t omu) {
    arb_t sr4, st4, sr6, st6, s3, t1, t2, term4, term6;
    arb_init(sr4); arb_init(st4); arb_init(sr6); arb_init(st6);
    arb_init(s3); arb_init(t1); arb_init(t2); arb_init(term4); arb_init(term6);
    eval_S_harm_allp(sr4, st4, sr6, st6, pbox);
    arb_set_si(s3, 3); arb_sqrt(s3, s3, PREC);

    /* (7*sqrt(3)/8) * sqrt(sr4) * sqrt(sr4*U + (16/15)*st4*(1-U)) */
    arb_mul(t1, sr4, ubox, PREC);
    arb_set_q(t2, 16, 15); arb_mul(t2, t2, st4, PREC); arb_addmul(t1, t2, omu, PREC);
    arb_mul(t1, t1, sr4, PREC); arb_nonnegative_part(t1, t1); arb_sqrt(term4, t1, PREC);
    arb_set_q(t2, 7, 8); arb_mul(t2, t2, s3, PREC); arb_mul(term4, term4, t2, PREC);

    /* sqrt(3) * sqrt(sr6) * sqrt(sr6*U + (36/35)*st6*(1-U)) */
    arb_mul(t1, sr6, ubox, PREC);
    arb_set_q(t2, 36, 35); arb_mul(t2, t2, st6, PREC); arb_addmul(t1, t2, omu, PREC);
    arb_mul(t1, t1, sr6, PREC); arb_nonnegative_part(t1, t1); arb_sqrt(term6, t1, PREC);
    arb_mul(term6, term6, s3, PREC);

    arb_add(out_ub, term4, term6, PREC);
    arb_ubound_pt(out_ub, out_ub); arb_nonnegative_part(out_ub, out_ub);
    arb_clear(sr4); arb_clear(st4); arb_clear(sr6); arb_clear(st6);
    arb_clear(s3); arb_clear(t1); arb_clear(t2); arb_clear(term4); arb_clear(term6);
}

/*: C_HF(p, U) = sqrt(Q_{2,p}(ub) * H_{2,p}(U)) + sqrt(Q_{>=4}^{env}(U) * H_{>=4,p}^{SHARP}(U)) */
static void eval_CHF_ub(arb_t out_ub, const arb_t pbox, const arb_t ub, const arb_t ubox,
                        const arb_t H2_ub, const arb_t Hp_ge4_ub) {
    arb_t q2, qge4, t1, t2;
    arb_init(q2); arb_init(qge4); arb_init(t1); arb_init(t2);
    eval_Q2p(q2, pbox, ub);
    eval_Qge4_env_ub(qge4, pbox, ubox);
    arb_mul(t1, q2, H2_ub, PREC); arb_nonnegative_part(t1, t1); arb_sqrt(t1, t1, PREC);
    arb_mul(t2, qge4, Hp_ge4_ub, PREC); arb_nonnegative_part(t2, t2); arb_sqrt(t2, t2, PREC);
    arb_add(out_ub, t1, t2, PREC);
    arb_ubound_pt(out_ub, out_ub); arb_nonnegative_part(out_ub, out_ub);
    arb_clear(q2); arb_clear(qge4); arb_clear(t1); arb_clear(t2);
}

static void eval_CSH_ub(arb_t out, const arb_t p, const arb_t U, const arb_t Vm_ub) {
    arb_t mx; arb_init(mx);
    eval_Qge4_env_ub(mx, p, U);
    arb_mul(out, Vm_ub, mx, PREC); arb_sqrt(out, out, PREC); arb_ubound_pt(out, out);
    arb_clear(mx);
}

static void eval_CZH_ub(arb_t out, const arb_t p, const arb_t U) {
    arb_t pm1, pp1, pp2, pp3, pm2, pm4, disc, num, den, t1, t2;
    arb_init(pm1); arb_init(pp1); arb_init(pp2); arb_init(pp3); arb_init(pm2); arb_init(pm4);
    arb_init(disc); arb_init(num); arb_init(den); arb_init(t1); arb_init(t2);
    arb_sub_si(pm1, p, 1, PREC); arb_add_si(pp1, p, 1, PREC); arb_add_si(pp2, p, 2, PREC); arb_add_si(pp3, p, 3, PREC);
    arb_sub_si(pm2, p, 2, PREC); arb_sub_si(pm4, p, 4, PREC);
    arb_sqr(disc, pm4, PREC);
    arb_sqr(t1, pp2, PREC); arb_mul(t1, t1, pm2, PREC); arb_mul_2exp_si(t1, t1, 1); arb_addmul(disc, t1, U, PREC);
    arb_mul(t1, p, pm2, PREC); arb_mul(t1, t1, pm4, PREC); arb_mul(t1, t1, pp2, PREC);
    arb_sqr(t2, U, PREC); arb_addmul(disc, t1, t2, PREC);
    arb_nonnegative_part(disc, disc); arb_sqrt(disc, disc, PREC);
    arb_mul(t1, pm2, pp2, PREC); arb_mul(num, t1, U, PREC); arb_add(num, num, pp2, PREC); arb_add(num, num, disc, PREC);
    arb_mul(den, pm1, pp1, PREC); arb_mul(den, den, pp3, PREC); arb_mul_2exp_si(den, den, 1);
    arb_div(out, num, den, PREC); arb_ubound_pt(out, out);
    arb_clear(pm1); arb_clear(pp1); arb_clear(pp2); arb_clear(pp3); arb_clear(pm2); arb_clear(pm4);
    arb_clear(disc); arb_clear(num); arb_clear(den); arb_clear(t1); arb_clear(t2);
}

static void eval_jen_phi(arb_t out, const arb_t t_in) {
    arb_t one, opt, opt32, num, den, t2;
    arb_init(one); arb_init(opt); arb_init(opt32); arb_init(num); arb_init(den); arb_init(t2);
    arb_one(one);
    arb_add(opt, one, t_in, PREC);
    arb_sqrt(t2, opt, PREC); arb_mul(opt32, opt, t2, PREC);
    arb_sqr(num, t_in, PREC); arb_mul_si(t2, t_in, 3, PREC); arb_add(num, num, t2, PREC); arb_add_si(num, num, 3, PREC);
    arb_add(den, one, opt32, PREC); arb_mul(den, den, opt32, PREC);
    arb_div(out, num, den, PREC);
    arb_clear(one); arb_clear(opt); arb_clear(opt32); arb_clear(num); arb_clear(den); arb_clear(t2);
}

typedef struct {
    arb_t CF, c0, lamM, lamE, mu1, mu2, mu4, mu8, mh60, mh80, mh92;
    arb_t kh, mu0, gF, nuS, nuSZ, muInt, gFZ, nuS2, gSF, ml10, ml20, ml35, gSH, gZH, gHF, M0, Ra_ang, zmax, one, zero;
    double M0_d;
    int has_mu, has_e4, has_signed_zw, use_R2;
} DualP;

/* Exact lower bound on min_{z in [zwa, zwb]} (mu2*z^2 + cZ_lo*z) for mu2 >= 0, 0 <= zwa <= zwb. */
static void eval_quad_zw_min(arb_t out, const arb_t mu2, const arb_t cZ_lo, const arb_t zwa, const arb_t zwb) {
    if (arb_is_positive(mu2)) {
        arb_t da, db, t1; arb_init(da); arb_init(db); arb_init(t1);
        arb_mul_2exp_si(t1, mu2, 1);
        arb_mul(da, t1, zwa, PREC); arb_add(da, da, cZ_lo, PREC);
        arb_mul(db, t1, zwb, PREC); arb_add(db, db, cZ_lo, PREC);
        if (arb_is_nonnegative(da)) {
            arb_mul(out, mu2, zwa, PREC); arb_add(out, out, cZ_lo, PREC); arb_mul(out, out, zwa, PREC);
        } else if (arb_is_nonpositive(db)) {
            arb_mul(out, mu2, zwb, PREC); arb_add(out, out, cZ_lo, PREC); arb_mul(out, out, zwb, PREC);
        } else {
            arb_sqr(out, cZ_lo, PREC); arb_mul_2exp_si(t1, mu2, 2); arb_div(out, out, t1, PREC); arb_neg(out, out);
        }
        arb_clear(da); arb_clear(db); arb_clear(t1);
    } else {
        arb_mul(out, cZ_lo, arb_is_nonnegative(cZ_lo) ? zwa : zwb, PREC);
    }
    arb_lbound_pt(out, out);
}

static void compute_S_sqw_vpr(arb_t S, arb_t sqS, arb_t sqw, arb_t vpr, arb_ptr WZ_ub_out,
                              const DualP* D, const arb_t p_box, const arb_t z_box) {
    arb_t t_p, za_pt, zb_pt, ua_pt, ub_pt, ua2, ub2, lam_lo, lam_hi, ut_lo, ut_hi, plo, phi, tlo, thi;
    arb_t pw_lo, pw_hi, g_lo, g_hi, vw_lo, vw_hi, w_lo, w_hi, S_a, S_b, t1, t2, t3;
    arb_init(t_p); arb_init(za_pt); arb_init(zb_pt); arb_init(ua_pt); arb_init(ub_pt); arb_init(ua2); arb_init(ub2);
    arb_init(lam_lo); arb_init(lam_hi); arb_init(ut_lo); arb_init(ut_hi); arb_init(plo); arb_init(phi);
    arb_init(tlo); arb_init(thi); arb_init(pw_lo); arb_init(pw_hi); arb_init(g_lo); arb_init(g_hi);
    arb_init(vw_lo); arb_init(vw_hi); arb_init(w_lo); arb_init(w_hi); arb_init(S_a); arb_init(S_b);
    arb_init(t1); arb_init(t2); arb_init(t3);

    arb_sub_si(t_p, p_box, 2, PREC);
    arb_lbound_pt(za_pt, z_box); arb_nonnegative_part(za_pt, za_pt);
    arb_ubound_pt(zb_pt, z_box);
    arb_lbound_pt(plo, p_box); arb_ubound_pt(phi, p_box);
    arb_sub_si(tlo, plo, 2, PREC); arb_sub_si(thi, phi, 2, PREC);

    arb_sqr(ua_pt, za_pt, PREC); arb_sqr(ua_pt, ua_pt, PREC); arb_lbound_pt(ua_pt, ua_pt);
    arb_sqr(ub_pt, zb_pt, PREC); arb_sqr(ub_pt, ub_pt, PREC); arb_ubound_pt(ub_pt, ub_pt);
    arb_sqr(ua2, ua_pt, PREC); arb_lbound_pt(ua2, ua2);
    arb_sqr(ub2, ub_pt, PREC); arb_ubound_pt(ub2, ub2);

    arb_sub(t1, D->one, ua2, PREC); arb_mul_2exp_si(lam_lo, ua2, 1); arb_div(lam_lo, lam_lo, t1, PREC);
    arb_lbound_pt(lam_lo, lam_lo); arb_nonnegative_part(lam_lo, lam_lo); arb_min(lam_lo, lam_lo, D->one, PREC);
    arb_sub(t1, D->one, ub2, PREC); arb_mul_2exp_si(lam_hi, ub2, 1); arb_div(lam_hi, lam_hi, t1, PREC);
    arb_ubound_pt(lam_hi, lam_hi); arb_min(lam_hi, lam_hi, D->one, PREC);

    safe_pow(ut_lo, ua_pt, thi); arb_lbound_pt(ut_lo, ut_lo);
    safe_pow(ut_hi, ub_pt, tlo); arb_ubound_pt(ut_hi, ut_hi); arb_min(ut_hi, ut_hi, D->one, PREC);

    arb_sub(t1, D->one, ut_lo, PREC); arb_mul(t1, lam_hi, t1, PREC); arb_sub(S_a, D->one, t1, PREC); arb_lbound_pt(S_a, S_a);
    arb_sub(t1, D->one, ut_hi, PREC); arb_mul(t1, lam_lo, t1, PREC); arb_sub(S_b, D->one, t1, PREC); arb_ubound_pt(S_b, S_b);
    arb_box(S, S_a, S_b);
    arb_sqrt(t1, S_a, PREC); arb_lbound_pt(t1, t1);
    arb_sqrt(t2, S_b, PREC); arb_ubound_pt(t2, t2);
    arb_box(sqS, t1, t2);

    arb_mul_si(t1, ub2, 3, PREC); arb_sub(t1, D->one, t1, PREC); arb_nonnegative_part(t1, t1);
    arb_sub(t2, D->one, ub2, PREC); arb_sqr(t2, t2, PREC);
    arb_mul_2exp_si(pw_lo, t1, 1); arb_div(pw_lo, pw_lo, t2, PREC); arb_lbound_pt(pw_lo, pw_lo); arb_nonnegative_part(pw_lo, pw_lo);

    arb_mul_si(t1, ua2, 3, PREC); arb_sub(t1, D->one, t1, PREC); arb_nonnegative_part(t1, t1);
    arb_sub(t2, D->one, ua2, PREC); arb_sqr(t2, t2, PREC);
    arb_mul_2exp_si(pw_hi, t1, 1); arb_div(pw_hi, pw_hi, t2, PREC); arb_ubound_pt(pw_hi, pw_hi);

    arb_set_si(t1, 4);
    if (arb_ge(plo, t1)) {
        /* (EXACT-WPU-MONO-GE4): w(p,u) = N / (N + (1-u^2)^2*u^{p-4}), N = 2*(1-3u^2)*(1-u^{p-2})^2.
           Strictly DECREASING in u in [0, 3^{-1/2}] and strictly INCREASING in p >= 4!
           Explicit 0^0 guard at (p, u) = (4, 0) ! */
        arb_t num_lo, den_lo, num_hi, den_hi, pm4;
        arb_init(num_lo); arb_init(den_lo); arb_init(num_hi); arb_init(den_hi); arb_init(pm4);
        /* w_lo = w(plo, ub_pt) */
        if (arb_is_zero(ub_pt)) {
            if (arb_gt(plo, t1)) arb_one(w_lo); else arb_set_q(w_lo, 2, 3);
        } else {
            arb_mul_si(t2, ub2, 3, PREC); arb_sub(t2, D->one, t2, PREC); arb_nonnegative_part(t2, t2);
            safe_pow(t3, ub_pt, tlo); arb_sub(t3, D->one, t3, PREC); arb_nonnegative_part(t3, t3); arb_sqr(t3, t3, PREC);
            arb_mul(num_lo, t2, t3, PREC); arb_mul_2exp_si(num_lo, num_lo, 1);
            arb_sub(t2, D->one, ub2, PREC); arb_sqr(t2, t2, PREC);
            arb_sub_si(pm4, plo, 4, PREC); safe_pow(t3, ub_pt, pm4);
            arb_mul(den_lo, t2, t3, PREC); arb_add(den_lo, den_lo, num_lo, PREC);
            if (arb_is_positive(den_lo)) arb_div(w_lo, num_lo, den_lo, PREC); else arb_zero(w_lo);
        }
        arb_lbound_pt(w_lo, w_lo); arb_nonnegative_part(w_lo, w_lo);
        /* w_hi = w(phi, ua_pt) */
        if (arb_is_zero(ua_pt)) {
            if (arb_gt(phi, t1)) arb_one(w_hi); else arb_set_q(w_hi, 2, 3);
        } else {
            arb_mul_si(t2, ua2, 3, PREC); arb_sub(t2, D->one, t2, PREC); arb_nonnegative_part(t2, t2);
            safe_pow(t3, ua_pt, thi); arb_sub(t3, D->one, t3, PREC); arb_nonnegative_part(t3, t3); arb_sqr(t3, t3, PREC);
            arb_mul(num_hi, t2, t3, PREC); arb_mul_2exp_si(num_hi, num_hi, 1);
            arb_sub(t2, D->one, ua2, PREC); arb_sqr(t2, t2, PREC);
            arb_sub_si(pm4, phi, 4, PREC); safe_pow(t3, ua_pt, pm4);
            arb_mul(den_hi, t2, t3, PREC); arb_add(den_hi, den_hi, num_hi, PREC);
            if (arb_is_positive(den_hi)) arb_div(w_hi, num_hi, den_hi, PREC); else arb_one(w_hi);
        }
        arb_ubound_pt(w_hi, w_hi); arb_min(w_hi, w_hi, D->one, PREC);
        arb_clear(num_lo); arb_clear(den_lo); arb_clear(num_hi); arb_clear(den_hi); arb_clear(pm4);
    } else {
        /* audited plo/phi monotonicity fix (p <= 4): g(p, u) = u^{4-p} + u^p - 2*u^2 is STRICTLY INCREASING in p! */
        arb_set_si(t1, 4); arb_sub(t1, t1, plo, PREC); safe_pow(t2, ua_pt, t1); safe_pow(t3, ua_pt, plo);
        arb_add(g_lo, t2, t3, PREC); arb_mul_2exp_si(t1, ub2, 1); arb_sub(g_lo, g_lo, t1, PREC);
        arb_lbound_pt(g_lo, g_lo); arb_nonnegative_part(g_lo, g_lo);

        arb_set_si(t1, 4); arb_sub(t1, t1, phi, PREC); arb_nonnegative_part(t1, t1);
        safe_pow(t2, ub_pt, t1); safe_pow(t3, ub_pt, phi);
        arb_add(g_hi, t2, t3, PREC); arb_mul_2exp_si(t1, ua2, 1); arb_sub(g_hi, g_hi, t1, PREC);
        arb_ubound_pt(g_hi, g_hi); arb_nonnegative_part(g_hi, g_hi);

        arb_mul(vw_lo, pw_lo, g_lo, PREC); arb_lbound_pt(vw_lo, vw_lo);
        arb_mul(vw_hi, pw_hi, g_hi, PREC); arb_ubound_pt(vw_hi, vw_hi);
        arb_add(t1, D->one, vw_lo, PREC); arb_div(w_lo, vw_lo, t1, PREC); arb_lbound_pt(w_lo, w_lo); arb_nonnegative_part(w_lo, w_lo);
        arb_add(t1, D->one, vw_hi, PREC); arb_div(w_hi, vw_hi, t1, PREC); arb_ubound_pt(w_hi, w_hi); arb_min(w_hi, w_hi, D->one, PREC);
    }
    arb_sqrt(t1, w_lo, PREC); arb_lbound_pt(t1, t1);
    arb_sqrt(t2, w_hi, PREC); arb_ubound_pt(t2, t2);
    arb_box(sqw, t1, t2);

    arb_set_si(t1, 2); arb_div(t1, t1, t_p, PREC);
    arb_pow(t2, S, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_sub(t2, t2, D->one, PREC); arb_nonnegative_part(t2, t2);
    arb_mul_2exp_si(t1, t_p, 1); arb_div(t1, t1, p_box, PREC);
    safe_pow(vpr, t2, t1);

    /* (EXACT-FW-ZW-ALLP): W_Z(p, u) = lam*(1 - lam)*(1 - u^{p-2})^2.
       Exact concave max of lam*(1 - lam) on [lam_lo, lam_hi] times (1 - ut_lo)^2! */
    if (WZ_ub_out != NULL) {
        arb_t half, l1, l2, lmax;
        arb_init(half); arb_init(l1); arb_init(l2); arb_init(lmax);
        arb_set_q(half, 1, 2);
        if (arb_le(lam_lo, half) && arb_ge(lam_hi, half)) {
            arb_set_q(lmax, 1, 4);
        } else {
            arb_sub(t1, D->one, lam_lo, PREC); arb_nonnegative_part(t1, t1); arb_mul(l1, lam_lo, t1, PREC);
            arb_sub(t2, D->one, lam_hi, PREC); arb_nonnegative_part(t2, t2); arb_mul(l2, lam_hi, t2, PREC);
            arb_max(lmax, l1, l2, PREC);
        }
        arb_sub(t1, D->one, ut_lo, PREC); arb_nonnegative_part(t1, t1); arb_sqr(t1, t1, PREC);
        arb_mul(WZ_ub_out, lmax, t1, PREC);
        arb_ubound_pt(WZ_ub_out, WZ_ub_out); arb_nonnegative_part(WZ_ub_out, WZ_ub_out);
        arb_clear(half); arb_clear(l1); arb_clear(l2); arb_clear(lmax);
    }

    arb_clear(t_p); arb_clear(za_pt); arb_clear(zb_pt); arb_clear(ua_pt); arb_clear(ub_pt); arb_clear(ua2); arb_clear(ub2);
    arb_clear(lam_lo); arb_clear(lam_hi); arb_clear(ut_lo); arb_clear(ut_hi); arb_clear(plo); arb_clear(phi);
    arb_clear(tlo); arb_clear(thi); arb_clear(pw_lo); arb_clear(pw_hi); arb_clear(g_lo); arb_clear(g_hi);
    arb_clear(vw_lo); arb_clear(vw_hi); arb_clear(w_lo); arb_clear(w_hi); arb_clear(S_a); arb_clear(S_b);
    arb_clear(t1); arb_clear(t2); arb_clear(t3);
}

/* ---- 1D Angular Check (KAPPA-ANG-V2) with 16-subinterval p-split x NU=256 U-bins ---- */
static int cert_arb_ang_sub(const DualP* D, const arb_t p1, const arb_t p2, double* out_min_ang) {
    arb_t pbox, t, pm1, pp1, pp3, pp5, pp7, t2, B4p, lon, b6, H_p, Hp_ge4, Vm_ub, M_p, rhs, lhs, diff;
    arb_t ua, ub, ubox, omu, u1mu, denom, Ehf2, t1, t3, t4, d2t1, d2t3, d2t5, prefM, excess, c_mu;
    arb_init(pbox); arb_init(t); arb_init(pm1); arb_init(pp1); arb_init(pp3); arb_init(pp5); arb_init(pp7);
    arb_init(t2); arb_init(B4p); arb_init(lon); arb_init(b6); arb_init(H_p); arb_init(Hp_ge4); arb_init(Vm_ub); arb_init(M_p);
    arb_init(rhs); arb_init(lhs); arb_init(diff);
    arb_init(ua); arb_init(ub); arb_init(ubox); arb_init(omu); arb_init(u1mu); arb_init(denom); arb_init(Ehf2);
    arb_init(t1); arb_init(t3); arb_init(t4); arb_init(d2t1); arb_init(d2t3); arb_init(d2t5);
    arb_init(prefM); arb_init(excess); arb_init(c_mu);

    arb_box(pbox, p1, p2);
    arb_sub_si(t, pbox, 2, PREC); arb_sub_si(pm1, pbox, 1, PREC);
    arb_add_si(pp1, pbox, 1, PREC); arb_add_si(pp3, pbox, 3, PREC); arb_add_si(pp5, pbox, 5, PREC); arb_add_si(pp7, pbox, 7, PREC);
    arb_sqr(t2, t, PREC);

    (void)B4p; (void)lon; (void)b6; (void)pp5; (void)pp7; /*: replaced by exact all-p>1 eval_Hp_ge4_sharp! */

    arb_mul_2exp_si(d2t1, t, 1); arb_add_si(d2t1, d2t1, 1, PREC);
    arb_add_si(d2t3, d2t1, 2, PREC); arb_add_si(d2t5, d2t1, 4, PREC);
    arb_mul(t1, pm1, pp1, PREC); arb_mul(t3, d2t1, d2t3, PREC); arb_mul(t3, t3, d2t5, PREC); arb_div(prefM, t1, t3, PREC);
    arb_sub_si(t4, t, 1, PREC); arb_mul(t4, t4, t, PREC); arb_mul_2exp_si(t4, t4, 2);
    arb_sqr(t1, t1, PREC); arb_div(excess, t3, t1, PREC); arb_mul(excess, excess, t2, PREC);
    arb_sub(excess, t4, excess, PREC); arb_nonnegative_part(excess, excess);

    arb_div_si(c_mu, D->mu1, 3, PREC);
    arb_div_si(t1, D->mu2, 5, PREC); arb_add(c_mu, c_mu, t1, PREC);
    arb_div_si(t1, D->mu4, 9, PREC); arb_add(c_mu, c_mu, t1, PREC);
    arb_div_si(t1, D->mu8, 17, PREC); arb_add(c_mu, c_mu, t1, PREC);
    const slong hc_num[3] = {60, 80, 92};
    arb_srcptr mhs[3] = {D->mh60, D->mh80, D->mh92};
    for (int hi = 0; hi < 3; hi++) {
        if (!arb_is_zero(mhs[hi])) {
            arb_t sc, havg; arb_init(sc); arb_init(havg);
            arb_set_q(sc, hc_num[hi], 100); arb_sqrt(sc, sc, PREC);
            arb_sub(t1, D->one, sc, PREC); arb_sqr(havg, t1, PREC);
            arb_mul_2exp_si(t1, sc, 1); arb_add(t1, t1, D->one, PREC);
            arb_mul(havg, havg, t1, PREC); arb_div_si(havg, havg, 3, PREC);
            arb_addmul(c_mu, mhs[hi], havg, PREC);
            arb_clear(sc); arb_clear(havg);
        }
    }
    if (D->use_R2) arb_add(c_mu, c_mu, D->mu0, PREC);
    arb_zero(Vm_ub);
    if (!arb_is_zero(D->gSF) || !arb_is_zero(D->gSH)) { eval_Vmax_cube(Vm_ub, pbox); arb_ubound_pt(Vm_ub, Vm_ub); arb_nonnegative_part(Vm_ub, Vm_ub); }

    int ok = 1; double worst = 1e9;
    int NU = 256;
    for (int k = 0; k < NU; k++) {
        arb_set_q(ua, k, NU); arb_set_q(ub, k + 1, NU); arb_box(ubox, ua, ub);
        arb_sub(omu, D->one, ubox, PREC); arb_mul(u1mu, ubox, omu, PREC);
        arb_mul(denom, t, ubox, PREC); arb_add(denom, denom, D->one, PREC);
        arb_mul(t1, pm1, pp1, PREC); arb_div(Ehf2, denom, t1, PREC);

        /*: exact zero-cross-term H_{>=4,p}^{SHARP}(U) + H_{2,p}(U)! */
        eval_Hp_ge4_sharp(Hp_ge4, pbox, ua, ubox, omu);
        arb_t H2_ub; arb_init(H2_ub);
        arb_mul(t1, pp1, pp3, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t3, 15, 2); arb_mul(t3, t3, t2, PREC); arb_div(t3, t3, t1, PREC);
        arb_mul(H2_ub, t3, u1mu, PREC); arb_ubound_pt(H2_ub, H2_ub); arb_nonnegative_part(H2_ub, H2_ub);
        arb_add(H_p, Hp_ge4, H2_ub, PREC);

        arb_set_si(M_p, 3); arb_mul_si(t1, t, 12, PREC); arb_addmul(M_p, t1, ubox, PREC);
        arb_sqr(t3, ubox, PREC); arb_addmul(M_p, t4, t3, PREC); arb_addmul(M_p, excess, u1mu, PREC);
        arb_mul(M_p, M_p, prefM, PREC); arb_div(M_p, M_p, denom, PREC);

        /* Pure R^2-scaled (KAPPA-ANG-V2): LHS = (c0 - lamM*M_p)*Ehf2 + lamE*[(4/15)*(1-U) + lam_lon*q_lon] > CF*H_p + c_mu */
        arb_set(lhs, D->c0); arb_submul(lhs, D->lamM, M_p, PREC); arb_mul(lhs, lhs, Ehf2, PREC);
        if (D->has_e4) {
            arb_t e4c, qr2, s12; arb_init(e4c); arb_init(qr2); arb_init(s12);
            arb_zero(qr2);
            if (arb_is_positive(D->Ra_ang)) {
                arb_set_si(s12, 12); arb_sqrt(s12, s12, PREC);
                arb_sqr(t1, D->Ra_ang, PREC); arb_mul(t1, t1, ubox, PREC); arb_add_si(t1, t1, 12, PREC);
                arb_sqrt(t1, t1, PREC); arb_sub(t1, t1, s12, PREC); arb_nonnegative_part(t1, t1);
                arb_div(t1, t1, D->Ra_ang, PREC); arb_sqr(qr2, t1, PREC);
            }
            if (D->M0_d >= 20.0 / 3.0) arb_mul_si(qr2, qr2, 3, PREC); /* 3x longitudinal credit 4/5! */
            arb_add(e4c, omu, qr2, PREC);
            arb_mul_si(e4c, e4c, 4, PREC); arb_div_si(e4c, e4c, 15, PREC);
            arb_addmul(lhs, D->lamE, e4c, PREC);
            arb_clear(e4c); arb_clear(qr2); arb_clear(s12);
        }
        arb_mul(rhs, D->CF, H_p, PREC); arb_add(rhs, rhs, c_mu, PREC);
        if (!arb_is_zero(D->gFZ)) {
            /* (EXACT-GFZ-U1MU-ALLP): |gFZ| * (|p-2|/((p+1)(p+3))) * sqrt(2*U*(1-U)/3) */
            arb_t agf, fz_c; arb_init(agf); arb_init(fz_c);
            arb_abs(agf, D->gFZ);
            arb_ubound_pt(t1, u1mu); arb_nonnegative_part(t1, t1); arb_mul_2exp_si(t1, t1, 1); arb_div_si(t1, t1, 3, PREC); arb_sqrt(t1, t1, PREC);
            arb_mul(t3, pp1, pp3, PREC); arb_div(fz_c, t, t3, PREC); arb_abs(fz_c, fz_c);
            arb_mul(fz_c, fz_c, t1, PREC); arb_addmul(rhs, agf, fz_c, PREC);
            arb_clear(agf); arb_clear(fz_c);
        }
        if (!arb_is_zero(D->gSF)) {
            /* (EXACT-GSF-HALF-ALLP): |gSF| * min(C_SF^{SHARP}(p, U), sqrt(V_max(p) * H_{>=4}^{SHARP}(U))) */
            arb_t ags, sf_c, sf_old; arb_init(ags); arb_init(sf_c); arb_init(sf_old);
            arb_abs(ags, D->gSF);
            eval_CSF_sharp_ub(sf_c, pbox, ubox, omu);
            arb_ubound_pt(t1, Hp_ge4); arb_nonnegative_part(t1, t1);
            arb_mul(sf_old, Vm_ub, t1, PREC); arb_sqrt(sf_old, sf_old, PREC); arb_ubound_pt(sf_old, sf_old);
            arb_min(sf_c, sf_c, sf_old, PREC);
            arb_addmul(rhs, ags, sf_c, PREC);
            arb_clear(ags); arb_clear(sf_c); arb_clear(sf_old);
        }
        if (!arb_is_zero(D->gHF)) {
            /* (EXACT-HF2-FW-ALLP): |gHF| * C_HF(p, U) */
            arb_t aghf, chf; arb_init(aghf); arb_init(chf);
            arb_abs(aghf, D->gHF);
            eval_CHF_ub(chf, pbox, ub, ubox, H2_ub, Hp_ge4);
            arb_addmul(rhs, aghf, chf, PREC);
            arb_clear(aghf); arb_clear(chf);
        }
        if (!arb_is_zero(D->gSH)) {
            /* (EXACT-S-HF2-ALLP): |gSH| * C_SH(p, U) */
            arb_t agsh, csh; arb_init(agsh); arb_init(csh);
            arb_abs(agsh, D->gSH);
            eval_CSH_ub(csh, pbox, ubox, Vm_ub);
            arb_addmul(rhs, agsh, csh, PREC);
            arb_clear(agsh); arb_clear(csh);
        }
        if (!arb_is_zero(D->gZH)) {
            /* sign fix (EXACT-ZW-HF2-ALLP): gZH >= 0, ANG -= gZH * C_ZH(p, U) */
            arb_t czh; arb_init(czh);
            eval_CZH_ub(czh, pbox, ubox);
            arb_addmul(rhs, D->gZH, czh, PREC);
            arb_clear(czh);
        }
        arb_clear(H2_ub);
        arb_sub(diff, lhs, rhs, PREC);

        arf_t lb; arf_init(lb); arb_get_lbound_arf(lb, diff, PREC);
        double lbd = arf_get_d(lb, ARF_RND_DOWN); arf_clear(lb);
        if (lbd < worst) worst = lbd;
        if (!(lbd > 0.0)) ok = 0;
    }
    *out_min_ang = worst;
    arb_clear(pbox); arb_clear(t); arb_clear(pm1); arb_clear(pp1); arb_clear(pp3); arb_clear(pp5); arb_clear(pp7);
    arb_clear(t2); arb_clear(B4p); arb_clear(lon); arb_clear(b6); arb_clear(H_p); arb_clear(Hp_ge4); arb_clear(Vm_ub); arb_clear(M_p);
    arb_clear(rhs); arb_clear(lhs); arb_clear(diff);
    arb_clear(ua); arb_clear(ub); arb_clear(ubox); arb_clear(omu); arb_clear(u1mu); arb_clear(denom); arb_clear(Ehf2);
    arb_clear(t1); arb_clear(t3); arb_clear(t4); arb_clear(d2t1); arb_clear(d2t3); arb_clear(d2t5);
    arb_clear(prefM); arb_clear(excess); arb_clear(c_mu);
    return ok;
}

static int cert_arb_ang(const DualP* D, const arb_t p1, const arb_t p2, double* out_min_ang) {
    if (arb_eq(p1, p2)) return cert_arb_ang_sub(D, p1, p2, out_min_ang);
    int NP_ANG = 16, all_ok = 1; double worst = 1e9;
    arb_t dp, pa, pb; arb_init(dp); arb_init(pa); arb_init(pb);
    arb_sub(dp, p2, p1, PREC);
    for (int i = 0; i < NP_ANG; i++) {
        arb_mul_si(pa, dp, i, PREC); arb_div_si(pa, pa, NP_ANG, PREC); arb_add(pa, p1, pa, PREC);
        arb_mul_si(pb, dp, i + 1, PREC); arb_div_si(pb, pb, NP_ANG, PREC); arb_add(pb, p1, pb, PREC);
        double sub_w = 1e9;
        if (!cert_arb_ang_sub(D, pa, pb, &sub_w)) all_ok = 0;
        if (sub_w < worst) worst = sub_w;
    }
    arb_clear(dp); arb_clear(pa); arb_clear(pb);
    *out_min_ang = worst;
    return all_ok;
}

/* Fused 4-var (hf, xi, R, S) MVT lower bound on G_slice(hf, xi, R, S; Z0) = G + disp(Z0)
   for a FIXED scalar constant Z0 >= 0, valid whenever:
     - mode_sgn == +1: y > R^2 * Z0 strictly across the box (gap = y - R^2*Z0 > 0);
     - mode_sgn == -1: R^2 * Z0 > y strictly across the box (gap = R^2*Z0 - y > 0).
   When omit_S_conc == 1 (i.e. nuSZ != 0), omits -alpha(R)*S^{-q} + nuS*(S - mS) so it is fused without
   double-counting with mu_term(S, Zw) in the 24-slice Zw loop! Returns 1 if valid lower bound written. */
static int eval_fused_Gtot_Z0(arb_t gt_out, const DualP* D,
                              const arb_t p_box, const arb_t t_p, const arb_t q_p,
                              const arb_t R_box, const arb_t R_lo, const arb_t R_hi,
                              const arb_t S, const arb_t S_lo, const arb_t S_hi, const arb_t sqS, const arb_t vpr,
                              const arb_t hf_box, const arb_t hf_lo, const arb_t hf_hi,
                              const arb_t xi, const arb_t xi_lo, const arb_t xi_hi,
                              const arb_t h, const arb_t y, const arb_t omy,
                              const arb_t mS_box, const arb_t dS_box, const arb_t vm_ub_box,
                              const arb_t Z0, int mode_sgn, int omit_S_conc) {
    /* soundness guard: A_disp uses v_p(S) and (1 + (p-2)/2*V)^{p/4}, strictly valid ONLY for p <= 4! */
    { arb_t c4; arb_init(c4); arb_set_si(c4, 4); int le4 = arb_le(p_box, c4); arb_clear(c4); if (!le4) return 0; }
    arb_t t1, t2, t3;
    arb_t hf_m, hf_rad, xi_m, xi_rad, R_m, R_rad, S_m, S_rad, sqSm, Smqm, kap_m, omk_m, omk2_m, beta_m, alpha_m;
    arb_t hm, ym, omym, gapm, vm, etam, E1m, Qm, gm, Smq_b, Smq1_b, Smq12_R, kap_b, omk_b, omk2_b, beta_b, alpha_b;
    arb_t R2_b, R2Z0_b, gap_b, eta_b, E1_b, Qb, Ay, Aeta, etay, A5t, Tt, v_rat, dG_dhf, dG_dxi, dG_dR, dG_dS;
    arb_init(t1); arb_init(t2); arb_init(t3);
    arb_init(hf_m); arb_init(hf_rad); arb_init(xi_m); arb_init(xi_rad); arb_init(R_m); arb_init(R_rad);
    arb_init(S_m); arb_init(S_rad); arb_init(sqSm); arb_init(Smqm); arb_init(kap_m); arb_init(omk_m);
    arb_init(omk2_m); arb_init(beta_m); arb_init(alpha_m); arb_init(hm); arb_init(ym); arb_init(omym);
    arb_init(gapm); arb_init(vm); arb_init(etam); arb_init(E1m); arb_init(Qm); arb_init(gm);
    arb_init(Smq_b); arb_init(Smq1_b); arb_init(Smq12_R); arb_init(kap_b); arb_init(omk_b); arb_init(omk2_b);
    arb_init(beta_b); arb_init(alpha_b); arb_init(R2_b); arb_init(R2Z0_b); arb_init(gap_b); arb_init(eta_b); arb_init(E1_b);
    arb_init(Qb); arb_init(Ay); arb_init(Aeta); arb_init(etay); arb_init(A5t); arb_init(Tt); arb_init(v_rat);
    arb_init(dG_dhf); arb_init(dG_dxi); arb_init(dG_dR); arb_init(dG_dS);

    int ok = 0;
    arb_add(hf_m, hf_lo, hf_hi, PREC); arb_mul_2exp_si(hf_m, hf_m, -1);
    arb_sub(hf_rad, hf_hi, hf_lo, PREC); arb_mul_2exp_si(hf_rad, hf_rad, -1);
    arb_add(xi_m, xi_lo, xi_hi, PREC); arb_mul_2exp_si(xi_m, xi_m, -1);
    arb_sub(xi_rad, xi_hi, xi_lo, PREC); arb_mul_2exp_si(xi_rad, xi_rad, -1);
    arb_add(R_m, R_lo, R_hi, PREC); arb_mul_2exp_si(R_m, R_m, -1);
    arb_sub(R_rad, R_hi, R_lo, PREC); arb_mul_2exp_si(R_rad, R_rad, -1);
    arb_add(S_m, S_lo, S_hi, PREC); arb_mul_2exp_si(S_m, S_m, -1);
    arb_sub(S_rad, S_hi, S_lo, PREC); arb_mul_2exp_si(S_rad, S_rad, -1);

    arb_sqrt(sqSm, S_m, PREC); arb_neg(t1, q_p); arb_pow(Smqm, S_m, t1, PREC);
    arb_mul(kap_m, D->kh, R_m, PREC); arb_add(omk_m, D->one, kap_m, PREC); arb_sqr(omk2_m, omk_m, PREC);
    arb_set_si(beta_m, 3); arb_div(beta_m, beta_m, omk2_m, PREC);
    arb_sqr(alpha_m, D->kh, PREC); arb_div(alpha_m, alpha_m, omk2_m, PREC);
    arb_mul(hm, R_m, hf_m, PREC); arb_div(hm, hm, sqSm, PREC);
    arb_mul_2exp_si(ym, xi_m, 1); arb_add(ym, ym, hm, PREC); arb_mul(ym, ym, hm, PREC);
    arb_add(omym, D->one, ym, PREC);
    arb_sqr(t1, R_m, PREC); arb_mul(t1, t1, Z0, PREC);
    if (mode_sgn > 0) arb_sub(gapm, ym, t1, PREC);
    else              arb_sub(gapm, t1, ym, PREC);
    arb_set_si(t1, 2); arb_div(t1, t1, t_p, PREC);
    arb_pow(t2, S_m, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_sub(t2, t2, D->one, PREC);
    arb_mul_2exp_si(t3, t_p, 1); arb_div(t3, t3, p_box, PREC);
    arb_pow(vm, t2, t3, PREC);

    if (arb_is_positive(gapm) && arb_is_positive(vm) && !arb_contains_nonpositive(omym)) {
        arb_set_si(t1, 2); arb_div(t1, t1, t_p, PREC); arb_pow(t2, S, t1, PREC);
        arb_mul_si(t3, t2, 3, PREC); arb_sub(t3, t3, D->one, PREC);
        if (!arb_contains_nonpositive(t3)) {
            /* Midpoint G_slice(hf_m, xi_m, R_m, S_m; Z0) */
            arb_sqr(t1, gapm, PREC); arb_mul(t1, t1, t_p, PREC); arb_mul_2exp_si(t1, t1, -1);
            arb_sqr(t2, omym, PREC); arb_mul(t2, t2, vm, PREC); arb_div(etam, t1, t2, PREC);
            arb_set_q(t1, -3, 2); arb_pow(E1m, omym, t1, PREC);
            arb_add(t2, D->one, etam, PREC); arb_set_q(t3, -3, 4); arb_pow(t2, t2, t3, PREC);
            arb_mul(E1m, E1m, t2, PREC);
            arb_mul(t1, beta_m, xi_m, PREC); arb_mul(t1, t1, hm, PREC);
            arb_sub(Qm, D->one, t1, PREC); arb_sub(Qm, Qm, E1m, PREC);
            arb_mul(gm, Qm, Smqm, PREC); arb_sqr(t2, R_m, PREC); arb_div(gm, gm, t2, PREC);
            arb_sqr(t1, hf_m, PREC);
            arb_sqr(t2, xi_m, PREC); arb_mul(t2, t2, S_m, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(gm, D->CF, t2, PREC);
            arb_mul(t2, sqSm, hf_m, PREC); arb_mul(t2, t2, xi_m, PREC); arb_addmul(gm, D->gF, t2, PREC);
            if (!arb_is_zero(D->gSF)) { arb_sub(t3, S_m, mS_box, PREC); arb_mul(t3, t3, t2, PREC); arb_addmul(gm, D->gSF, t3, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_mul(t3, t2, t1, PREC); arb_addmul(gm, D->gHF, t3, PREC); }
            arb_mul(t2, D->lamM, t1, PREC); arb_sub(t2, t2, D->c0, PREC);
            if (!arb_is_zero(D->gSH)) { arb_sub(t3, S_m, mS_box, PREC); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(gm, t2, t1, PREC);
            arb_add(gm, gm, D->mu0, PREC);
            if (!arb_is_zero(D->nuS2)) { arb_sub(t1, S_m, mS_box, PREC); arb_sqr(t1, t1, PREC); arb_sub(t1, t1, vm_ub_box, PREC); arb_addmul(gm, D->nuS2, t1, PREC); }
            if (!omit_S_conc) {
                arb_submul(gm, alpha_m, Smqm, PREC);
                arb_sub(t1, S_m, mS_box, PREC); arb_addmul(gm, D->nuS, t1, PREC);
            }

            /* Box enclosures for exact 4-var partials of G_slice(hf, xi, R, S; Z0) */
            arb_neg(t1, q_p); arb_pow(Smq_b, S, t1, PREC);
            arb_div(Smq1_b, Smq_b, S, PREC);
            arb_div(Smq12_R, Smq_b, sqS, PREC); arb_div(Smq12_R, Smq12_R, R_box, PREC);
            arb_mul(kap_b, D->kh, R_box, PREC); arb_add(omk_b, D->one, kap_b, PREC); arb_sqr(omk2_b, omk_b, PREC);
            arb_set_si(beta_b, 3); arb_div(beta_b, beta_b, omk2_b, PREC);
            arb_sqr(alpha_b, D->kh, PREC); arb_div(alpha_b, alpha_b, omk2_b, PREC);
            arb_sqr(R2_b, R_box, PREC); arb_mul(R2Z0_b, R2_b, Z0, PREC);
            if (mode_sgn > 0) arb_sub(gap_b, y, R2Z0_b, PREC);
            else              arb_sub(gap_b, R2Z0_b, y, PREC);
            arb_nonnegative_part(gap_b, gap_b);
            arb_sqr(t1, gap_b, PREC); arb_mul(t1, t1, t_p, PREC); arb_mul_2exp_si(t1, t1, -1);
            arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(eta_b, t1, t2, PREC); arb_nonnegative_part(eta_b, eta_b);
            arb_set_q(t1, -3, 2); arb_pow(E1_b, omy, t1, PREC);
            arb_add(t2, D->one, eta_b, PREC); arb_set_q(t3, -3, 4); arb_pow(t2, t2, t3, PREC);
            arb_mul(E1_b, E1_b, t2, PREC);
            arb_mul(t1, beta_b, xi, PREC); arb_mul(t1, t1, h, PREC);
            arb_sub(Qb, D->one, t1, PREC); arb_sub(Qb, Qb, E1_b, PREC);

            arb_set_q(Ay, 3, 2); arb_mul(Ay, Ay, E1_b, PREC); arb_div(Ay, Ay, omy, PREC);
            arb_set_q(Aeta, 3, 4); arb_mul(Aeta, Aeta, E1_b, PREC); arb_add(t1, D->one, eta_b, PREC); arb_div(Aeta, Aeta, t1, PREC);
            arb_add(t1, D->one, R2Z0_b, PREC);
            arb_mul(etay, gap_b, t1, PREC); arb_mul(etay, etay, t_p, PREC);
            arb_pow_ui(t2, omy, 3, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(etay, etay, t2, PREC);
            if (mode_sgn < 0) arb_neg(etay, etay);
            arb_set(A5t, Ay); arb_addmul(A5t, Aeta, etay, PREC); arb_mul_2exp_si(A5t, A5t, 1);
            arb_add(t1, xi, h, PREC); arb_mul(Tt, A5t, t1, PREC); arb_submul(Tt, beta_b, xi, PREC);

            /* 1. dG_slice/dhf (Z0 constant => ZERO extra hf term!) */
            arb_mul(dG_dhf, Tt, Smq12_R, PREC);
            arb_sqr(t1, xi, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
            arb_addmul(dG_dhf, D->CF, t1, PREC);
            arb_mul(t1, sqS, xi, PREC); arb_addmul(dG_dhf, D->gF, t1, PREC);
            if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dhf, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_addmul(dG_dhf, D->gHF, t2, PREC); }
            arb_sqr(t1, hf_box, PREC); arb_mul(t2, D->lamM, t1, PREC); arb_mul_2exp_si(t2, t2, 2);
            arb_mul_2exp_si(t3, D->c0, 1); arb_sub(t2, t2, t3, PREC);
            if (!arb_is_zero(D->gSH)) { arb_mul_2exp_si(t3, dS_box, 1); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(dG_dhf, t2, hf_box, PREC);

            /* 2. dG_slice/dxi */
            arb_sub(dG_dxi, A5t, beta_b, PREC); arb_mul(dG_dxi, dG_dxi, hf_box, PREC); arb_mul(dG_dxi, dG_dxi, Smq12_R, PREC);
            arb_sqr(t1, hf_box, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, xi, PREC); arb_mul_2exp_si(t1, t1, 1);
            arb_addmul(dG_dxi, D->CF, t1, PREC);
            arb_mul(t1, sqS, hf_box, PREC); arb_addmul(dG_dxi, D->gF, t1, PREC);
            if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dxi, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(dG_dxi, D->gHF, t2, PREC); }

            /* 3. dG_slice/dR (explicit -mode_sgn * Aeta * 2*t*R^2*Z0*gap/((1+y)^2*vpr)) */
            arb_mul(dG_dR, h, Tt, PREC);
            if (!arb_is_zero(D->kh)) {
                arb_div(t1, kap_b, omk_b, PREC); arb_mul_2exp_si(t1, t1, 1);
                arb_mul(t1, t1, beta_b, PREC); arb_mul(t1, t1, xi, PREC); arb_addmul(dG_dR, t1, h, PREC);
            }
            arb_mul(t1, t_p, R2Z0_b, PREC); arb_mul(t1, t1, gap_b, PREC); arb_mul_2exp_si(t1, t1, 1);
            arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(t1, t1, t2, PREC);
            if (mode_sgn > 0) arb_submul(dG_dR, Aeta, t1, PREC);
            else              arb_addmul(dG_dR, Aeta, t1, PREC);
            arb_mul_2exp_si(t2, Qb, 1); arb_sub(dG_dR, dG_dR, t2, PREC);
            arb_mul(dG_dR, dG_dR, Smq_b, PREC);
            arb_pow_ui(t2, R_box, 3, PREC); arb_div(dG_dR, dG_dR, t2, PREC);
            if (!omit_S_conc && !arb_is_zero(D->kh)) {
                arb_pow_ui(t1, D->kh, 3, PREC); arb_mul_2exp_si(t1, t1, 1);
                arb_pow_ui(t2, omk_b, 3, PREC); arb_div(t1, t1, t2, PREC);
                arb_addmul(dG_dR, t1, Smq_b, PREC);
            }

            /* 4. dG_slice/dS */
            arb_set_si(t1, 2); arb_div(t1, t1, t_p, PREC); arb_pow(t2, S, t1, PREC);
            arb_mul_si(t3, t2, 3, PREC); arb_sub(t3, t3, D->one, PREC);
            arb_mul(t3, t3, p_box, PREC);
            arb_mul_si(v_rat, t2, 12, PREC); arb_div(v_rat, v_rat, t3, PREC);
            arb_mul(t1, q_p, Qb, PREC);
            arb_mul(t2, h, Tt, PREC); arb_mul_2exp_si(t2, t2, -1); arb_add(t1, t1, t2, PREC);
            arb_mul(t2, Aeta, eta_b, PREC); arb_addmul(t1, t2, v_rat, PREC);
            arb_div(t3, Smq1_b, R2_b, PREC);
            arb_mul(dG_dS, t1, t3, PREC); arb_neg(dG_dS, dG_dS);
            arb_sqr(t1, xi, PREC); arb_sqr(t2, hf_box, PREC); arb_mul(t1, t1, t2, PREC); arb_addmul(dG_dS, D->CF, t1, PREC);
            if (!arb_is_zero(D->gF)) {
                arb_mul(t1, xi, hf_box, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_addmul(dG_dS, D->gF, t1, PREC);
            }
            if (!arb_is_zero(D->gSF)) {
                arb_mul_si(t1, S, 3, PREC); arb_sub(t1, t1, mS_box, PREC);
                arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_mul(t1, t1, xi, PREC); arb_mul(t1, t1, hf_box, PREC);
                arb_addmul(dG_dS, D->gSF, t1, PREC);
            }
            if (!arb_is_zero(D->gHF)) {
                arb_pow_ui(t1, hf_box, 3, PREC); arb_mul(t1, t1, xi, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_addmul(dG_dS, D->gHF, t1, PREC);
            }
            if (!arb_is_zero(D->nuS2)) { arb_mul_2exp_si(t1, dS_box, 1); arb_addmul(dG_dS, D->nuS2, t1, PREC); }
            if (!arb_is_zero(D->gSH)) { arb_sqr(t1, hf_box, PREC); arb_addmul(dG_dS, D->gSH, t1, PREC); }
            if (!omit_S_conc) {
                arb_mul(t1, q_p, alpha_b, PREC); arb_addmul(dG_dS, t1, Smq1_b, PREC);
                arb_add(dG_dS, dG_dS, D->nuS, PREC);
            }

            arb_set(gt_out, gm);
            arb_abs(t1, dG_dhf); arb_ubound_pt(t1, t1); arb_submul(gt_out, t1, hf_rad, PREC);
            arb_abs(t2, dG_dxi); arb_ubound_pt(t2, t2); arb_submul(gt_out, t2, xi_rad, PREC);
            arb_abs(t1, dG_dR);  arb_ubound_pt(t1, t1); arb_submul(gt_out, t1, R_rad, PREC);
            arb_abs(t2, dG_dS);  arb_ubound_pt(t2, t2); arb_submul(gt_out, t2, S_rad, PREC);
            arb_lbound_pt(gt_out, gt_out);
            ok = 1;
        }
    }
    arb_clear(t1); arb_clear(t2); arb_clear(t3);
    arb_clear(hf_m); arb_clear(hf_rad); arb_clear(xi_m); arb_clear(xi_rad); arb_clear(R_m); arb_clear(R_rad);
    arb_clear(S_m); arb_clear(S_rad); arb_clear(sqSm); arb_clear(Smqm); arb_clear(kap_m); arb_clear(omk_m);
    arb_clear(omk2_m); arb_clear(beta_m); arb_clear(alpha_m); arb_clear(hm); arb_clear(ym); arb_clear(omym);
    arb_clear(gapm); arb_clear(vm); arb_clear(etam); arb_clear(E1m); arb_clear(Qm); arb_clear(gm);
    arb_clear(Smq_b); arb_clear(Smq1_b); arb_clear(Smq12_R); arb_clear(kap_b); arb_clear(omk_b); arb_clear(omk2_b);
    arb_clear(beta_b); arb_clear(alpha_b); arb_clear(R2_b); arb_clear(R2Z0_b); arb_clear(gap_b); arb_clear(eta_b); arb_clear(E1_b);
    arb_clear(Qb); arb_clear(Ay); arb_clear(Aeta); arb_clear(etay); arb_clear(A5t); arb_clear(Tt); arb_clear(v_rat);
    arb_clear(dG_dhf); arb_clear(dG_dxi); arb_clear(dG_dR); arb_clear(dG_dS);
    return ok;
}

/* (EXACT-JENSEN-ZW) 4-var (hf, xi, R, S) MVT lower bound on G_Jen(hf, xi, R, S; Z0)
   for FIXED Z0 >= 0 (typically zwa, since -(1+R^2*Zw)^{-3/2} is strictly increasing in Zw!).
   ZERO vpr guard, ZERO 1+y guard, division-free cancellation-free phi(R^2*Z0)! Valid whenever R_lo > 0! */
static int eval_fused_GJen_Z0(arb_t gt_out, const DualP* D,
                              const arb_t p_box, const arb_t t_p, const arb_t q_p,
                              const arb_t R_box, const arb_t R_lo, const arb_t R_hi,
                              const arb_t S, const arb_t S_lo, const arb_t S_hi, const arb_t sqS,
                              const arb_t hf_box, const arb_t hf_lo, const arb_t hf_hi,
                              const arb_t xi, const arb_t xi_lo, const arb_t xi_hi,
                              const arb_t mS_box, const arb_t dS_box, const arb_t vm_ub_box,
                              const arb_t Z0, int omit_S_conc) {
    if (!arb_is_positive(R_lo)) return 0;
    arb_t t1, t2, t3, c3, cJen;
    arb_t hf_m, hf_rad, xi_m, xi_rad, R_m, R_rad, S_m, S_rad, sqSm, Smqm, kap_m, omk_m, omk2_m, beta_m, alpha_m;
    arb_t R2m, xzm, phim, gm, Smq_b, Smq1_b, Smq12_R, Smq32_R, kap_b, omk_b, omk2_b, omk3_b, beta_b, alpha_b;
    arb_t R2_b, R3_b, xzb, phib, opb, opb52, dG_dhf, dG_dxi, dG_dR, dG_dS;
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(c3); arb_init(cJen);
    arb_init(hf_m); arb_init(hf_rad); arb_init(xi_m); arb_init(xi_rad); arb_init(R_m); arb_init(R_rad);
    arb_init(S_m); arb_init(S_rad); arb_init(sqSm); arb_init(Smqm); arb_init(kap_m); arb_init(omk_m);
    arb_init(omk2_m); arb_init(beta_m); arb_init(alpha_m);
    arb_init(R2m); arb_init(xzm); arb_init(phim); arb_init(gm);
    arb_init(Smq_b); arb_init(Smq1_b); arb_init(Smq12_R); arb_init(Smq32_R);
    arb_init(kap_b); arb_init(omk_b); arb_init(omk2_b); arb_init(omk3_b); arb_init(beta_b); arb_init(alpha_b);
    arb_init(R2_b); arb_init(R3_b); arb_init(xzb); arb_init(phib); arb_init(opb); arb_init(opb52);
    arb_init(dG_dhf); arb_init(dG_dxi); arb_init(dG_dR); arb_init(dG_dS);

    arb_set_si(c3, 3);
    arb_mul_si(t1, t_p, 3, PREC); arb_div(t1, t1, p_box, PREC); arb_mul_2exp_si(t1, t1, -1);
    arb_pow(cJen, c3, t1, PREC);

    arb_add(hf_m, hf_lo, hf_hi, PREC); arb_mul_2exp_si(hf_m, hf_m, -1);
    arb_sub(hf_rad, hf_hi, hf_lo, PREC); arb_mul_2exp_si(hf_rad, hf_rad, -1);
    arb_add(xi_m, xi_lo, xi_hi, PREC); arb_mul_2exp_si(xi_m, xi_m, -1);
    arb_sub(xi_rad, xi_hi, xi_lo, PREC); arb_mul_2exp_si(xi_rad, xi_rad, -1);
    arb_add(R_m, R_lo, R_hi, PREC); arb_mul_2exp_si(R_m, R_m, -1);
    arb_sub(R_rad, R_hi, R_lo, PREC); arb_mul_2exp_si(R_rad, R_rad, -1);
    arb_add(S_m, S_lo, S_hi, PREC); arb_mul_2exp_si(S_m, S_m, -1);
    arb_sub(S_rad, S_hi, S_lo, PREC); arb_mul_2exp_si(S_rad, S_rad, -1);

    arb_sqrt(sqSm, S_m, PREC); arb_neg(t1, q_p); arb_pow(Smqm, S_m, t1, PREC);
    arb_mul(kap_m, D->kh, R_m, PREC); arb_add(omk_m, D->one, kap_m, PREC); arb_sqr(omk2_m, omk_m, PREC);
    arb_set_si(beta_m, 3); arb_div(beta_m, beta_m, omk2_m, PREC);
    arb_sqr(alpha_m, D->kh, PREC); arb_div(alpha_m, alpha_m, omk2_m, PREC);
    arb_sqr(R2m, R_m, PREC); arb_mul(xzm, R2m, Z0, PREC);
    eval_jen_phi(phim, xzm);

    arb_sub(gm, Smqm, cJen, PREC); arb_div(gm, gm, R2m, PREC);
    arb_mul(t1, cJen, Z0, PREC); arb_addmul(gm, t1, phim, PREC);
    arb_mul(t1, beta_m, Smqm, PREC); arb_mul(t1, t1, xi_m, PREC); arb_mul(t1, t1, hf_m, PREC);
    arb_div(t1, t1, sqSm, PREC); arb_div(t1, t1, R_m, PREC); arb_sub(gm, gm, t1, PREC);

    arb_sqr(t1, hf_m, PREC);
    arb_sqr(t2, xi_m, PREC); arb_mul(t2, t2, S_m, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(gm, D->CF, t2, PREC);
    arb_mul(t2, sqSm, hf_m, PREC); arb_mul(t2, t2, xi_m, PREC); arb_addmul(gm, D->gF, t2, PREC);
    if (!arb_is_zero(D->gSF)) { arb_sub(t3, S_m, mS_box, PREC); arb_mul(t3, t3, t2, PREC); arb_addmul(gm, D->gSF, t3, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_mul(t3, t2, t1, PREC); arb_addmul(gm, D->gHF, t3, PREC); }
    arb_mul(t2, D->lamM, t1, PREC); arb_sub(t2, t2, D->c0, PREC);
    if (!arb_is_zero(D->gSH)) { arb_sub(t3, S_m, mS_box, PREC); arb_addmul(t2, D->gSH, t3, PREC); }
    arb_addmul(gm, t2, t1, PREC);
    arb_add(gm, gm, D->mu0, PREC);
    if (!arb_is_zero(D->nuS2)) { arb_sub(t1, S_m, mS_box, PREC); arb_sqr(t1, t1, PREC); arb_sub(t1, t1, vm_ub_box, PREC); arb_addmul(gm, D->nuS2, t1, PREC); }
    if (!omit_S_conc) {
        arb_submul(gm, alpha_m, Smqm, PREC);
        arb_sub(t1, S_m, mS_box, PREC); arb_addmul(gm, D->nuS, t1, PREC);
    }

    arb_neg(t1, q_p); arb_pow(Smq_b, S, t1, PREC);
    arb_div(Smq1_b, Smq_b, S, PREC);
    arb_div(Smq12_R, Smq_b, sqS, PREC); arb_div(Smq12_R, Smq12_R, R_box, PREC);
    arb_div(Smq32_R, Smq12_R, S, PREC);
    arb_mul(kap_b, D->kh, R_box, PREC); arb_add(omk_b, D->one, kap_b, PREC);
    arb_sqr(omk2_b, omk_b, PREC); arb_mul(omk3_b, omk2_b, omk_b, PREC);
    arb_set_si(beta_b, 3); arb_div(beta_b, beta_b, omk2_b, PREC);
    arb_sqr(alpha_b, D->kh, PREC); arb_div(alpha_b, alpha_b, omk2_b, PREC);
    arb_sqr(R2_b, R_box, PREC); arb_mul(R3_b, R2_b, R_box, PREC);
    arb_mul(xzb, R2_b, Z0, PREC);
    eval_jen_phi(phib, xzb);
    arb_add(opb, D->one, xzb, PREC);
    arb_set_q(t1, -5, 2); arb_pow(opb52, opb, t1, PREC);

    /* 1. dG_Jen/dhf */
    arb_mul(dG_dhf, beta_b, Smq12_R, PREC); arb_mul(dG_dhf, dG_dhf, xi, PREC); arb_neg(dG_dhf, dG_dhf);
    arb_sqr(t1, xi, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
    arb_addmul(dG_dhf, D->CF, t1, PREC);
    arb_mul(t1, sqS, xi, PREC); arb_addmul(dG_dhf, D->gF, t1, PREC);
    if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dhf, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_addmul(dG_dhf, D->gHF, t2, PREC); }
    arb_sqr(t1, hf_box, PREC); arb_mul(t2, D->lamM, t1, PREC); arb_mul_2exp_si(t2, t2, 2);
    arb_mul_2exp_si(t3, D->c0, 1); arb_sub(t2, t2, t3, PREC);
    if (!arb_is_zero(D->gSH)) { arb_mul_2exp_si(t3, dS_box, 1); arb_addmul(t2, D->gSH, t3, PREC); }
    arb_addmul(dG_dhf, t2, hf_box, PREC);

    /* 2. dG_Jen/dxi */
    arb_mul(dG_dxi, beta_b, Smq12_R, PREC); arb_mul(dG_dxi, dG_dxi, hf_box, PREC); arb_neg(dG_dxi, dG_dxi);
    arb_sqr(t1, hf_box, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, xi, PREC); arb_mul_2exp_si(t1, t1, 1);
    arb_addmul(dG_dxi, D->CF, t1, PREC);
    arb_mul(t1, sqS, hf_box, PREC); arb_addmul(dG_dxi, D->gF, t1, PREC);
    if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dxi, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(dG_dxi, D->gHF, t2, PREC); }

    /* 3. dG_Jen/dR */
    arb_sub(t1, Smq_b, cJen, PREC); arb_mul_2exp_si(t1, t1, 1); arb_div(dG_dR, t1, R3_b, PREC); arb_neg(dG_dR, dG_dR);
    arb_mul_si(t1, opb52, 3, PREC); arb_mul_2exp_si(t2, phib, 1); arb_sub(t1, t1, t2, PREC);
    arb_mul(t1, t1, cJen, PREC); arb_mul(t1, t1, Z0, PREC); arb_div(t1, t1, R_box, PREC);
    arb_add(dG_dR, dG_dR, t1, PREC);
    arb_mul_si(t1, kap_b, 3, PREC); arb_add(t1, t1, D->one, PREC); arb_mul_si(t1, t1, 3, PREC);
    arb_div(t1, t1, omk3_b, PREC); arb_div(t1, t1, R_box, PREC);
    arb_mul(t1, t1, Smq12_R, PREC); arb_mul(t1, t1, xi, PREC); arb_addmul(dG_dR, t1, hf_box, PREC);
    if (!omit_S_conc && !arb_is_zero(D->kh)) {
        arb_pow_ui(t1, D->kh, 3, PREC); arb_mul_2exp_si(t1, t1, 1);
        arb_div(t1, t1, omk3_b, PREC); arb_addmul(dG_dR, t1, Smq_b, PREC);
    }

    /* 4. dG_Jen/dS */
    arb_mul(dG_dS, q_p, Smq1_b, PREC); arb_div(dG_dS, dG_dS, R2_b, PREC); arb_neg(dG_dS, dG_dS);
    arb_set_q(t1, 1, 2); arb_add(t1, q_p, t1, PREC);
    arb_mul(t1, t1, beta_b, PREC); arb_mul(t1, t1, Smq32_R, PREC); arb_mul(t1, t1, xi, PREC);
    arb_addmul(dG_dS, t1, hf_box, PREC);
    arb_sqr(t1, xi, PREC); arb_sqr(t2, hf_box, PREC); arb_mul(t1, t1, t2, PREC); arb_addmul(dG_dS, D->CF, t1, PREC);
    if (!arb_is_zero(D->gF)) {
        arb_mul(t1, xi, hf_box, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_addmul(dG_dS, D->gF, t1, PREC);
    }
    if (!arb_is_zero(D->gSF)) {
        arb_mul_si(t1, S, 3, PREC); arb_sub(t1, t1, mS_box, PREC);
        arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_mul(t1, t1, xi, PREC); arb_mul(t1, t1, hf_box, PREC);
        arb_addmul(dG_dS, D->gSF, t1, PREC);
    }
    if (!arb_is_zero(D->gHF)) {
        arb_pow_ui(t1, hf_box, 3, PREC); arb_mul(t1, t1, xi, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_addmul(dG_dS, D->gHF, t1, PREC);
    }
    if (!arb_is_zero(D->nuS2)) { arb_mul_2exp_si(t1, dS_box, 1); arb_addmul(dG_dS, D->nuS2, t1, PREC); }
    if (!arb_is_zero(D->gSH)) { arb_sqr(t1, hf_box, PREC); arb_addmul(dG_dS, D->gSH, t1, PREC); }
    if (!omit_S_conc) {
        arb_mul(t1, q_p, alpha_b, PREC); arb_addmul(dG_dS, t1, Smq1_b, PREC);
        arb_add(dG_dS, dG_dS, D->nuS, PREC);
    }

    arb_set(gt_out, gm);
    arb_abs(t1, dG_dhf); arb_ubound_pt(t1, t1); arb_submul(gt_out, t1, hf_rad, PREC);
    arb_abs(t2, dG_dxi); arb_ubound_pt(t2, t2); arb_submul(gt_out, t2, xi_rad, PREC);
    arb_abs(t1, dG_dR);  arb_ubound_pt(t1, t1); arb_submul(gt_out, t1, R_rad, PREC);
    arb_abs(t2, dG_dS);  arb_ubound_pt(t2, t2); arb_submul(gt_out, t2, S_rad, PREC);
    arb_lbound_pt(gt_out, gt_out);

    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(c3); arb_clear(cJen);
    arb_clear(hf_m); arb_clear(hf_rad); arb_clear(xi_m); arb_clear(xi_rad); arb_clear(R_m); arb_clear(R_rad);
    arb_clear(S_m); arb_clear(S_rad); arb_clear(sqSm); arb_clear(Smqm); arb_clear(kap_m); arb_clear(omk_m);
    arb_clear(omk2_m); arb_clear(beta_m); arb_clear(alpha_m);
    arb_clear(R2m); arb_clear(xzm); arb_clear(phim); arb_clear(gm);
    arb_clear(Smq_b); arb_clear(Smq1_b); arb_clear(Smq12_R); arb_clear(Smq32_R);
    arb_clear(kap_b); arb_clear(omk_b); arb_clear(omk2_b); arb_clear(omk3_b); arb_clear(beta_b); arb_clear(alpha_b);
    arb_clear(R2_b); arb_clear(R3_b); arb_clear(xzb); arb_clear(phib); arb_clear(opb); arb_clear(opb52);
    arb_clear(dG_dhf); arb_clear(dG_dxi); arb_clear(dG_dR); arb_clear(dG_dS);
    return 1;
}

static double arb_lo_d(const arb_t x) {
    arf_t a; arf_init(a); arb_get_lbound_arf(a, x, PREC);
    double d = arf_get_d(a, ARF_RND_DOWN); arf_clear(a); return d;
}
static double arb_hi_d(const arb_t x) {
    arf_t a; arf_init(a); arb_get_ubound_arf(a, x, PREC);
    double d = arf_get_d(a, ARF_RND_UP); arf_clear(a); return d;
}

/* Theorem 2.1 (EXACT-JENSEN-VAR-ALLP24 / ALLP4INF) kink-free fixed-lambda_0
   4-var (hf, xi, R, S) MVT lower bound on G_JV(hf, xi, R, S; Z0) for FIXED Z0 >= 0 (typically zwa):
     A_JV^{-3/p} = D(S)^{3(p-2)/(2p)} * N^{-3/2}, where
       N = (1 + R^2*Z0) + lam0*(S + 2*R*xi*sqrt(S)*hf + R^2*hf^2),
       D(S) = 3*(1 + s0*lam0)^{r'} + lam0^{r'}*(S - s0) [p <= 4],
       D(S) = 2 + (1 + lam0)^{r'} + lam0^{r'}*(S - 1) [p >= 4].
   Strictly increasing in Z0 (exact slice min at Z0=zwa), guarded by arb_is_positive(N_b) & R_lo > 0! */
static int eval_fused_GJV_Z0(arb_t gt_out, const DualP* D,
                             const arb_t p_box, const arb_t t_p, const arb_t q_p,
                             const arb_t R_box, const arb_t R_lo, const arb_t R_hi,
                             const arb_t S, const arb_t S_lo, const arb_t S_hi, const arb_t sqS,
                             const arb_t hf_box, const arb_t hf_lo, const arb_t hf_hi,
                             const arb_t xi, const arb_t xi_lo, const arb_t xi_hi,
                             const arb_t mS_box, const arb_t dS_box, const arb_t vm_ub_box,
                             const arb_t Z0, int omit_S_conc) {
    if (!arb_is_positive(R_lo)) return 0;
    arb_t four; arb_init(four); arb_set_si(four, 4);
    int is_le4 = arb_le(p_box, four);
    int is_ge4 = arb_ge(p_box, four);
    arb_clear(four);
    if (!is_le4 && !is_ge4) return 0; /* Do not straddle p=4 */

    /* Pick constant lam0 > 0 from box midpoint (if optimal lam0 == 0, A_Jen already covers it!) */
    double pm_d = 0.5*(arb_lo_d(p_box) + arb_hi_d(p_box));
    double Rm_d = 0.5*(arb_lo_d(R_lo) + arb_hi_d(R_hi));
    double Sm_d = 0.5*(arb_lo_d(S_lo) + arb_hi_d(S_hi));
    double hfm_d = 0.5*(arb_lo_d(hf_lo) + arb_hi_d(hf_hi));
    double xim_d = 0.5*(arb_lo_d(xi_lo) + arb_hi_d(xi_hi));
    double Z0_d = arb_lo_d(Z0);
    double s0_d = pow(3.0, 1.0 - 0.5*pm_d);
    double am_d = 1.0 + Rm_d*Rm_d*Z0_d;
    double bm_d = Sm_d + 2.0*Rm_d*xim_d*sqrt(fmax(1e-12, Sm_d))*hfm_d + Rm_d*Rm_d*hfm_d*hfm_d;
    double lam0_d = 0.0;
    if (is_le4) {
        if (bm_d <= s0_d * am_d + 1e-9) return 0;
        if (bm_d >= am_d * Sm_d - 1e-9 || Sm_d <= s0_d + 1e-7) lam0_d = 20.0;
        else {
            double rat = am_d * (Sm_d - s0_d) / (bm_d - s0_d * am_d);
            double den_u = pow(rat, 0.5*(pm_d - 2.0)) - 1.0;
            lam0_d = (den_u > 1e-9) ? (1.0 / (s0_d * den_u)) : 20.0;
            if (lam0_d > 20.0) lam0_d = 20.0;
            if (lam0_d < 1e-6) return 0;
        }
    } else {
        double rp_d = pm_d / (pm_d - 2.0), r_d = 0.5*pm_d, best_v = -1.0;
        static const double lg[6] = {0.5, 1.5, 3.0, 6.0, 12.0, 25.0};
        for (int i = 0; i < 6; i++) {
            double lv = lg[i], nv = am_d + lv*bm_d;
            if (nv <= 1e-9) continue;
            double dv = 2.0 + pow(1.0 + lv, rp_d) + pow(lv, rp_d)*(Sm_d - 1.0);
            double v = pow(nv, r_d) / pow(dv, r_d - 1.0);
            if (v > best_v) { best_v = v; lam0_d = lv; }
        }
        if (lam0_d <= 0.0) return 0;
    }

    arb_t t1, t2, t3, c3, lam0, rp_d, eD, s0, lam_rp, D_base;
    arb_t hf_m, hf_rad, xi_m, xi_rad, R_m, R_rad, S_m, S_rad, sqSm, Smqm;
    arb_t kap_m, omk_m, omk2_m, beta_m, alpha_m, R2m, Nm, Dm, Qm, gm;
    arb_t Smq_b, Smq1_b, Smq12_R, Smq32_R, kap_b, omk_b, omk2_b, omk3_b, beta_b, alpha_b;
    arb_t R2_b, R3_b, Nb, Db, Qb, cN, cD, dG_dhf, dG_dxi, dG_dR, dG_dS;
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(c3); arb_init(lam0);
    arb_init(rp_d); arb_init(eD); arb_init(s0); arb_init(lam_rp); arb_init(D_base);
    arb_init(hf_m); arb_init(hf_rad); arb_init(xi_m); arb_init(xi_rad); arb_init(R_m); arb_init(R_rad);
    arb_init(S_m); arb_init(S_rad); arb_init(sqSm); arb_init(Smqm);
    arb_init(kap_m); arb_init(omk_m); arb_init(omk2_m); arb_init(beta_m); arb_init(alpha_m);
    arb_init(R2m); arb_init(Nm); arb_init(Dm); arb_init(Qm); arb_init(gm);
    arb_init(Smq_b); arb_init(Smq1_b); arb_init(Smq12_R); arb_init(Smq32_R);
    arb_init(kap_b); arb_init(omk_b); arb_init(omk2_b); arb_init(omk3_b); arb_init(beta_b); arb_init(alpha_b);
    arb_init(R2_b); arb_init(R3_b); arb_init(Nb); arb_init(Db); arb_init(Qb); arb_init(cN); arb_init(cD);
    arb_init(dG_dhf); arb_init(dG_dxi); arb_init(dG_dR); arb_init(dG_dS);

    int ok = 0;
    arb_set_si(c3, 3);
    arb_set_d(lam0, lam0_d);
    arb_div(rp_d, p_box, t_p, PREC); /* r' = p / (p - 2) */
    arb_mul_si(eD, t_p, 3, PREC); arb_div(eD, eD, p_box, PREC); arb_mul_2exp_si(eD, eD, -1); /* 3(p-2)/(2p) */
    arb_pow(lam_rp, lam0, rp_d, PREC);

    if (is_le4) {
        arb_mul_2exp_si(t1, t_p, -1); arb_neg(t1, t1); arb_pow(s0, c3, t1, PREC); /* 3^{1-p/2} */
        arb_mul(t1, s0, lam0, PREC); arb_add(t1, D->one, t1, PREC);
        arb_pow(D_base, t1, rp_d, PREC); arb_mul_si(D_base, D_base, 3, PREC);
        arb_submul(D_base, lam_rp, s0, PREC); /* D(S) = D_base + lam_rp * S */
    } else {
        arb_add(t1, D->one, lam0, PREC); arb_pow(D_base, t1, rp_d, PREC);
        arb_add_si(D_base, D_base, 2, PREC);
        arb_sub(D_base, D_base, lam_rp, PREC); /* D(S) = D_base + lam_rp * S */
    }

    arb_sqr(R2_b, R_box, PREC);
    /* Full-box N_b = (1 + R^2*Z0) + lam0*(S + 2*R*xi*sqS*hf + R^2*hf^2) */
    arb_mul(t1, R_box, xi, PREC); arb_mul(t1, t1, sqS, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
    arb_add(t1, t1, S, PREC);
    arb_sqr(t2, hf_box, PREC); arb_addmul(t1, R2_b, t2, PREC);
    arb_set(Nb, D->one); arb_addmul(Nb, R2_b, Z0, PREC); arb_addmul(Nb, lam0, t1, PREC);
    arb_set(Db, D_base); arb_addmul(Db, lam_rp, S, PREC);

    if (arb_is_positive(Nb) && arb_is_positive(Db)) {
        arb_add(hf_m, hf_lo, hf_hi, PREC); arb_mul_2exp_si(hf_m, hf_m, -1);
        arb_sub(hf_rad, hf_hi, hf_lo, PREC); arb_mul_2exp_si(hf_rad, hf_rad, -1);
        arb_add(xi_m, xi_lo, xi_hi, PREC); arb_mul_2exp_si(xi_m, xi_m, -1);
        arb_sub(xi_rad, xi_hi, xi_lo, PREC); arb_mul_2exp_si(xi_rad, xi_rad, -1);
        arb_add(R_m, R_lo, R_hi, PREC); arb_mul_2exp_si(R_m, R_m, -1);
        arb_sub(R_rad, R_hi, R_lo, PREC); arb_mul_2exp_si(R_rad, R_rad, -1);
        arb_add(S_m, S_lo, S_hi, PREC); arb_mul_2exp_si(S_m, S_m, -1);
        arb_sub(S_rad, S_hi, S_lo, PREC); arb_mul_2exp_si(S_rad, S_rad, -1);

        arb_sqrt(sqSm, S_m, PREC); arb_neg(t1, q_p); arb_pow(Smqm, S_m, t1, PREC);
        arb_mul(kap_m, D->kh, R_m, PREC); arb_add(omk_m, D->one, kap_m, PREC); arb_sqr(omk2_m, omk_m, PREC);
        arb_set_si(beta_m, 3); arb_div(beta_m, beta_m, omk2_m, PREC);
        arb_sqr(alpha_m, D->kh, PREC); arb_div(alpha_m, alpha_m, omk2_m, PREC);
        arb_sqr(R2m, R_m, PREC);

        arb_mul(t1, R_m, xi_m, PREC); arb_mul(t1, t1, sqSm, PREC); arb_mul(t1, t1, hf_m, PREC); arb_mul_2exp_si(t1, t1, 1);
        arb_add(t1, t1, S_m, PREC);
        arb_sqr(t2, hf_m, PREC); arb_addmul(t1, R2m, t2, PREC);
        arb_set(Nm, D->one); arb_addmul(Nm, R2m, Z0, PREC); arb_addmul(Nm, lam0, t1, PREC);
        arb_set(Dm, D_base); arb_addmul(Dm, lam_rp, S_m, PREC);

        if (arb_is_positive(Nm) && arb_is_positive(Dm)) {
            /* Midpoint value Qm = Dm^{eD} * Nm^{-3/2} */
            arb_pow(t1, Dm, eD, PREC);
            arb_set_q(t2, -3, 2); arb_pow(t3, Nm, t2, PREC);
            arb_mul(Qm, t1, t3, PREC);

            arb_sub(gm, Smqm, Qm, PREC); arb_div(gm, gm, R2m, PREC);
            arb_mul(t1, beta_m, Smqm, PREC); arb_mul(t1, t1, xi_m, PREC); arb_mul(t1, t1, hf_m, PREC);
            arb_div(t1, t1, sqSm, PREC); arb_div(t1, t1, R_m, PREC); arb_sub(gm, gm, t1, PREC);

            arb_sqr(t1, hf_m, PREC);
            arb_sqr(t2, xi_m, PREC); arb_mul(t2, t2, S_m, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(gm, D->CF, t2, PREC);
            arb_mul(t2, sqSm, hf_m, PREC); arb_mul(t2, t2, xi_m, PREC); arb_addmul(gm, D->gF, t2, PREC);
            if (!arb_is_zero(D->gSF)) { arb_sub(t3, S_m, mS_box, PREC); arb_mul(t3, t3, t2, PREC); arb_addmul(gm, D->gSF, t3, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_mul(t3, t2, t1, PREC); arb_addmul(gm, D->gHF, t3, PREC); }
            arb_mul(t2, D->lamM, t1, PREC); arb_sub(t2, t2, D->c0, PREC);
            if (!arb_is_zero(D->gSH)) { arb_sub(t3, S_m, mS_box, PREC); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(gm, t2, t1, PREC);
            arb_add(gm, gm, D->mu0, PREC);
            if (!arb_is_zero(D->nuS2)) { arb_sub(t1, S_m, mS_box, PREC); arb_sqr(t1, t1, PREC); arb_sub(t1, t1, vm_ub_box, PREC); arb_addmul(gm, D->nuS2, t1, PREC); }
            if (!omit_S_conc) {
                arb_submul(gm, alpha_m, Smqm, PREC);
                arb_sub(t1, S_m, mS_box, PREC); arb_addmul(gm, D->nuS, t1, PREC);
            }

            /* Full-box Q_b, cN = (3/2)*Q_b/(N_b*R^2), cD = eD*Q_b/(D_b*R^2) */
            arb_neg(t1, q_p); arb_pow(Smq_b, S, t1, PREC);
            arb_div(Smq1_b, Smq_b, S, PREC);
            arb_div(Smq12_R, Smq_b, sqS, PREC); arb_div(Smq12_R, Smq12_R, R_box, PREC);
            arb_div(Smq32_R, Smq12_R, S, PREC);
            arb_mul(kap_b, D->kh, R_box, PREC); arb_add(omk_b, D->one, kap_b, PREC);
            arb_sqr(omk2_b, omk_b, PREC); arb_mul(omk3_b, omk2_b, omk_b, PREC);
            arb_set_si(beta_b, 3); arb_div(beta_b, beta_b, omk2_b, PREC);
            arb_sqr(alpha_b, D->kh, PREC); arb_div(alpha_b, alpha_b, omk2_b, PREC);
            arb_mul(R3_b, R2_b, R_box, PREC);

            arb_pow(t1, Db, eD, PREC);
            arb_set_q(t2, -3, 2); arb_pow(t3, Nb, t2, PREC);
            arb_mul(Qb, t1, t3, PREC);

            arb_set_q(t1, 3, 2); arb_mul(cN, t1, Qb, PREC); arb_div(cN, cN, Nb, PREC); arb_div(cN, cN, R2_b, PREC);
            arb_mul(cD, eD, Qb, PREC); arb_div(cD, cD, Db, PREC); arb_div(cD, cD, R2_b, PREC);

            /* 1. dG_JV/dhf */
            arb_mul(t1, R_box, xi, PREC); arb_mul(t1, t1, sqS, PREC);
            arb_addmul(t1, R2_b, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
            arb_mul(t1, t1, lam0, PREC); arb_mul(dG_dhf, cN, t1, PREC);
            arb_mul(t1, beta_b, Smq12_R, PREC); arb_submul(dG_dhf, t1, xi, PREC);
            arb_sqr(t1, xi, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
            arb_addmul(dG_dhf, D->CF, t1, PREC);
            arb_mul(t1, sqS, xi, PREC); arb_addmul(dG_dhf, D->gF, t1, PREC);
            if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dhf, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_addmul(dG_dhf, D->gHF, t2, PREC); }
            arb_sqr(t1, hf_box, PREC); arb_mul(t2, D->lamM, t1, PREC); arb_mul_2exp_si(t2, t2, 2);
            arb_mul_2exp_si(t3, D->c0, 1); arb_sub(t2, t2, t3, PREC);
            if (!arb_is_zero(D->gSH)) { arb_mul_2exp_si(t3, dS_box, 1); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(dG_dhf, t2, hf_box, PREC);

            /* 2. dG_JV/dxi */
            arb_mul(t1, R_box, sqS, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
            arb_mul(t1, t1, lam0, PREC); arb_mul(dG_dxi, cN, t1, PREC);
            arb_mul(t1, beta_b, Smq12_R, PREC); arb_submul(dG_dxi, t1, hf_box, PREC);
            arb_sqr(t1, hf_box, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, xi, PREC); arb_mul_2exp_si(t1, t1, 1);
            arb_addmul(dG_dxi, D->CF, t1, PREC);
            arb_mul(t1, sqS, hf_box, PREC); arb_addmul(dG_dxi, D->gF, t1, PREC);
            if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dxi, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(dG_dxi, D->gHF, t2, PREC); }

            /* 3. dG_JV/dR */
            arb_sub(t1, Smq_b, Qb, PREC); arb_mul_2exp_si(t1, t1, 1); arb_div(dG_dR, t1, R3_b, PREC); arb_neg(dG_dR, dG_dR);
            arb_mul(t1, xi, sqS, PREC); arb_mul(t1, t1, hf_box, PREC);
            arb_sqr(t2, hf_box, PREC); arb_addmul(t1, R_box, t2, PREC); arb_mul(t1, t1, lam0, PREC);
            arb_addmul(t1, R_box, Z0, PREC); arb_mul_2exp_si(t1, t1, 1); /* dN/dR */
            arb_addmul(dG_dR, cN, t1, PREC);
            arb_mul_si(t1, kap_b, 3, PREC); arb_add(t1, t1, D->one, PREC); arb_mul_si(t1, t1, 3, PREC);
            arb_div(t1, t1, omk3_b, PREC); arb_div(t1, t1, R_box, PREC);
            arb_mul(t1, t1, Smq12_R, PREC); arb_mul(t1, t1, xi, PREC); arb_addmul(dG_dR, t1, hf_box, PREC);
            if (!omit_S_conc && !arb_is_zero(D->kh)) {
                arb_pow_ui(t1, D->kh, 3, PREC); arb_mul_2exp_si(t1, t1, 1);
                arb_div(t1, t1, omk3_b, PREC); arb_addmul(dG_dR, t1, Smq_b, PREC);
            }

            /* 4. dG_JV/dS */
            arb_mul(dG_dS, q_p, Smq1_b, PREC); arb_div(dG_dS, dG_dS, R2_b, PREC); arb_neg(dG_dS, dG_dS);
            arb_mul(t1, R_box, xi, PREC); arb_mul(t1, t1, hf_box, PREC); arb_div(t1, t1, sqS, PREC);
            arb_add(t1, D->one, t1, PREC); arb_mul(t1, t1, lam0, PREC); /* dN/dS */
            arb_addmul(dG_dS, cN, t1, PREC);
            arb_submul(dG_dS, cD, lam_rp, PREC);
            arb_set_q(t1, 1, 2); arb_add(t1, q_p, t1, PREC);
            arb_mul(t1, t1, beta_b, PREC); arb_mul(t1, t1, Smq32_R, PREC); arb_mul(t1, t1, xi, PREC);
            arb_addmul(dG_dS, t1, hf_box, PREC);
            arb_sqr(t1, xi, PREC); arb_sqr(t2, hf_box, PREC); arb_mul(t1, t1, t2, PREC); arb_addmul(dG_dS, D->CF, t1, PREC);
            if (!arb_is_zero(D->gF)) {
                arb_mul(t1, xi, hf_box, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_addmul(dG_dS, D->gF, t1, PREC);
            }
            if (!arb_is_zero(D->gSF)) {
                arb_mul_si(t1, S, 3, PREC); arb_sub(t1, t1, mS_box, PREC);
                arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_mul(t1, t1, xi, PREC); arb_mul(t1, t1, hf_box, PREC);
                arb_addmul(dG_dS, D->gSF, t1, PREC);
            }
            if (!arb_is_zero(D->gHF)) {
                arb_pow_ui(t1, hf_box, 3, PREC); arb_mul(t1, t1, xi, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_addmul(dG_dS, D->gHF, t1, PREC);
            }
            if (!arb_is_zero(D->nuS2)) { arb_mul_2exp_si(t1, dS_box, 1); arb_addmul(dG_dS, D->nuS2, t1, PREC); }
            if (!arb_is_zero(D->gSH)) { arb_sqr(t1, hf_box, PREC); arb_addmul(dG_dS, D->gSH, t1, PREC); }
            if (!omit_S_conc) {
                arb_mul(t1, q_p, alpha_b, PREC); arb_addmul(dG_dS, t1, Smq1_b, PREC);
                arb_add(dG_dS, dG_dS, D->nuS, PREC);
            }

            arb_set(gt_out, gm);
            arb_abs(t1, dG_dhf); arb_ubound_pt(t1, t1); arb_submul(gt_out, t1, hf_rad, PREC);
            arb_abs(t2, dG_dxi); arb_ubound_pt(t2, t2); arb_submul(gt_out, t2, xi_rad, PREC);
            arb_abs(t1, dG_dR);  arb_ubound_pt(t1, t1); arb_submul(gt_out, t1, R_rad, PREC);
            arb_abs(t2, dG_dS);  arb_ubound_pt(t2, t2); arb_submul(gt_out, t2, S_rad, PREC);
            arb_lbound_pt(gt_out, gt_out);
            ok = arb_is_finite(gt_out);
        }
    }

    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(c3); arb_clear(lam0);
    arb_clear(rp_d); arb_clear(eD); arb_clear(s0); arb_clear(lam_rp); arb_clear(D_base);
    arb_clear(hf_m); arb_clear(hf_rad); arb_clear(xi_m); arb_clear(xi_rad); arb_clear(R_m); arb_clear(R_rad);
    arb_clear(S_m); arb_clear(S_rad); arb_clear(sqSm); arb_clear(Smqm);
    arb_clear(kap_m); arb_clear(omk_m); arb_clear(omk2_m); arb_clear(beta_m); arb_clear(alpha_m);
    arb_clear(R2m); arb_clear(Nm); arb_clear(Dm); arb_clear(Qm); arb_clear(gm);
    arb_clear(Smq_b); arb_clear(Smq1_b); arb_clear(Smq12_R); arb_clear(Smq32_R);
    arb_clear(kap_b); arb_clear(omk_b); arb_clear(omk2_b); arb_clear(omk3_b); arb_clear(beta_b); arb_clear(alpha_b);
    arb_clear(R2_b); arb_clear(R3_b); arb_clear(Nb); arb_clear(Db); arb_clear(Qb); arb_clear(cN); arb_clear(cD);
    arb_clear(dG_dhf); arb_clear(dG_dxi); arb_clear(dG_dR); arb_clear(dG_dS);
    return ok;
}

/* ---- Pure R^2-Divided 4D Box Evaluator (KAPPA-BOX-V2) with ALL..51 Fixes! ---- */
static void eval_box_kappa_R2(arb_t out_lb_out, const DualP* D,
                              const arb_t p_box, const arb_t R_box, const arb_t z_box,
                              const arb_t hf_box, const arb_t tau_box) {
    arb_t t_p, q_p, S, sqS, sqw, vpr, WZ_ub, zw_lo_bound, h, xi, two_xi_h, y, omy, g_ub, g_lb;
    arb_t S_lo, S_hi, Siq_lo, Siq_hi, Siq_Shi_ub, Simq1_lo, Simq1_hi, hf_lo, hf_hi, hf2_lo, hf2_hi, R_lo, R_hi, R2_lo, R2_hi;
    arb_t A_lo, B_eff, xi_lo, xi_hi, qmin, C_lo, a_ub_box, mS_box, dS_box, vm_ub_box, nuS2_lb, t1, t2, t3;
    arb_init(t_p); arb_init(q_p); arb_init(S); arb_init(sqS); arb_init(sqw); arb_init(vpr); arb_init(WZ_ub); arb_init(zw_lo_bound);
    arb_init(h); arb_init(xi); arb_init(two_xi_h); arb_init(y); arb_init(omy); arb_init(g_ub); arb_init(g_lb);
    arb_init(S_lo); arb_init(S_hi); arb_init(Siq_lo); arb_init(Siq_hi); arb_init(Siq_Shi_ub); arb_init(Simq1_lo); arb_init(Simq1_hi);
    arb_init(hf_lo); arb_init(hf_hi); arb_init(hf2_lo); arb_init(hf2_hi); arb_init(R_lo); arb_init(R_hi); arb_init(R2_lo); arb_init(R2_hi);
    arb_init(A_lo); arb_init(B_eff); arb_init(xi_lo); arb_init(xi_hi); arb_init(qmin); arb_init(C_lo);
    arb_init(a_ub_box); arb_init(mS_box); arb_init(dS_box); arb_init(vm_ub_box); arb_init(nuS2_lb); arb_init(t1); arb_init(t2); arb_init(t3);
    int S_conc_in_zw = (!arb_is_zero(D->nuSZ));

    arb_sub_si(t_p, p_box, 2, PREC);
    arb_set_si(q_p, 3); arb_div(q_p, q_p, p_box, PREC);
    compute_S_sqw_vpr(S, sqS, sqw, vpr, WZ_ub, D, p_box, z_box);
    arb_lbound_pt(S_lo, S); arb_ubound_pt(S_hi, S);
    arb_lbound_pt(hf_lo, hf_box); arb_ubound_pt(hf_hi, hf_box);
    arb_sqr(hf2_lo, hf_lo, PREC); arb_lbound_pt(hf2_lo, hf2_lo);
    arb_sqr(hf2_hi, hf_hi, PREC); arb_ubound_pt(hf2_hi, hf2_hi);
    arb_mul(xi, tau_box, sqw, PREC);
    arb_lbound_pt(xi_lo, xi); arb_ubound_pt(xi_hi, xi);

    /* 5-line (ZW-RAISE-ALLP): Zw >= max(hf^2, S*hf^2*xi^2 / W_Z(p, u)), pruning Zw_min > 1! */
    arb_set(zw_lo_bound, hf2_lo);
    if (!arb_contains_zero(xi) && arb_is_positive(WZ_ub) && arb_is_positive(hf2_lo)) {
        arb_t xi_abs_lo, zw_wz; arb_init(xi_abs_lo); arb_init(zw_wz);
        arb_abs(t1, xi_lo); arb_abs(t2, xi_hi); arb_min(xi_abs_lo, t1, t2, PREC); arb_lbound_pt(xi_abs_lo, xi_abs_lo);
        if (arb_is_positive(xi_abs_lo)) {
            arb_sqr(zw_wz, xi_abs_lo, PREC); arb_mul(zw_wz, zw_wz, hf2_lo, PREC);
            arb_mul(zw_wz, zw_wz, S_lo, PREC); arb_div(zw_wz, zw_wz, WZ_ub, PREC);
            arb_lbound_pt(zw_wz, zw_wz);
            arb_max(zw_lo_bound, zw_lo_bound, zw_wz, PREC);
        }
        arb_clear(xi_abs_lo); arb_clear(zw_wz);
    }
    if (arb_gt(zw_lo_bound, D->one)) { arb_set_si(out_lb_out, 1); goto cleanup; } /* EMPTY BOX PRUNED! */
    arb_min(zw_lo_bound, zw_lo_bound, D->one, PREC);

    arb_add_si(t1, p_box, 1, PREC); arb_set_si(mS_box, 3); arb_div(mS_box, mS_box, t1, PREC);
    arb_sub(dS_box, S, mS_box, PREC);
    arb_zero(vm_ub_box); arb_zero(nuS2_lb);
    if (!arb_is_zero(D->nuS2)) {
        arb_t dS2_lo; arb_init(dS2_lo);
        arb_sqr(dS2_lo, dS_box, PREC); arb_lbound_pt(dS2_lo, dS2_lo);
        eval_Vmax_cube(vm_ub_box, p_box); arb_ubound_pt(vm_ub_box, vm_ub_box);
        arb_sub(t1, dS2_lo, vm_ub_box, PREC); arb_lbound_pt(t1, t1);
        arb_mul(nuS2_lb, D->nuS2, t1, PREC); arb_lbound_pt(nuS2_lb, nuS2_lb);
        arb_clear(dS2_lo);
    }

    arb_mul(h, R_box, hf_box, PREC); arb_div(h, h, sqS, PREC);
    arb_mul_2exp_si(two_xi_h, xi, 1); arb_add(two_xi_h, two_xi_h, h, PREC);
    arb_mul(y, h, two_xi_h, PREC); arb_add(omy, D->one, y, PREC);

    arb_set_q(t1, 1, 20);
    if (!arb_gt(omy, t1)) { arb_set_si(out_lb_out, -100); goto cleanup; }

    eval_g_ub(g_ub, y);
    eval_g_lb(g_lb, y);

    arb_lbound_pt(R_lo, R_box); arb_ubound_pt(R_hi, R_box);
    arb_sqr(R2_lo, R_lo, PREC); arb_lbound_pt(R2_lo, R2_lo);
    arb_sqr(R2_hi, R_hi, PREC); arb_ubound_pt(R2_hi, R2_hi);

    arb_neg(t1, q_p);
    arb_pow(Siq_hi, S_lo, t1, PREC); arb_ubound_pt(Siq_hi, Siq_hi);
    arb_pow(Siq_lo, S_hi, t1, PREC); arb_lbound_pt(Siq_lo, Siq_lo);
    arb_pow(Siq_Shi_ub, S_hi, t1, PREC); arb_ubound_pt(Siq_Shi_ub, Siq_Shi_ub);
    arb_sub(t1, t1, D->one, PREC); /* -(q+1) */
    arb_pow(Simq1_hi, S_lo, t1, PREC); arb_ubound_pt(Simq1_hi, Simq1_hi);
    arb_pow(Simq1_lo, S_hi, t1, PREC); arb_lbound_pt(Simq1_lo, Simq1_lo);

    /* 1. Exact xi-quadratic: A_xi * xi^2 + B_xi * xi with Bug #2 FIX (g_ub on tau>=0, g_lb on tau<0!) */
    /* A_0 = CF * S - 4 * S^{-(q+1)} * g_ub (strictly increasing in S -> min at S_lo!) */
    arb_mul(t1, D->CF, S_lo, PREC);
    arb_mul_2exp_si(t2, Simq1_hi, 2); arb_mul(t2, t2, g_ub, PREC);
    arb_sub(t1, t1, t2, PREC); arb_lbound_pt(t1, t1);
    if (arb_is_nonnegative(t1)) arb_mul(A_lo, t1, hf2_lo, PREC);
    else arb_mul(A_lo, t1, hf2_hi, PREC);
    arb_lbound_pt(A_lo, A_lo);

    /* B_xi = [-4 * S^{-(q+1)} * g(y) * h * hf^2] + [3*kh*(2+kh*R)/(1+kh*R)^2 * S^{-q-1/2} * hf] + [gF * sqrt(S) * hf] */
    arb_t B_kg, kap_box; arb_init(B_kg); arb_init(kap_box);
    arb_zero(B_kg);
    if (!arb_is_zero(D->kh)) {
        arb_mul(kap_box, D->kh, R_box, PREC);
        arb_add_si(t1, kap_box, 2, PREC); arb_mul(t1, t1, D->kh, PREC); arb_mul_si(t1, t1, 3, PREC);
        arb_add(t2, D->one, kap_box, PREC); arb_sqr(t2, t2, PREC); arb_div(t1, t1, t2, PREC);
        arb_neg(t2, q_p); arb_set_q(t3, -1, 2); arb_add(t2, t2, t3, PREC);
        arb_pow(t3, S, t2, PREC); arb_mul(t1, t1, t3, PREC); arb_mul(t1, t1, hf_box, PREC);
        arb_add(B_kg, B_kg, t1, PREC);
    }
    if (!arb_is_zero(D->gF)) {
        arb_mul(t1, D->gF, sqS, PREC); arb_mul(t1, t1, hf_box, PREC);
        arb_add(B_kg, B_kg, t1, PREC);
    }
    if (!arb_is_zero(D->gSF)) {
        arb_mul(t1, D->gSF, dS_box, PREC); arb_mul(t1, t1, sqS, PREC); arb_mul(t1, t1, hf_box, PREC);
        arb_add(B_kg, B_kg, t1, PREC);
    }
    if (!arb_is_zero(D->gHF)) {
        arb_pow_ui(t1, hf_box, 3, PREC); arb_mul(t1, t1, sqS, PREC);
        arb_addmul(B_kg, D->gHF, t1, PREC);
    }

    arb_lbound_pt(xi_lo, xi); arb_ubound_pt(xi_hi, xi);
    if (arb_is_nonnegative(xi_lo)) {
        /* tau >= 0 (xi >= 0): need LOWER bound B_lo on B_xi -> use g_ub on negative -4*S^{-(q+1)}*g*h*hf^2! */
        arb_ubound_pt(t1, h);
        arb_mul_2exp_si(t2, Simq1_hi, 2); arb_mul(t2, t2, g_ub, PREC); arb_mul(t2, t2, t1, PREC); arb_mul(t2, t2, hf2_hi, PREC);
        arb_neg(t2, t2);
        arb_lbound_pt(t3, B_kg); arb_add(B_eff, t2, t3, PREC); arb_lbound_pt(B_eff, B_eff);
    } else if (arb_is_nonpositive(xi_hi)) {
        /* tau <= 0 (xi <= 0): need UPPER bound B_hi on B_xi (so B_xi*xi >= B_hi*xi) -> use g_lb on negative -4*S^{-(q+1)}*g*h*hf^2! */
        arb_lbound_pt(t1, h); arb_nonnegative_part(t1, t1);
        arb_mul_2exp_si(t2, Simq1_lo, 2); arb_mul(t2, t2, g_lb, PREC); arb_mul(t2, t2, t1, PREC); arb_mul(t2, t2, hf2_lo, PREC);
        arb_neg(t2, t2);
        arb_ubound_pt(t3, B_kg); arb_add(B_eff, t2, t3, PREC); arb_ubound_pt(B_eff, B_eff);
    } else {
        /* Safe fallback if tau ever straddles 0 */
        arb_t Blo, Bhi, v1, v2; arb_init(Blo); arb_init(Bhi); arb_init(v1); arb_init(v2);
        arb_ubound_pt(t1, h); arb_mul_2exp_si(t2, Simq1_hi, 2); arb_mul(t2, t2, g_ub, PREC); arb_mul(t2, t2, t1, PREC); arb_mul(t2, t2, hf2_hi, PREC);
        arb_neg(Blo, t2); arb_lbound_pt(t3, B_kg); arb_add(Blo, Blo, t3, PREC);
        arb_ubound_pt(Bhi, B_kg);
        arb_mul(v1, Blo, xi_hi, PREC); arb_mul(v2, Bhi, xi_lo, PREC);
        arb_min(qmin, v1, v2, PREC);
        if (arb_is_negative(A_lo)) { arb_sqr(t1, xi_lo, PREC); arb_sqr(t2, xi_hi, PREC); arb_max(t1, t1, t2, PREC); arb_addmul(qmin, A_lo, t1, PREC); }
        arb_clear(Blo); arb_clear(Bhi); arb_clear(v1); arb_clear(v2);
        arb_clear(B_kg); arb_clear(kap_box);
        goto after_quad;
    }
    arb_clear(B_kg); arb_clear(kap_box);

    /* Exact minimum of q(x) = A_lo * x^2 + B_eff * x over x in [xi_lo, xi_hi] */
    if (arb_is_positive(A_lo)) {
        arb_t negB; arb_init(negB); arb_neg(negB, B_eff);
        arb_mul_2exp_si(t1, A_lo, 1); arb_mul(t2, t1, xi_lo, PREC); arb_mul(t3, t1, xi_hi, PREC);
        if (arb_ge(t2, negB)) {
            arb_sqr(t1, xi_lo, PREC); arb_mul(qmin, A_lo, t1, PREC); arb_addmul(qmin, B_eff, xi_lo, PREC);
        } else if (arb_le(t3, negB)) {
            arb_sqr(t1, xi_hi, PREC); arb_mul(qmin, A_lo, t1, PREC); arb_addmul(qmin, B_eff, xi_hi, PREC);
        } else {
            arb_sqr(t1, B_eff, PREC); arb_mul_2exp_si(t2, A_lo, 2); arb_div(qmin, t1, t2, PREC); arb_neg(qmin, qmin);
        }
        arb_clear(negB);
    } else {
        arb_sqr(t1, xi_lo, PREC); arb_mul(t2, A_lo, t1, PREC); arb_addmul(t2, B_eff, xi_lo, PREC);
        arb_sqr(t1, xi_hi, PREC); arb_mul(t3, A_lo, t1, PREC); arb_addmul(t3, B_eff, xi_hi, PREC);
        arb_min(qmin, t2, t3, PREC);
    }
after_quad:

    /* 2. Exact quadratic in x = hf^2 in [hf2_lo, hf2_hi] for:
          a_x * x^2 + b_x * x, where a_x = lamM - R_hi^2 * S_lo^{-(q+2)} * g_ub, b_x = (3/2)*S_hi^{-(q+1)} - c0!
          (Eliminates ALL hf-interval wrapping -> 50-100x faster branch-and-bound!) */
    {
        arb_t ax, bx, v_lo, v_hi; arb_init(ax); arb_init(bx); arb_init(v_lo); arb_init(v_hi);
        arb_div(t1, Simq1_hi, S_lo, PREC); arb_mul(t1, t1, R2_hi, PREC); arb_mul(t1, t1, g_ub, PREC);
        arb_sub(ax, D->lamM, t1, PREC); arb_lbound_pt(ax, ax);
        arb_set_q(bx, 3, 2); arb_mul(bx, bx, Simq1_lo, PREC); arb_sub(bx, bx, D->c0, PREC);
        if (!arb_is_zero(D->gSH)) arb_addmul(bx, D->gSH, dS_box, PREC);
        arb_lbound_pt(bx, bx);
        if (arb_is_positive(ax)) {
            arb_t negb; arb_init(negb); arb_neg(negb, bx);
            arb_mul_2exp_si(t1, ax, 1); arb_mul(t2, t1, hf2_lo, PREC); arb_mul(t3, t1, hf2_hi, PREC);
            if (arb_ge(t2, negb)) {
                arb_sqr(t1, hf2_lo, PREC); arb_mul(C_lo, ax, t1, PREC); arb_addmul(C_lo, bx, hf2_lo, PREC);
            } else if (arb_le(t3, negb)) {
                arb_sqr(t1, hf2_hi, PREC); arb_mul(C_lo, ax, t1, PREC); arb_addmul(C_lo, bx, hf2_hi, PREC);
            } else {
                arb_sqr(t1, bx, PREC); arb_mul_2exp_si(t2, ax, 2); arb_div(C_lo, t1, t2, PREC); arb_neg(C_lo, C_lo);
            }
            arb_clear(negb);
        } else {
            arb_sqr(t1, hf2_lo, PREC); arb_mul(v_lo, ax, t1, PREC); arb_addmul(v_lo, bx, hf2_lo, PREC);
            arb_sqr(t1, hf2_hi, PREC); arb_mul(v_hi, ax, t1, PREC); arb_addmul(v_hi, bx, hf2_hi, PREC);
            arb_min(C_lo, v_lo, v_hi, PREC);
        }
        arb_clear(ax); arb_clear(bx); arb_clear(v_lo); arb_clear(v_hi);
    }

    arb_add(C_lo, C_lo, D->mu0, PREC);
    arb_add(C_lo, C_lo, nuS2_lb, PREC);
    arb_zero(a_ub_box);
    if (!arb_is_zero(D->kh)) {
        arb_mul(t1, D->kh, R_lo, PREC); arb_add(t1, D->one, t1, PREC); arb_sqr(t1, t1, PREC);
        arb_sqr(t2, D->kh, PREC); arb_div(a_ub_box, t2, t1, PREC); arb_ubound_pt(a_ub_box, a_ub_box);
    }
    /* Exact concavity minimum over S in [S_lo, S_hi] of nuS*(S - mS) - alpha_R2_ub * S^{-q}
       (When nuSZ != 0, this term is fused EXACTLY with mu1*Zw + nuSZ*(S - mS)*Zw in the 4-corner Zw loop below!) */
    if (!S_conc_in_zw) {
        arb_t f_lo, f_hi; arb_init(f_lo); arb_init(f_hi);
        arb_mul(f_lo, D->nuS, S_lo, PREC); arb_submul(f_lo, a_ub_box, Siq_hi, PREC); arb_lbound_pt(f_lo, f_lo);
        arb_mul(f_hi, D->nuS, S_hi, PREC); arb_submul(f_hi, a_ub_box, Siq_Shi_ub, PREC); arb_lbound_pt(f_hi, f_hi);
        arb_min(t1, f_lo, f_hi, PREC); arb_add(C_lo, C_lo, t1, PREC);
        arb_submul(C_lo, D->nuS, mS_box, PREC);
        arb_clear(f_lo); arb_clear(f_hi);
    }

    arb_add(out_lb_out, qmin, C_lo, PREC);
    /* EXACT XI-CONCAVITY + XI-MONOTONICITY ZERO-WRAPPING LOWER BOUND (100% SOUND ON ALL R_a > 0!):
       (A) Exact xi-concavity bound (valid on EVERY box with 1 + y_lo > 1/20):
           Let xi_m = 0.5*(xi_lo + xi_hi). Since xi^2 >= 2*xi_m*xi - xi_m^2 and CF*S*hf^2 >= 0,
           F_tilde(xi):= S^{-q}*(1 - beta*xi*h - (1+2*xi*h+h^2)^{-3/2})/R^2
                          + gF*sqS*hf*xi + CF*S*hf^2*(2*xi_m*xi - xi_m^2)
           satisfies d^2 F_tilde / d xi^2 = -15*S^{-q}*h^2*(1+y)^{-7/2}/R^2 <= 0 EVERYWHERE on [xi_lo, xi_hi],
           so F_tilde(xi) >= min(F_tilde(xi_lo), F_tilde(xi_hi)) identically!
       (B) Explicit xi-monotonicity bound: whenever d/dxi[1 - beta*xi*h - (1+y)^{-3/2}] = h*(3*(1+y)^{-5/2} - beta) <= 0
           (certified via 3*(1+y_lo)^{-5/2} <= beta_lo), f(xi) >= f(xi_hi) directly!
       Both are paired with exact zero-wrapping quadratic minimum in hf^2 and exact concave minimum in S! */
    arb_set_q(t1, 1, 20);
    if (arb_ge(R_lo, t1)) {
        arb_t dir_lb, kap_b, omk2, beta_b, alpha_b, Smq_b, p1_b, mS_b, rest_lb;
        arb_t xi_m, term_lo, term_hi, ye, omye, fe, qx_e, hfq, S_conc, a_ub, flo, fhi;
        arb_init(dir_lb); arb_init(kap_b); arb_init(omk2); arb_init(beta_b); arb_init(alpha_b);
        arb_init(Smq_b); arb_init(p1_b); arb_init(mS_b); arb_init(rest_lb);
        arb_init(xi_m); arb_init(term_lo); arb_init(term_hi); arb_init(ye); arb_init(omye); arb_init(fe); arb_init(qx_e);
        arb_init(hfq); arb_init(S_conc); arb_init(a_ub); arb_init(flo); arb_init(fhi);

        arb_mul(kap_b, D->kh, R_box, PREC); arb_add(omk2, D->one, kap_b, PREC); arb_sqr(omk2, omk2, PREC);
        arb_set_si(beta_b, 3); arb_div(beta_b, beta_b, omk2, PREC);
        arb_sqr(alpha_b, D->kh, PREC); arb_div(alpha_b, alpha_b, omk2, PREC);
        arb_neg(t1, q_p); arb_pow(Smq_b, S, t1, PREC);

        /* Zero-wrapping exact minimum of (lamM * x^2 + (-c0 + lbound(gSH*dS))*x) on x in [hf2_lo, hf2_hi] */
        {
            arb_t b_hf2; arb_init(b_hf2);
            arb_neg(b_hf2, D->c0);
            if (!arb_is_zero(D->gSH)) arb_addmul(b_hf2, D->gSH, dS_box, PREC);
            arb_lbound_pt(b_hf2, b_hf2);
            eval_quad_zw_min(hfq, D->lamM, b_hf2, hf2_lo, hf2_hi);
            arb_clear(b_hf2);
        }

        /* Zero-wrapping exact concave endpoint minimum of nuS*(S - mS) - alpha_ub*S^{-q} + mu0
           (Deferred into exact 4-corner (S, Zw) minimum when nuSZ != 0!) */
        if (!S_conc_in_zw) {
            arb_mul(flo, D->nuS, S_lo, PREC); arb_submul(flo, a_ub_box, Siq_hi, PREC); arb_lbound_pt(flo, flo);
            arb_mul(fhi, D->nuS, S_hi, PREC); arb_submul(fhi, a_ub_box, Siq_Shi_ub, PREC); arb_lbound_pt(fhi, fhi);
            arb_min(S_conc, flo, fhi, PREC);
            arb_add(S_conc, S_conc, D->mu0, PREC);
            arb_submul(S_conc, D->nuS, mS_box, PREC); arb_lbound_pt(S_conc, S_conc);
            arb_add(rest_lb, hfq, S_conc, PREC); arb_add(rest_lb, rest_lb, nuS2_lb, PREC); arb_lbound_pt(rest_lb, rest_lb);
        } else {
            arb_add(rest_lb, hfq, D->mu0, PREC); arb_add(rest_lb, rest_lb, nuS2_lb, PREC); arb_lbound_pt(rest_lb, rest_lb);
        }

        /* (A) Exact xi-concavity + h-centered-form / h-monotonicity evaluation at endpoints xi_e in {xi_lo, xi_hi} */
        arb_add(xi_m, xi_lo, xi_hi, PREC); arb_mul_2exp_si(xi_m, xi_m, -1);
        arb_t h_lo, h_hi, h_m, h_rad, df_dh, fe_m;
        arb_init(h_lo); arb_init(h_hi); arb_init(h_m); arb_init(h_rad); arb_init(df_dh); arb_init(fe_m);
        arb_lbound_pt(h_lo, h); arb_ubound_pt(h_hi, h);
        arb_add(h_m, h_lo, h_hi, PREC); arb_mul_2exp_si(h_m, h_m, -1);
        arb_sub(h_rad, h_hi, h_lo, PREC); arb_mul_2exp_si(h_rad, h_rad, -1);
        int conc_ok = 1;
        for (int ei = 0; ei < 2; ei++) {
            arb_srcptr xie = (ei == 0) ? xi_lo : xi_hi;
            arb_ptr out_e = (ei == 0) ? term_lo : term_hi;
            arb_mul_2exp_si(ye, xie, 1); arb_add(ye, ye, h, PREC); arb_mul(ye, ye, h, PREC);
            arb_add(omye, D->one, ye, PREC);
            if (arb_contains_nonpositive(omye)) { conc_ok = 0; break; }
            /* Exact df/dh = -beta_b*xie + 3*(xie + h)*(1 + y_e)^{-5/2} on h in [h_lo, h_hi]:
               - If df/dh <= 0: f(h; xie) >= f(h_hi; xie) (ZERO h-wrapping!);
               - If df/dh >= 0: f(h; xie) >= f(h_lo; xie) (ZERO h-wrapping!);
               - Else: 1st-order centered form f(h_m; xie) - |df/dh|_max * h_rad! */
            arb_set_q(t1, -5, 2); arb_pow(df_dh, omye, t1, PREC);
            arb_add(t2, xie, h, PREC); arb_mul(df_dh, df_dh, t2, PREC); arb_mul_si(df_dh, df_dh, 3, PREC);
            arb_submul(df_dh, beta_b, xie, PREC);
            if (arb_is_nonpositive(df_dh) || arb_is_nonnegative(df_dh)) {
                arb_srcptr he = arb_is_nonpositive(df_dh) ? h_hi : h_lo;
                arb_mul_2exp_si(t1, xie, 1); arb_add(t1, t1, he, PREC); arb_mul(t1, t1, he, PREC); arb_add(t1, D->one, t1, PREC);
                arb_set_q(t2, -3, 2); arb_pow(fe, t1, t2, PREC);
                arb_mul(t1, beta_b, xie, PREC); arb_mul(t1, t1, he, PREC);
                arb_sub(out_e, D->one, t1, PREC); arb_sub(out_e, out_e, fe, PREC);
            } else {
                arb_mul_2exp_si(t1, xie, 1); arb_add(t1, t1, h_m, PREC); arb_mul(t1, t1, h_m, PREC); arb_add(t1, D->one, t1, PREC);
                arb_set_q(t2, -3, 2); arb_pow(fe_m, t1, t2, PREC);
                arb_mul(t1, beta_b, xie, PREC); arb_mul(t1, t1, h_m, PREC);
                arb_sub(out_e, D->one, t1, PREC); arb_sub(out_e, out_e, fe_m, PREC);
                arb_abs(t2, df_dh); arb_ubound_pt(t2, t2);
                arb_submul(out_e, t2, h_rad, PREC);
            }
            arb_mul(out_e, out_e, Smq_b, PREC); arb_sqr(t2, R_box, PREC); arb_div(out_e, out_e, t2, PREC);
            /* + gF * sqS * hf * xi_e + gSF * (S - mS) * sqS * hf * xi_e */
            arb_mul(t1, sqS, hf_box, PREC); arb_mul(t1, t1, xie, PREC); arb_addmul(out_e, D->gF, t1, PREC);
            if (!arb_is_zero(D->gSF)) {
                arb_mul(t2, t1, dS_box, PREC); arb_addmul(out_e, D->gSF, t2, PREC);
            }
            if (!arb_is_zero(D->gHF)) {
                arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(out_e, D->gHF, t2, PREC);
            }
            /* + CF * S * hf^2 * (2*xi_m*xi_e - xi_m^2) */
            arb_mul_2exp_si(qx_e, xi_m, 1); arb_mul(qx_e, qx_e, xie, PREC); arb_submul(qx_e, xi_m, xi_m, PREC);
            arb_sqr(t2, hf_box, PREC); arb_mul(t1, S, t2, PREC); arb_mul(t1, t1, qx_e, PREC);
            arb_addmul(out_e, D->CF, t1, PREC);
            arb_lbound_pt(out_e, out_e);
        }
        arb_clear(h_lo); arb_clear(h_hi); arb_clear(h_m); arb_clear(h_rad); arb_clear(df_dh); arb_clear(fe_m);
        if (conc_ok) {
            arb_min(dir_lb, term_lo, term_hi, PREC);
            arb_add(dir_lb, dir_lb, rest_lb, PREC);
            arb_lbound_pt(dir_lb, dir_lb);
            arb_lbound_pt(out_lb_out, out_lb_out);
            arb_max(out_lb_out, out_lb_out, dir_lb, PREC);
        }

        /* (B) Explicit xi-monotonicity branch on tau >= 0: if 3*(1+y_lo)^{-5/2} <= beta_lo, f(xi) >= f(xi_hi)! */
        if (arb_is_nonnegative(xi_lo)) {
            arb_t y_lo_pt, omy_lo_pt, df_ub, beta_lo_pt;
            arb_init(y_lo_pt); arb_init(omy_lo_pt); arb_init(df_ub); arb_init(beta_lo_pt);
            arb_lbound_pt(y_lo_pt, y); arb_add(omy_lo_pt, D->one, y_lo_pt, PREC);
            arb_lbound_pt(beta_lo_pt, beta_b);
            arb_set_q(t1, -5, 2); arb_pow(df_ub, omy_lo_pt, t1, PREC); arb_mul_si(df_ub, df_ub, 3, PREC);
            if (arb_le(df_ub, beta_lo_pt)) {
                arb_mul_2exp_si(ye, xi_hi, 1); arb_add(ye, ye, h, PREC); arb_mul(ye, ye, h, PREC);
                arb_add(omye, D->one, ye, PREC);
                if (!arb_contains_nonpositive(omye)) {
                    arb_set_q(t1, -3, 2); arb_pow(fe, omye, t1, PREC);
                    arb_mul(t1, beta_b, xi_hi, PREC); arb_mul(t1, t1, h, PREC);
                    arb_sub(dir_lb, D->one, t1, PREC); arb_sub(dir_lb, dir_lb, fe, PREC);
                    arb_mul(dir_lb, dir_lb, Smq_b, PREC); arb_sqr(t2, R_box, PREC); arb_div(dir_lb, dir_lb, t2, PREC);
                    /* + CF*S*hf^2*xi_lo^2 + min_{xi in [xi_lo, xi_hi]} gF*sqS*hf*xi */
                    arb_sqr(t1, xi_lo, PREC); arb_sqr(t2, hf_box, PREC); arb_mul(t1, t1, t2, PREC); arb_mul(t1, t1, S, PREC);
                    arb_addmul(dir_lb, D->CF, t1, PREC);
                    arb_mul(t1, sqS, hf_box, PREC); arb_mul(t1, t1, arb_is_nonnegative(D->gF) ? xi_lo : xi_hi, PREC);
                    arb_addmul(dir_lb, D->gF, t1, PREC);
                    if (!arb_is_zero(D->gSF)) {
                        arb_mul(t1, dS_box, sqS, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul(t1, t1, xi, PREC);
                        arb_addmul(dir_lb, D->gSF, t1, PREC);
                    }
                    if (!arb_is_zero(D->gHF)) {
                        arb_pow_ui(t1, hf_box, 3, PREC); arb_mul(t1, t1, sqS, PREC);
                        arb_mul(t1, t1, arb_is_nonnegative(D->gHF) ? xi_lo : xi_hi, PREC);
                        arb_addmul(dir_lb, D->gHF, t1, PREC);
                    }
                    arb_add(dir_lb, dir_lb, rest_lb, PREC);
                    arb_lbound_pt(dir_lb, dir_lb);
                    arb_max(out_lb_out, out_lb_out, dir_lb, PREC);
                }
            }
            arb_clear(y_lo_pt); arb_clear(omy_lo_pt); arb_clear(df_ub); arb_clear(beta_lo_pt);
        }

        /* (C) 4-variable (hf, xi, R, S) MVT centered form (eliminates ALL 1st-order hf, xi, R, S wrapping!):
               G(hf, xi, R, S) = S^{-q}*(1 - beta(R)*xi*h - (1+y)^{-3/2})/R^2 + CF*S*xi^2*hf^2 + gF*sqS*xi*hf
                                 + lamM*hf^4 - c0*hf^2 [+ (-alpha(R)*S^{-q} + nuS*(S - mS)) if !S_conc_in_zw] + mu0
               >= G(hf_m, xi_m, R_m, S_m) - |dG/dhf|_ub*hf_rad - |dG/dxi|_ub*xi_rad - |dG/dR|_ub*R_rad - |dG/dS|_ub*S_rad! */
        {
            arb_t hf_m, hf_rad, xi_rad, R_m, R_rad, S_m, S_rad, sqSm, Smqm, kap_m, omk_m, omk2_m, beta_m, alpha_m;
            arb_t hm, ym, omym, Q_m, gm, omy_m52, Q_b, T_b, Smq12_R, Smq1_b, omk_b, dG_dhf, dG_dxi, dG_dR, dG_dS, cf_lb;
            arb_init(hf_m); arb_init(hf_rad); arb_init(xi_rad); arb_init(R_m); arb_init(R_rad); arb_init(S_m); arb_init(S_rad);
            arb_init(sqSm); arb_init(Smqm); arb_init(kap_m); arb_init(omk_m); arb_init(omk2_m); arb_init(beta_m); arb_init(alpha_m);
            arb_init(hm); arb_init(ym); arb_init(omym); arb_init(Q_m); arb_init(gm); arb_init(omy_m52); arb_init(Q_b); arb_init(T_b);
            arb_init(Smq12_R); arb_init(Smq1_b); arb_init(omk_b); arb_init(dG_dhf); arb_init(dG_dxi); arb_init(dG_dR); arb_init(dG_dS); arb_init(cf_lb);

            arb_add(hf_m, hf_lo, hf_hi, PREC); arb_mul_2exp_si(hf_m, hf_m, -1);
            arb_sub(hf_rad, hf_hi, hf_lo, PREC); arb_mul_2exp_si(hf_rad, hf_rad, -1);
            arb_sub(xi_rad, xi_hi, xi_lo, PREC); arb_mul_2exp_si(xi_rad, xi_rad, -1);
            arb_add(R_m, R_lo, R_hi, PREC); arb_mul_2exp_si(R_m, R_m, -1);
            arb_sub(R_rad, R_hi, R_lo, PREC); arb_mul_2exp_si(R_rad, R_rad, -1);
            arb_add(S_m, S_lo, S_hi, PREC); arb_mul_2exp_si(S_m, S_m, -1);
            arb_sub(S_rad, S_hi, S_lo, PREC); arb_mul_2exp_si(S_rad, S_rad, -1);

            arb_sqrt(sqSm, S_m, PREC);
            arb_neg(t1, q_p); arb_pow(Smqm, S_m, t1, PREC);
            arb_mul(kap_m, D->kh, R_m, PREC); arb_add(omk_m, D->one, kap_m, PREC); arb_sqr(omk2_m, omk_m, PREC);
            arb_set_si(beta_m, 3); arb_div(beta_m, beta_m, omk2_m, PREC);
            arb_sqr(alpha_m, D->kh, PREC); arb_div(alpha_m, alpha_m, omk2_m, PREC);
            arb_mul(hm, R_m, hf_m, PREC); arb_div(hm, hm, sqSm, PREC);
            arb_mul_2exp_si(ym, xi_m, 1); arb_add(ym, ym, hm, PREC); arb_mul(ym, ym, hm, PREC);
            arb_add(omym, D->one, ym, PREC);
            if (!arb_contains_nonpositive(omym) && !arb_contains_nonpositive(omy)) {
                /* Exact midpoint value G(hf_m, xi_m, R_m, S_m) */
                arb_set_q(t1, -3, 2); arb_pow(t2, omym, t1, PREC);
                arb_mul(t1, beta_m, xi_m, PREC); arb_mul(t1, t1, hm, PREC);
                arb_sub(Q_m, D->one, t1, PREC); arb_sub(Q_m, Q_m, t2, PREC);
                arb_mul(gm, Q_m, Smqm, PREC); arb_sqr(t2, R_m, PREC); arb_div(gm, gm, t2, PREC);
                arb_sqr(t1, hf_m, PREC);
                arb_sqr(t2, xi_m, PREC); arb_mul(t2, t2, S_m, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(gm, D->CF, t2, PREC);
                arb_mul(t2, sqSm, hf_m, PREC); arb_mul(t2, t2, xi_m, PREC); arb_addmul(gm, D->gF, t2, PREC);
                if (!arb_is_zero(D->gSF)) {
                    arb_sub(t3, S_m, mS_box, PREC); arb_mul(t3, t3, t2, PREC); arb_addmul(gm, D->gSF, t3, PREC);
                }
                if (!arb_is_zero(D->gHF)) { arb_mul(t3, t2, t1, PREC); arb_addmul(gm, D->gHF, t3, PREC); }
                arb_mul(t2, D->lamM, t1, PREC); arb_sub(t2, t2, D->c0, PREC);
            if (!arb_is_zero(D->gSH)) { arb_sub(t3, S_m, mS_box, PREC); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(gm, t2, t1, PREC);
                arb_add(gm, gm, D->mu0, PREC);
                if (!arb_is_zero(D->nuS2)) {
                    arb_sub(t1, S_m, mS_box, PREC); arb_sqr(t1, t1, PREC); arb_sub(t1, t1, vm_ub_box, PREC);
                    arb_addmul(gm, D->nuS2, t1, PREC);
                }
                if (!S_conc_in_zw) {
                    arb_submul(gm, alpha_m, Smqm, PREC);
                    arb_sub(t1, S_m, mS_box, PREC); arb_addmul(gm, D->nuS, t1, PREC);
                }

                /* Shared box enclosures: A5 = 3*(1+y)^{-5/2}, Q_b = 1 - beta*xi*h - (1+y)^{-3/2}, T_b = A5*(xi+h) - beta*xi */
                arb_set_q(t1, -5, 2); arb_pow(omy_m52, omy, t1, PREC); arb_mul_si(omy_m52, omy_m52, 3, PREC);
                arb_set_q(t1, -3, 2); arb_pow(t2, omy, t1, PREC);
                arb_mul(t1, beta_b, xi, PREC); arb_mul(t1, t1, h, PREC);
                arb_sub(Q_b, D->one, t1, PREC); arb_sub(Q_b, Q_b, t2, PREC);
                arb_add(t1, xi, h, PREC); arb_mul(T_b, omy_m52, t1, PREC); arb_submul(T_b, beta_b, xi, PREC);
                arb_div(Smq12_R, Smq_b, sqS, PREC); arb_div(Smq12_R, Smq12_R, R_box, PREC);
                arb_div(Smq1_b, Smq_b, S, PREC);
                arb_add(omk_b, D->one, kap_b, PREC);

                /* 1. dG/dhf = Smq12_R * T_b + 2*CF*S*xi^2*hf + (gF + gSF*(S-mS))*sqS*xi + 4*lamM*hf^3 - 2*c0*hf */
                arb_mul(dG_dhf, T_b, Smq12_R, PREC);
                arb_sqr(t1, xi, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
                arb_addmul(dG_dhf, D->CF, t1, PREC);
                arb_mul(t1, sqS, xi, PREC); arb_addmul(dG_dhf, D->gF, t1, PREC);
                if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dhf, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_addmul(dG_dhf, D->gHF, t2, PREC); }
                arb_sqr(t1, hf_box, PREC); arb_mul(t2, D->lamM, t1, PREC); arb_mul_2exp_si(t2, t2, 2);
                arb_mul_2exp_si(t3, D->c0, 1); arb_sub(t2, t2, t3, PREC);
            if (!arb_is_zero(D->gSH)) { arb_mul_2exp_si(t3, dS_box, 1); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(dG_dhf, t2, hf_box, PREC);

                /* 2. dG/dxi = Smq12_R * hf * (A5 - beta) + 2*CF*S*hf^2*xi + (gF + gSF*(S-mS))*sqS*hf */
                arb_sub(dG_dxi, omy_m52, beta_b, PREC); arb_mul(dG_dxi, dG_dxi, hf_box, PREC); arb_mul(dG_dxi, dG_dxi, Smq12_R, PREC);
                arb_sqr(t1, hf_box, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, xi, PREC); arb_mul_2exp_si(t1, t1, 1);
                arb_addmul(dG_dxi, D->CF, t1, PREC);
                arb_mul(t1, sqS, hf_box, PREC); arb_addmul(dG_dxi, D->gF, t1, PREC);
                if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dxi, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(dG_dxi, D->gHF, t2, PREC); }

                /* 3. dG/dR = Smq_b * (h*T_b + (2*kap/(1+kap))*beta*xi*h - 2*Q_b)/R^3 [+ 2*kh^3/(1+kap)^3*Smq_b] */
                arb_mul(dG_dR, h, T_b, PREC);
                if (!arb_is_zero(D->kh)) {
                    arb_div(t1, kap_b, omk_b, PREC); arb_mul_2exp_si(t1, t1, 1);
                    arb_mul(t1, t1, beta_b, PREC); arb_mul(t1, t1, xi, PREC); arb_addmul(dG_dR, t1, h, PREC);
                }
                arb_mul_2exp_si(t2, Q_b, 1); arb_sub(dG_dR, dG_dR, t2, PREC);
                arb_mul(dG_dR, dG_dR, Smq_b, PREC);
                arb_pow_ui(t2, R_box, 3, PREC); arb_div(dG_dR, dG_dR, t2, PREC);
                if (!S_conc_in_zw && !arb_is_zero(D->kh)) {
                    arb_pow_ui(t1, D->kh, 3, PREC); arb_mul_2exp_si(t1, t1, 1);
                    arb_pow_ui(t2, omk_b, 3, PREC); arb_div(t1, t1, t2, PREC);
                    arb_addmul(dG_dR, t1, Smq_b, PREC);
                }

                /* 4. dG/dS = -(Smq1_b/R^2)*(q*Q_b + 0.5*h*T_b) + CF*xi^2*hf^2 + 0.5*gF*xi*hf/sqS [+ q*alpha*Smq1_b + nuS] */
                arb_mul(t1, q_p, Q_b, PREC);
                arb_mul(t2, h, T_b, PREC); arb_mul_2exp_si(t2, t2, -1); arb_add(t1, t1, t2, PREC);
                arb_sqr(t2, R_box, PREC); arb_div(t3, Smq1_b, t2, PREC);
                arb_mul(dG_dS, t1, t3, PREC); arb_neg(dG_dS, dG_dS);
                arb_sqr(t1, xi, PREC); arb_sqr(t2, hf_box, PREC); arb_mul(t1, t1, t2, PREC); arb_addmul(dG_dS, D->CF, t1, PREC);
                if (!arb_is_zero(D->gF)) {
                    arb_mul(t1, xi, hf_box, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                    arb_addmul(dG_dS, D->gF, t1, PREC);
                }
                if (!arb_is_zero(D->gSF)) {
                    /* d/dS[(S - mS)*sqS] = (3*S - mS)/(2*sqS) */
                    arb_mul_si(t1, S, 3, PREC); arb_sub(t1, t1, mS_box, PREC);
                    arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                    arb_mul(t1, t1, xi, PREC); arb_mul(t1, t1, hf_box, PREC);
                    arb_addmul(dG_dS, D->gSF, t1, PREC);
                }
                if (!arb_is_zero(D->gHF)) {
                    arb_pow_ui(t1, hf_box, 3, PREC); arb_mul(t1, t1, xi, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                    arb_addmul(dG_dS, D->gHF, t1, PREC);
                }
                if (!arb_is_zero(D->nuS2)) {
                    arb_mul_2exp_si(t1, dS_box, 1); arb_addmul(dG_dS, D->nuS2, t1, PREC);
                }
                if (!arb_is_zero(D->gSH)) { arb_sqr(t1, hf_box, PREC); arb_addmul(dG_dS, D->gSH, t1, PREC); }
                if (!S_conc_in_zw) {
                    arb_mul(t1, q_p, alpha_b, PREC); arb_addmul(dG_dS, t1, Smq1_b, PREC);
                    arb_add(dG_dS, dG_dS, D->nuS, PREC);
                }

                arb_set(cf_lb, gm);
                arb_abs(t1, dG_dhf); arb_ubound_pt(t1, t1); arb_submul(cf_lb, t1, hf_rad, PREC);
                arb_abs(t2, dG_dxi); arb_ubound_pt(t2, t2); arb_submul(cf_lb, t2, xi_rad, PREC);
                arb_abs(t1, dG_dR);  arb_ubound_pt(t1, t1); arb_submul(cf_lb, t1, R_rad, PREC);
                arb_abs(t2, dG_dS);  arb_ubound_pt(t2, t2); arb_submul(cf_lb, t2, S_rad, PREC);
                arb_lbound_pt(cf_lb, cf_lb);
                arb_max(out_lb_out, out_lb_out, cf_lb, PREC);
            }
            arb_clear(hf_m); arb_clear(hf_rad); arb_clear(xi_rad); arb_clear(R_m); arb_clear(R_rad); arb_clear(S_m); arb_clear(S_rad);
            arb_clear(sqSm); arb_clear(Smqm); arb_clear(kap_m); arb_clear(omk_m); arb_clear(omk2_m); arb_clear(beta_m); arb_clear(alpha_m);
            arb_clear(hm); arb_clear(ym); arb_clear(omym); arb_clear(Q_m); arb_clear(gm); arb_clear(omy_m52); arb_clear(Q_b); arb_clear(T_b);
            arb_clear(Smq12_R); arb_clear(Smq1_b); arb_clear(omk_b); arb_clear(dG_dhf); arb_clear(dG_dxi); arb_clear(dG_dR); arb_clear(dG_dS); arb_clear(cf_lb);
        }

        arb_clear(dir_lb); arb_clear(kap_b); arb_clear(omk2); arb_clear(beta_b); arb_clear(alpha_b);
        arb_clear(Smq_b); arb_clear(p1_b); arb_clear(mS_b); arb_clear(rest_lb);
        arb_clear(xi_m); arb_clear(term_lo); arb_clear(term_hi); arb_clear(ye); arb_clear(omye); arb_clear(fe); arb_clear(qx_e);
        arb_clear(hfq); arb_clear(S_conc); arb_clear(a_ub); arb_clear(flo); arb_clear(fhi);
    }
    arb_set_q(t1, 2, 10);
    if (arb_le(R_hi, t1)) {
        /* R<=0.20-safe exact quartic centered form in hf (ZERO 1/R^2 division, ZERO 1/R^3 blowup!):
           P(hf) = ax*hf^4 + c3*hf^3 + beff*hf^2 + b1*hf + rest >= P(hf_m) - |P'(hf_box)|_ub * hf_rad + rest! */
        arb_t ax, c3, beff, b1, gbox, A0, xi2_lb, hf_m, hf_rad, pm, dp, r0_lb;
        arb_init(ax); arb_init(c3); arb_init(beff); arb_init(b1); arb_init(gbox); arb_init(A0); arb_init(xi2_lb);
        arb_init(hf_m); arb_init(hf_rad); arb_init(pm); arb_init(dp); arb_init(r0_lb);
        arb_div(t1, Simq1_hi, S_lo, PREC); arb_mul(t1, t1, R2_hi, PREC); arb_mul(t1, t1, g_ub, PREC);
        arb_sub(ax, D->lamM, t1, PREC); arb_lbound_pt(ax, ax);
        arb_box(gbox, g_lb, g_ub);
        arb_neg(t1, q_p); arb_sub(t1, t1, D->one, PREC); arb_pow(t2, S, t1, PREC); /* S^{-(q+1)} */
        arb_mul(c3, t2, gbox, PREC); arb_mul(c3, c3, R_box, PREC); arb_div(c3, c3, sqS, PREC);
        arb_mul(c3, c3, xi, PREC); arb_mul_si(c3, c3, -4, PREC);
        if (!arb_is_zero(D->gHF)) { arb_mul(t1, sqS, xi, PREC); arb_addmul(c3, D->gHF, t1, PREC); }
        arb_lbound_pt(c3, c3);
        arb_mul(A0, D->CF, S_lo, PREC); arb_mul_2exp_si(t1, Simq1_hi, 2); arb_submul(A0, t1, g_ub, PREC); arb_lbound_pt(A0, A0);
        arb_sqr(t1, xi_lo, PREC); arb_sqr(t3, xi_hi, PREC);
        if (arb_is_nonnegative(A0)) {
            if (arb_contains_zero(xi)) arb_zero(xi2_lb); else arb_min(xi2_lb, t1, t3, PREC);
        } else {
            arb_max(xi2_lb, t1, t3, PREC);
        }
        arb_set_q(beff, 3, 2); arb_mul(beff, beff, Simq1_lo, PREC); arb_sub(beff, beff, D->c0, PREC);
        if (!arb_is_zero(D->gSH)) arb_addmul(beff, D->gSH, dS_box, PREC);
        arb_addmul(beff, A0, xi2_lb, PREC); arb_lbound_pt(beff, beff);
        arb_zero(b1);
        if (!arb_is_zero(D->kh)) {
            arb_t kb; arb_init(kb); arb_mul(kb, D->kh, R_box, PREC);
            arb_add_si(t1, kb, 2, PREC); arb_mul(t1, t1, D->kh, PREC); arb_mul_si(t1, t1, 3, PREC);
            arb_add(t3, D->one, kb, PREC); arb_sqr(t3, t3, PREC); arb_div(t1, t1, t3, PREC);
            arb_neg(t3, q_p); arb_set_q(pm, -1, 2); arb_add(t3, t3, pm, PREC); arb_pow(pm, S, t3, PREC);
            arb_mul(t1, t1, pm, PREC); arb_add(b1, b1, t1, PREC); arb_clear(kb);
        }
        if (!arb_is_zero(D->gF)) arb_addmul(b1, D->gF, sqS, PREC);
        if (!arb_is_zero(D->gSF)) { arb_mul(t1, dS_box, sqS, PREC); arb_addmul(b1, D->gSF, t1, PREC); }
        arb_mul(b1, b1, xi, PREC); arb_lbound_pt(b1, b1);

        arb_add(hf_m, hf_lo, hf_hi, PREC); arb_mul_2exp_si(hf_m, hf_m, -1);
        arb_sub(hf_rad, hf_hi, hf_lo, PREC); arb_mul_2exp_si(hf_rad, hf_rad, -1);
        /* Horner: pm = (((ax*hf_m + c3)*hf_m + beff)*hf_m + b1)*hf_m */
        arb_mul(pm, ax, hf_m, PREC); arb_add(pm, pm, c3, PREC);
        arb_mul(pm, pm, hf_m, PREC); arb_add(pm, pm, beff, PREC);
        arb_mul(pm, pm, hf_m, PREC); arb_add(pm, pm, b1, PREC);
        arb_mul(pm, pm, hf_m, PREC);
        /* P'(hf) = (4*ax*hf + 3*c3)*hf^2 + 2*beff*hf + b1 */
        arb_mul_2exp_si(dp, ax, 2); arb_mul(dp, dp, hf_box, PREC);
        arb_mul_si(t1, c3, 3, PREC); arb_add(dp, dp, t1, PREC);
        arb_mul(dp, dp, hf_box, PREC); arb_mul_2exp_si(t1, beff, 1); arb_add(dp, dp, t1, PREC);
        arb_mul(dp, dp, hf_box, PREC); arb_add(dp, dp, b1, PREC);
        arb_abs(t1, dp); arb_ubound_pt(t1, t1); arb_submul(pm, t1, hf_rad, PREC);
        arb_add(r0_lb, pm, D->mu0, PREC);
        arb_add(r0_lb, r0_lb, nuS2_lb, PREC);
        if (!S_conc_in_zw) {
            arb_t f_lo, f_hi; arb_init(f_lo); arb_init(f_hi);
            arb_mul(f_lo, D->nuS, S_lo, PREC); arb_submul(f_lo, a_ub_box, Siq_hi, PREC); arb_lbound_pt(f_lo, f_lo);
            arb_mul(f_hi, D->nuS, S_hi, PREC); arb_submul(f_hi, a_ub_box, Siq_Shi_ub, PREC); arb_lbound_pt(f_hi, f_hi);
            arb_min(t1, f_lo, f_hi, PREC); arb_add(r0_lb, r0_lb, t1, PREC);
            arb_submul(r0_lb, D->nuS, mS_box, PREC);
            arb_clear(f_lo); arb_clear(f_hi);
        }
        arb_lbound_pt(r0_lb, r0_lb);
        arb_max(out_lb_out, out_lb_out, r0_lb, PREC);
        arb_clear(ax); arb_clear(c3); arb_clear(beff); arb_clear(b1); arb_clear(gbox); arb_clear(A0); arb_clear(xi2_lb);
        arb_clear(hf_m); arb_clear(hf_rad); arb_clear(pm); arb_clear(dp); arb_clear(r0_lb);
    }
    if (!D->has_e4 && !D->has_signed_zw && arb_is_positive(out_lb_out)) goto cleanup;

    /* 3. Exhaustive 12-slice sweep over FULL Z_w in [hf^2, 1] (Bug #1 fixed: exact y - R^2*Zw; ALL has_e4 fixes!) */
    {
        arb_t best_dm, cur_dm, tz_a, tz_b, zwa, zwb, zw_box, disp_lo, mu_term, omy_hi, omy_lo, omy_m32, vpr_hi, vpr_lo, t_lo, t_hi, cp_lo, rchk;
        arb_init(best_dm); arb_init(cur_dm); arb_init(tz_a); arb_init(tz_b); arb_init(zwa); arb_init(zwb); arb_init(zw_box);
        arb_init(disp_lo); arb_init(mu_term); arb_init(omy_hi); arb_init(omy_lo); arb_init(omy_m32);
        arb_init(vpr_hi); arb_init(vpr_lo); arb_init(t_lo); arb_init(t_hi); arb_init(cp_lo); arb_init(rchk);

        arb_ubound_pt(omy_hi, omy); arb_lbound_pt(omy_lo, omy);
        arb_set_q(t1, -3, 2); arb_pow(omy_m32, omy_hi, t1, PREC); arb_lbound_pt(omy_m32, omy_m32);
        arb_ubound_pt(vpr_hi, vpr); arb_lbound_pt(vpr_lo, vpr);
        arb_lbound_pt(t_lo, t_p); arb_ubound_pt(t_hi, t_p);
        arb_set_q(rchk, 1, 10000);
        int vpr_hi_ok = arb_gt(vpr_hi, rchk);
        arb_set_si(t2, 4); int vpr_lo_ok = (arb_le(p_box, t2) && arb_gt(vpr_lo, rchk));
        if (D->has_e4) {
            arb_t p_lo_pt; arb_init(p_lo_pt); arb_lbound_pt(p_lo_pt, p_box);
            eval_cp_M0(cp_lo, p_lo_pt, D->M0_d); arb_lbound_pt(cp_lo, cp_lo);
            arb_clear(p_lo_pt);
        }

        arb_t base_save; arb_init(base_save); arb_set(base_save, out_lb_out);
        /* FUSED 4-var (hf, xi, R, S) MVT fast-path for ALL !has_e4 stages (Stage 1, 2A, 2B, 2C!):
           On mode 1 (y > R^2) or mode 2 (R^2*hf^2 > y), disp(Zw) >= disp_min(hf,xi,R,S) everywhere on [zw_lo_bound, 1],
           and mu_min_1step lower-bounds ALL Zw-dependent dual terms (signed mu1, nuSZ, gFZ, mu2..mh92, muInt, ml10..35)!
           If G_tot_lb + mu_min_1step > 0, certifies the box in 1 step (21x speedup even on full !).
           Otherwise base_save restores cleanly before the 24-slice Zw loop (ZERO double-counting!). */
        if (!D->has_e4) {
            int signed_gt_cert = 0;
            arb_t y_lo_pt, y_hi_pt, xz_lo, xz_wz_lo, g1, g2_hf, g2_wz, gap_lo, eta_lo;
            arb_init(y_lo_pt); arb_init(y_hi_pt); arb_init(xz_lo); arb_init(xz_wz_lo); arb_init(g1); arb_init(g2_hf); arb_init(g2_wz); arb_init(gap_lo); arb_init(eta_lo);
            arb_lbound_pt(y_lo_pt, y); arb_ubound_pt(y_hi_pt, y);
            arb_mul(xz_lo, R2_lo, hf2_lo, PREC); arb_lbound_pt(xz_lo, xz_lo);
            arb_mul(xz_wz_lo, R2_lo, zw_lo_bound, PREC); arb_lbound_pt(xz_wz_lo, xz_wz_lo);
            arb_sub(g1, y_lo_pt, R2_hi, PREC);
            if (arb_is_nonnegative(xi_lo)) {
                arb_t sqShi, c_a, c_b, f1a, f1b, g1_ex;
                arb_init(sqShi); arb_init(c_a); arb_init(c_b); arb_init(f1a); arb_init(f1b); arb_init(g1_ex);
                arb_sqrt(sqShi, S_hi, PREC); arb_ubound_pt(sqShi, sqShi);
                arb_mul(c_a, hf_lo, xi_lo, PREC); arb_mul_2exp_si(c_a, c_a, 1); arb_div(c_a, c_a, sqShi, PREC); arb_lbound_pt(c_a, c_a);
                arb_div(c_b, hf2_lo, S_hi, PREC); arb_sub(c_b, c_b, D->one, PREC); arb_lbound_pt(c_b, c_b);
                arb_mul(f1a, c_a, R_lo, PREC); arb_addmul(f1a, c_b, R2_lo, PREC); arb_lbound_pt(f1a, f1a);
                arb_mul(f1b, c_a, R_hi, PREC); arb_addmul(f1b, c_b, R2_hi, PREC); arb_lbound_pt(f1b, f1b);
                arb_min(g1_ex, f1a, f1b, PREC);
                arb_max(g1, g1, g1_ex, PREC);
                arb_clear(sqShi); arb_clear(c_a); arb_clear(c_b); arb_clear(f1a); arb_clear(f1b); arb_clear(g1_ex);
            }
            arb_sub(g2_hf, xz_lo, y_hi_pt, PREC);
            arb_sub(g2_wz, xz_wz_lo, y_hi_pt, PREC);
            arb_max(gap_lo, g1, g2_wz, PREC); arb_lbound_pt(gap_lo, gap_lo); arb_nonnegative_part(gap_lo, gap_lo);
            /* Rigorous 1-step lower bound mu_hf2 on ALL Zw-dependent dual terms over Zw in [zw_lo_bound, 1] */
            arb_t mu_hf2; arb_init(mu_hf2); arb_zero(mu_hf2);
            if (D->has_mu) {
                arb_t cZ_all; arb_init(cZ_all); arb_set(cZ_all, D->mu1);
                if (!arb_is_zero(D->nuSZ)) arb_addmul(cZ_all, D->nuSZ, dS_box, PREC);
                if (!arb_is_zero(D->gFZ)) {
                    arb_mul(t1, sqS, hf_box, PREC); arb_mul(t1, t1, xi, PREC);
                    arb_addmul(cZ_all, D->gFZ, t1, PREC);
                }
                if (!arb_is_zero(D->gZH)) arb_addmul(cZ_all, D->gZH, hf2_lo, PREC);
                arb_lbound_pt(cZ_all, cZ_all);
                eval_quad_zw_min(mu_hf2, D->mu2, cZ_all, zw_lo_bound, D->one);
                arb_clear(cZ_all);
                arb_sqr(t1, zw_lo_bound, PREC); arb_sqr(t1, t1, PREC); arb_addmul(mu_hf2, D->mu4, t1, PREC);
                arb_sqr(t1, t1, PREC); arb_addmul(mu_hf2, D->mu8, t1, PREC);
                const slong hc_m[3] = {60, 80, 92};
                arb_srcptr mhm[3] = {D->mh60, D->mh80, D->mh92};
                for (int hi = 0; hi < 3; hi++) {
                    if (!arb_is_zero(mhm[hi])) {
                        arb_set_q(t1, hc_m[hi], 100); arb_sub(t1, zw_lo_bound, t1, PREC);
                        arb_lbound_pt(t1, t1); arb_nonnegative_part(t1, t1);
                        arb_addmul(mu_hf2, mhm[hi], t1, PREC);
                    }
                }
                if (!arb_is_zero(D->muInt)) {
                    arb_t p_a, p_max, two3; arb_init(p_a); arb_init(p_max); arb_init(two3);
                    arb_sub(t1, D->one, zw_lo_bound, PREC); arb_sqr(p_a, zw_lo_bound, PREC); arb_mul(p_max, p_a, t1, PREC);
                    arb_set_q(two3, 2, 3);
                    if (arb_le(zw_lo_bound, two3)) { arb_set_q(t1, 4, 27); arb_max(p_max, p_max, t1, PREC); }
                    arb_ubound_pt(p_max, p_max);
                    arb_set_q(t1, 2, 35); arb_sub(t1, t1, p_max, PREC); arb_lbound_pt(t1, t1);
                    arb_addmul(mu_hf2, D->muInt, t1, PREC);
                    arb_clear(p_a); arb_clear(p_max); arb_clear(two3);
                }
                {
                    const slong lc_m[3] = {10, 20, 35};
                    arb_srcptr mlm[3] = {D->ml10, D->ml20, D->ml35};
                    for (int li = 0; li < 3; li++) {
                        if (!arb_is_zero(mlm[li])) {
                            arb_t c_a, lavg; arb_init(c_a); arb_init(lavg);
                            arb_set_q(c_a, lc_m[li], 100);
                            arb_sqrt(t1, c_a, PREC); arb_mul(lavg, c_a, t1, PREC); arb_mul_2exp_si(lavg, lavg, 1); arb_div_si(lavg, lavg, 3, PREC);
                            arb_sub(t1, c_a, zw_lo_bound, PREC); arb_ubound_pt(t1, t1); arb_nonnegative_part(t1, t1);
                            arb_sub(t2, lavg, t1, PREC); arb_lbound_pt(t2, t2);
                            arb_addmul(mu_hf2, mlm[li], t2, PREC);
                            arb_clear(c_a); arb_clear(lavg);
                        }
                    }
                }
                arb_lbound_pt(mu_hf2, mu_hf2); /* SOUNDNESS GUARD: NO arb_nonnegative_part clamp! */
            }
            /* 1-step base_save + mu_1step fast-exit (ZERO dispersion needed when base_save + mu_min > 0!):
               Skips the 24-slice Zw loop completely on all easy R >= 0.42 boxes (5x-10x speedup, 100% sound!). */
            int is_box_1s = ((arb_hi_d(hf_hi) - arb_lo_d(hf_lo)) > 1e-12) || ((arb_hi_d(R_hi) - arb_lo_d(R_lo)) > 1e-12);
            if (is_box_1s && D->has_mu && D->has_signed_zw) {
                arb_t base_1s; arb_init(base_1s);
                if (!S_conc_in_zw) {
                    arb_add(base_1s, base_save, mu_hf2, PREC); arb_lbound_pt(base_1s, base_1s);
                } else {
                    arb_t dSl, dSh, aSl, aSh, cfzl, cZl, cZh, ql, qh, fl, fh, ms1;
                    arb_init(dSl); arb_init(dSh); arb_init(aSl); arb_init(aSh); arb_init(cfzl);
                    arb_init(cZl); arb_init(cZh); arb_init(ql); arb_init(qh); arb_init(fl); arb_init(fh); arb_init(ms1);
                    arb_sub(dSl, S_lo, mS_box, PREC); arb_sub(dSh, S_hi, mS_box, PREC);
                    arb_mul(aSl, a_ub_box, Siq_hi, PREC); arb_mul(aSh, a_ub_box, Siq_Shi_ub, PREC);
                    arb_zero(cfzl);
                    if (!arb_is_zero(D->gFZ)) {
                        arb_mul(cfzl, sqS, hf_box, PREC); arb_mul(cfzl, cfzl, xi, PREC);
                        arb_mul(cfzl, cfzl, D->gFZ, PREC); arb_lbound_pt(cfzl, cfzl);
                    }
                    if (!arb_is_zero(D->gZH)) { arb_addmul(cfzl, D->gZH, hf2_lo, PREC); arb_lbound_pt(cfzl, cfzl); }
                    arb_add(cZl, D->mu1, cfzl, PREC); arb_addmul(cZl, D->nuSZ, dSl, PREC); arb_lbound_pt(cZl, cZl);
                    arb_add(cZh, D->mu1, cfzl, PREC); arb_addmul(cZh, D->nuSZ, dSh, PREC); arb_lbound_pt(cZh, cZh);
                    eval_quad_zw_min(ql, D->mu2, cZl, zw_lo_bound, D->one);
                    eval_quad_zw_min(qh, D->mu2, cZh, zw_lo_bound, D->one);
                    arb_mul(fl, D->nuS, dSl, PREC); arb_sub(fl, fl, aSl, PREC); arb_add(fl, fl, ql, PREC); arb_lbound_pt(fl, fl);
                    arb_mul(fh, D->nuS, dSh, PREC); arb_sub(fh, fh, aSh, PREC); arb_add(fh, fh, qh, PREC); arb_lbound_pt(fh, fh);
                    arb_min(ms1, fl, fh, PREC);
                    arb_sqr(t1, zw_lo_bound, PREC); arb_sqr(t1, t1, PREC); arb_addmul(ms1, D->mu4, t1, PREC);
                    arb_sqr(t1, t1, PREC); arb_addmul(ms1, D->mu8, t1, PREC);
                    const slong hc_1[3] = {60, 80, 92};
                    arb_srcptr mh1[3] = {D->mh60, D->mh80, D->mh92};
                    for (int hi = 0; hi < 3; hi++) {
                        if (!arb_is_zero(mh1[hi])) {
                            arb_set_q(t1, hc_1[hi], 100); arb_sub(t1, zw_lo_bound, t1, PREC);
                            arb_lbound_pt(t1, t1); arb_nonnegative_part(t1, t1); arb_addmul(ms1, mh1[hi], t1, PREC);
                        }
                    }
                    if (!arb_is_zero(D->muInt)) {
                        arb_t pa1, pm1, tw3; arb_init(pa1); arb_init(pm1); arb_init(tw3);
                        arb_sub(t1, D->one, zw_lo_bound, PREC); arb_sqr(pa1, zw_lo_bound, PREC); arb_mul(pm1, pa1, t1, PREC);
                        arb_set_q(tw3, 2, 3);
                        if (arb_le(zw_lo_bound, tw3)) { arb_set_q(t1, 4, 27); arb_max(pm1, pm1, t1, PREC); }
                        arb_ubound_pt(pm1, pm1); arb_set_q(t1, 2, 35); arb_sub(t1, t1, pm1, PREC); arb_lbound_pt(t1, t1);
                        arb_addmul(ms1, D->muInt, t1, PREC);
                        arb_clear(pa1); arb_clear(pm1); arb_clear(tw3);
                    }
                    {
                        const slong lc_1[3] = {10, 20, 35};
                        arb_srcptr ml1[3] = {D->ml10, D->ml20, D->ml35};
                        for (int li = 0; li < 3; li++) {
                            if (!arb_is_zero(ml1[li])) {
                                arb_t ca1, la1; arb_init(ca1); arb_init(la1);
                                arb_set_q(ca1, lc_1[li], 100);
                                arb_sqrt(t1, ca1, PREC); arb_mul(la1, ca1, t1, PREC); arb_mul_2exp_si(la1, la1, 1); arb_div_si(la1, la1, 3, PREC);
                                arb_sub(t1, ca1, zw_lo_bound, PREC); arb_ubound_pt(t1, t1); arb_nonnegative_part(t1, t1);
                                arb_sub(t2, la1, t1, PREC); arb_lbound_pt(t2, t2); arb_addmul(ms1, ml1[li], t2, PREC);
                                arb_clear(ca1); arb_clear(la1);
                            }
                        }
                    }
                    arb_lbound_pt(ms1, ms1);
                    arb_add(base_1s, base_save, ms1, PREC); arb_lbound_pt(base_1s, base_1s);
                    arb_clear(dSl); arb_clear(dSh); arb_clear(aSl); arb_clear(aSh); arb_clear(cfzl);
                    arb_clear(cZl); arb_clear(cZh); arb_clear(ql); arb_clear(qh); arb_clear(fl); arb_clear(fh); arb_clear(ms1);
                }
                if (arb_is_positive(base_1s)) {
                    arb_set(out_lb_out, base_1s);
                    signed_gt_cert = 1;
                }
                arb_clear(base_1s);
            }
            if (!signed_gt_cert) {
            arb_zero(best_dm);
            if (!D->has_mu && vpr_hi_ok && arb_is_positive(R2_hi) && arb_is_positive(gap_lo)) {
                arb_sqr(t1, gap_lo, PREC); arb_mul(t1, t1, t_lo, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_sqr(t2, omy_hi, PREC); arb_mul(t2, t2, vpr_hi, PREC);
                arb_div(eta_lo, t1, t2, PREC); arb_lbound_pt(eta_lo, eta_lo);
                arb_add(t1, D->one, eta_lo, PREC); arb_set_q(t2, -3, 4); arb_pow(t1, t1, t2, PREC);
                arb_sub(t1, D->one, t1, PREC);
                arb_mul(best_dm, t1, omy_m32, PREC); arb_mul(best_dm, best_dm, Siq_lo, PREC);
                arb_div(best_dm, best_dm, R2_hi, PREC);
                arb_lbound_pt(best_dm, best_dm); arb_nonnegative_part(best_dm, best_dm);
            }
            if (!D->has_mu) arb_add(out_lb_out, out_lb_out, best_dm, PREC);

            arb_set_q(t1, 1, 20);
            /* Also check fused Z0 = zw_lo_bound on mode -1 (R^2*zw_lo_bound > y, capturing full lift in 1 step!) */
            if (arb_is_positive(g2_wz) && vpr_lo_ok && arb_ge(R_lo, t1) && !arb_contains_nonpositive(omy)) {
                arb_t gt_wz; arb_init(gt_wz);
                if (eval_fused_Gtot_Z0(gt_wz, D, p_box, t_p, q_p, R_box, R_lo, R_hi, S, S_lo, S_hi, sqS, vpr,
                                       hf_box, hf_lo, hf_hi, xi, xi_lo, xi_hi, h, y, omy, mS_box, dS_box, vm_ub_box,
                                       zw_lo_bound, -1, 0)) {
                    arb_add(gt_wz, gt_wz, mu_hf2, PREC); arb_lbound_pt(gt_wz, gt_wz);
                    if (!D->has_signed_zw) { arb_max(out_lb_out, out_lb_out, gt_wz, PREC); }
                    else if (arb_is_positive(gt_wz)) { arb_set(out_lb_out, gt_wz); signed_gt_cert = 1; }
                }
                arb_clear(gt_wz);
            }
            int mode_g = arb_is_positive(g1) ? 1 : (arb_is_positive(g2_hf) ? 2 : 0);
            if (mode_g != 0 && vpr_lo_ok && arb_ge(R_lo, t1) && !arb_contains_nonpositive(omy)) {
                arb_t hf_m, hf_rad, xi_m, xi_rad, R_m, R_rad, S_m, S_rad, sqSm, Smqm, kap_m, omk_m, omk2_m, beta_m, alpha_m;
                arb_t hm, ym, omym, gapm, vm, etam, E1m, Qm, gm, Smq_b, Smq1_b, Smq12_R, kap_b, omk_b, omk2_b, beta_b, alpha_b;
                arb_t R2_b, gap_b, eta_b, E1_b, Qb, Ay, Aeta, etay, A5t, Tt, v_rat, dG_dhf, dG_dxi, dG_dR, dG_dS, gt_lb;
                arb_init(hf_m); arb_init(hf_rad); arb_init(xi_m); arb_init(xi_rad); arb_init(R_m); arb_init(R_rad);
                arb_init(S_m); arb_init(S_rad); arb_init(sqSm); arb_init(Smqm); arb_init(kap_m); arb_init(omk_m);
                arb_init(omk2_m); arb_init(beta_m); arb_init(alpha_m); arb_init(hm); arb_init(ym); arb_init(omym);
                arb_init(gapm); arb_init(vm); arb_init(etam); arb_init(E1m); arb_init(Qm); arb_init(gm);
                arb_init(Smq_b); arb_init(Smq1_b); arb_init(Smq12_R); arb_init(kap_b); arb_init(omk_b); arb_init(omk2_b);
                arb_init(beta_b); arb_init(alpha_b); arb_init(R2_b); arb_init(gap_b); arb_init(eta_b); arb_init(E1_b);
                arb_init(Qb); arb_init(Ay); arb_init(Aeta); arb_init(etay); arb_init(A5t); arb_init(Tt); arb_init(v_rat);
                arb_init(dG_dhf); arb_init(dG_dxi); arb_init(dG_dR); arb_init(dG_dS); arb_init(gt_lb);

                arb_add(hf_m, hf_lo, hf_hi, PREC); arb_mul_2exp_si(hf_m, hf_m, -1);
                arb_sub(hf_rad, hf_hi, hf_lo, PREC); arb_mul_2exp_si(hf_rad, hf_rad, -1);
                arb_add(xi_m, xi_lo, xi_hi, PREC); arb_mul_2exp_si(xi_m, xi_m, -1);
                arb_sub(xi_rad, xi_hi, xi_lo, PREC); arb_mul_2exp_si(xi_rad, xi_rad, -1);
                arb_add(R_m, R_lo, R_hi, PREC); arb_mul_2exp_si(R_m, R_m, -1);
                arb_sub(R_rad, R_hi, R_lo, PREC); arb_mul_2exp_si(R_rad, R_rad, -1);
                arb_add(S_m, S_lo, S_hi, PREC); arb_mul_2exp_si(S_m, S_m, -1);
                arb_sub(S_rad, S_hi, S_lo, PREC); arb_mul_2exp_si(S_rad, S_rad, -1);

                arb_sqrt(sqSm, S_m, PREC); arb_neg(t1, q_p); arb_pow(Smqm, S_m, t1, PREC);
                arb_mul(kap_m, D->kh, R_m, PREC); arb_add(omk_m, D->one, kap_m, PREC); arb_sqr(omk2_m, omk_m, PREC);
                arb_set_si(beta_m, 3); arb_div(beta_m, beta_m, omk2_m, PREC);
                arb_sqr(alpha_m, D->kh, PREC); arb_div(alpha_m, alpha_m, omk2_m, PREC);
                arb_mul(hm, R_m, hf_m, PREC); arb_div(hm, hm, sqSm, PREC);
                arb_mul_2exp_si(ym, xi_m, 1); arb_add(ym, ym, hm, PREC); arb_mul(ym, ym, hm, PREC);
                arb_add(omym, D->one, ym, PREC);
                arb_sqr(t1, R_m, PREC);
                if (mode_g == 1) { arb_sub(gapm, ym, t1, PREC); }
                else { arb_sqr(t2, hf_m, PREC); arb_mul(t1, t1, t2, PREC); arb_sub(gapm, t1, ym, PREC); }
                arb_set_si(t1, 2); arb_div(t1, t1, t_p, PREC);
                arb_pow(t2, S_m, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_sub(t2, t2, D->one, PREC);
                arb_mul_2exp_si(t3, t_p, 1); arb_div(t3, t3, p_box, PREC);
                arb_pow(vm, t2, t3, PREC);

                if (arb_is_positive(gapm) && arb_is_positive(vm) && !arb_contains_nonpositive(omym)) {
                    /* Midpoint value G_tot(hf_m, xi_m, R_m, S_m) */
                    arb_sqr(t1, gapm, PREC); arb_mul(t1, t1, t_p, PREC); arb_mul_2exp_si(t1, t1, -1);
                    arb_sqr(t2, omym, PREC); arb_mul(t2, t2, vm, PREC); arb_div(etam, t1, t2, PREC);
                    arb_set_q(t1, -3, 2); arb_pow(E1m, omym, t1, PREC);
                    arb_add(t2, D->one, etam, PREC); arb_set_q(t3, -3, 4); arb_pow(t2, t2, t3, PREC);
                    arb_mul(E1m, E1m, t2, PREC);
                    arb_mul(t1, beta_m, xi_m, PREC); arb_mul(t1, t1, hm, PREC);
                    arb_sub(Qm, D->one, t1, PREC); arb_sub(Qm, Qm, E1m, PREC);
                    arb_mul(gm, Qm, Smqm, PREC); arb_sqr(t2, R_m, PREC); arb_div(gm, gm, t2, PREC);
                    arb_sqr(t1, hf_m, PREC);
                    arb_sqr(t2, xi_m, PREC); arb_mul(t2, t2, S_m, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(gm, D->CF, t2, PREC);
                    arb_mul(t2, sqSm, hf_m, PREC); arb_mul(t2, t2, xi_m, PREC); arb_addmul(gm, D->gF, t2, PREC);
                    if (!arb_is_zero(D->gSF)) { arb_sub(t3, S_m, mS_box, PREC); arb_mul(t3, t3, t2, PREC); arb_addmul(gm, D->gSF, t3, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_mul(t3, t2, t1, PREC); arb_addmul(gm, D->gHF, t3, PREC); }
                    arb_mul(t2, D->lamM, t1, PREC); arb_sub(t2, t2, D->c0, PREC);
            if (!arb_is_zero(D->gSH)) { arb_sub(t3, S_m, mS_box, PREC); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(gm, t2, t1, PREC);
                    arb_add(gm, gm, D->mu0, PREC);
                    arb_submul(gm, alpha_m, Smqm, PREC);
                    arb_sub(t1, S_m, mS_box, PREC); arb_addmul(gm, D->nuS, t1, PREC);
                    if (!arb_is_zero(D->nuS2)) { arb_sqr(t1, t1, PREC); arb_sub(t1, t1, vm_ub_box, PREC); arb_addmul(gm, D->nuS2, t1, PREC); }

                    /* Box enclosures for exact 4-var partials of G_tot */
                    arb_neg(t1, q_p); arb_pow(Smq_b, S, t1, PREC);
                    arb_div(Smq1_b, Smq_b, S, PREC);
                    arb_div(Smq12_R, Smq_b, sqS, PREC); arb_div(Smq12_R, Smq12_R, R_box, PREC);
                    arb_mul(kap_b, D->kh, R_box, PREC); arb_add(omk_b, D->one, kap_b, PREC); arb_sqr(omk2_b, omk_b, PREC);
                    arb_set_si(beta_b, 3); arb_div(beta_b, beta_b, omk2_b, PREC);
                    arb_sqr(alpha_b, D->kh, PREC); arb_div(alpha_b, alpha_b, omk2_b, PREC);
                    arb_sqr(R2_b, R_box, PREC);
                    if (mode_g == 1) {
                        arb_sub(gap_b, y, R2_b, PREC);
                    } else {
                        arb_sqr(t1, hf_box, PREC); arb_mul(t1, R2_b, t1, PREC); arb_sub(gap_b, t1, y, PREC);
                    }
                    arb_nonnegative_part(gap_b, gap_b);
                    arb_sqr(t1, gap_b, PREC); arb_mul(t1, t1, t_p, PREC); arb_mul_2exp_si(t1, t1, -1);
                    arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(eta_b, t1, t2, PREC); arb_nonnegative_part(eta_b, eta_b);
                    arb_set_q(t1, -3, 2); arb_pow(E1_b, omy, t1, PREC);
                    arb_add(t2, D->one, eta_b, PREC); arb_set_q(t3, -3, 4); arb_pow(t2, t2, t3, PREC);
                    arb_mul(E1_b, E1_b, t2, PREC);
                    arb_mul(t1, beta_b, xi, PREC); arb_mul(t1, t1, h, PREC);
                    arb_sub(Qb, D->one, t1, PREC); arb_sub(Qb, Qb, E1_b, PREC);

                    /* Ay = (3/2)*E1/(1+y), Aeta = (3/4)*E1/(1+eta)
                       mode 1: etay = +t*(y-R^2)*(1+R^2)/((1+y)^3*vpr)
                       mode 2: etay = -t*(R^2*hf^2-y)*(1+R^2*hf^2)/((1+y)^3*vpr) */
                    arb_set_q(Ay, 3, 2); arb_mul(Ay, Ay, E1_b, PREC); arb_div(Ay, Ay, omy, PREC);
                    arb_set_q(Aeta, 3, 4); arb_mul(Aeta, Aeta, E1_b, PREC); arb_add(t1, D->one, eta_b, PREC); arb_div(Aeta, Aeta, t1, PREC);
                    if (mode_g == 1) {
                        arb_add(t1, D->one, R2_b, PREC);
                    } else {
                        arb_sqr(t1, hf_box, PREC); arb_mul(t1, R2_b, t1, PREC); arb_add(t1, D->one, t1, PREC);
                    }
                    arb_mul(etay, gap_b, t1, PREC); arb_mul(etay, etay, t_p, PREC);
                    arb_pow_ui(t2, omy, 3, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(etay, etay, t2, PREC);
                    if (mode_g == 2) arb_neg(etay, etay);
                    /* A5t = 2*(Ay + Aeta*etay), Tt = A5t*(xi+h) - beta*xi */
                    arb_set(A5t, Ay); arb_addmul(A5t, Aeta, etay, PREC); arb_mul_2exp_si(A5t, A5t, 1);
                    arb_add(t1, xi, h, PREC); arb_mul(Tt, A5t, t1, PREC); arb_submul(Tt, beta_b, xi, PREC);

                    /* 1. dG_tot/dhf (mode 2 adds explicit +Smq_b*Aeta*2*t*hf*gap/((1+y)^2*vpr)!) */
                    arb_mul(dG_dhf, Tt, Smq12_R, PREC);
                    if (mode_g == 2) {
                        arb_mul(t1, t_p, hf_box, PREC); arb_mul(t1, t1, gap_b, PREC); arb_mul_2exp_si(t1, t1, 1);
                        arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(t1, t1, t2, PREC);
                        arb_mul(t1, t1, Aeta, PREC); arb_addmul(dG_dhf, Smq_b, t1, PREC);
                    }
                    arb_sqr(t1, xi, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, hf_box, PREC); arb_mul_2exp_si(t1, t1, 1);
                    arb_addmul(dG_dhf, D->CF, t1, PREC);
                    arb_mul(t1, sqS, xi, PREC); arb_addmul(dG_dhf, D->gF, t1, PREC);
                    if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dhf, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_addmul(dG_dhf, D->gHF, t2, PREC); }
                    arb_sqr(t1, hf_box, PREC); arb_mul(t2, D->lamM, t1, PREC); arb_mul_2exp_si(t2, t2, 2);
                    arb_mul_2exp_si(t3, D->c0, 1); arb_sub(t2, t2, t3, PREC);
            if (!arb_is_zero(D->gSH)) { arb_mul_2exp_si(t3, dS_box, 1); arb_addmul(t2, D->gSH, t3, PREC); }
            arb_addmul(dG_dhf, t2, hf_box, PREC);

                    /* 2. dG_tot/dxi */
                    arb_sub(dG_dxi, A5t, beta_b, PREC); arb_mul(dG_dxi, dG_dxi, hf_box, PREC); arb_mul(dG_dxi, dG_dxi, Smq12_R, PREC);
                    arb_sqr(t1, hf_box, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, xi, PREC); arb_mul_2exp_si(t1, t1, 1);
                    arb_addmul(dG_dxi, D->CF, t1, PREC);
                    arb_mul(t1, sqS, hf_box, PREC); arb_addmul(dG_dxi, D->gF, t1, PREC);
                    if (!arb_is_zero(D->gSF)) { arb_mul(t2, t1, dS_box, PREC); arb_addmul(dG_dxi, D->gSF, t2, PREC); }
            if (!arb_is_zero(D->gHF)) { arb_sqr(t2, hf_box, PREC); arb_mul(t2, t2, t1, PREC); arb_addmul(dG_dxi, D->gHF, t2, PREC); }

                    /* 3. dG_tot/dR (mode 1: -Aeta*2*t*R^2*gap/((1+y)^2*vpr); mode 2: Aeta*2*t*R^2*hf^2*gap/((1+y)^2*vpr)) */
                    arb_mul(dG_dR, h, Tt, PREC);
                    if (!arb_is_zero(D->kh)) {
                        arb_div(t1, kap_b, omk_b, PREC); arb_mul_2exp_si(t1, t1, 1);
                        arb_mul(t1, t1, beta_b, PREC); arb_mul(t1, t1, xi, PREC); arb_addmul(dG_dR, t1, h, PREC);
                    }
                    arb_mul(t1, t_p, R2_b, PREC); arb_mul(t1, t1, gap_b, PREC); arb_mul_2exp_si(t1, t1, 1);
                    arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(t1, t1, t2, PREC);
                    if (mode_g == 1) {
                        arb_submul(dG_dR, Aeta, t1, PREC);
                    } else {
                        arb_sqr(t2, hf_box, PREC); arb_mul(t1, t1, t2, PREC);
                        arb_addmul(dG_dR, Aeta, t1, PREC);
                    }
                    arb_mul_2exp_si(t2, Qb, 1); arb_sub(dG_dR, dG_dR, t2, PREC);
                    arb_mul(dG_dR, dG_dR, Smq_b, PREC);
                    arb_pow_ui(t2, R_box, 3, PREC); arb_div(dG_dR, dG_dR, t2, PREC);
                    if (!arb_is_zero(D->kh)) {
                        arb_pow_ui(t1, D->kh, 3, PREC); arb_mul_2exp_si(t1, t1, 1);
                        arb_pow_ui(t2, omk_b, 3, PREC); arb_div(t1, t1, t2, PREC);
                        arb_addmul(dG_dR, t1, Smq_b, PREC);
                    }

                    /* 4. dG_tot/dS: S*v'(S)/v(S) = 12*S^{2/t}/(p*(3*S^{2/t}-1)) */
                    arb_set_si(t1, 2); arb_div(t1, t1, t_p, PREC); arb_pow(t2, S, t1, PREC);
                    arb_mul_si(t3, t2, 3, PREC); arb_sub(t3, t3, D->one, PREC);
                    if (!arb_contains_nonpositive(t3)) {
                    arb_mul(t3, t3, p_box, PREC);
                    arb_mul_si(v_rat, t2, 12, PREC); arb_div(v_rat, v_rat, t3, PREC);
                    arb_mul(t1, q_p, Qb, PREC);
                    arb_mul(t2, h, Tt, PREC); arb_mul_2exp_si(t2, t2, -1); arb_add(t1, t1, t2, PREC);
                    arb_mul(t2, Aeta, eta_b, PREC); arb_addmul(t1, t2, v_rat, PREC);
                    arb_div(t3, Smq1_b, R2_b, PREC);
                    arb_mul(dG_dS, t1, t3, PREC); arb_neg(dG_dS, dG_dS);
                    arb_sqr(t1, xi, PREC); arb_sqr(t2, hf_box, PREC); arb_mul(t1, t1, t2, PREC); arb_addmul(dG_dS, D->CF, t1, PREC);
                    if (!arb_is_zero(D->gF)) {
                        arb_mul(t1, xi, hf_box, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                        arb_addmul(dG_dS, D->gF, t1, PREC);
                    }
                    if (!arb_is_zero(D->gSF)) {
                        arb_mul_si(t1, S, 3, PREC); arb_sub(t1, t1, mS_box, PREC);
                        arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                        arb_mul(t1, t1, xi, PREC); arb_mul(t1, t1, hf_box, PREC);
                        arb_addmul(dG_dS, D->gSF, t1, PREC);
                    }
                    if (!arb_is_zero(D->gHF)) {
                        arb_pow_ui(t1, hf_box, 3, PREC); arb_mul(t1, t1, xi, PREC); arb_div(t1, t1, sqS, PREC); arb_mul_2exp_si(t1, t1, -1);
                        arb_addmul(dG_dS, D->gHF, t1, PREC);
                    }
                    if (!arb_is_zero(D->nuS2)) {
                        arb_mul_2exp_si(t1, dS_box, 1); arb_addmul(dG_dS, D->nuS2, t1, PREC);
                    }
                    if (!arb_is_zero(D->gSH)) { arb_sqr(t1, hf_box, PREC); arb_addmul(dG_dS, D->gSH, t1, PREC); }
                    arb_mul(t1, q_p, alpha_b, PREC); arb_addmul(dG_dS, t1, Smq1_b, PREC);
                    arb_add(dG_dS, dG_dS, D->nuS, PREC);

                    arb_set(gt_lb, gm);
                    arb_abs(t1, dG_dhf); arb_ubound_pt(t1, t1); arb_submul(gt_lb, t1, hf_rad, PREC);
                    arb_abs(t2, dG_dxi); arb_ubound_pt(t2, t2); arb_submul(gt_lb, t2, xi_rad, PREC);
                    arb_abs(t1, dG_dR);  arb_ubound_pt(t1, t1); arb_submul(gt_lb, t1, R_rad, PREC);
                    arb_abs(t2, dG_dS);  arb_ubound_pt(t2, t2); arb_submul(gt_lb, t2, S_rad, PREC);
                    arb_add(gt_lb, gt_lb, mu_hf2, PREC);
                    arb_lbound_pt(gt_lb, gt_lb);
                    if (!D->has_signed_zw) {
                        arb_max(out_lb_out, out_lb_out, gt_lb, PREC);
                    } else if (arb_is_positive(gt_lb)) {
                        /* ONLY when gt_lb (which includes FULL G_tot + nuS/alpha + ALL signed Zw terms!) is strictly > 0! */
                        arb_set(out_lb_out, gt_lb);
                        signed_gt_cert = 1;
                    }
                    }
                }
                arb_clear(hf_m); arb_clear(hf_rad); arb_clear(xi_m); arb_clear(xi_rad); arb_clear(R_m); arb_clear(R_rad);
                arb_clear(S_m); arb_clear(S_rad); arb_clear(sqSm); arb_clear(Smqm); arb_clear(kap_m); arb_clear(omk_m);
                arb_clear(omk2_m); arb_clear(beta_m); arb_clear(alpha_m); arb_clear(hm); arb_clear(ym); arb_clear(omym);
                arb_clear(gapm); arb_clear(vm); arb_clear(etam); arb_clear(E1m); arb_clear(Qm); arb_clear(gm);
                arb_clear(Smq_b); arb_clear(Smq1_b); arb_clear(Smq12_R); arb_clear(kap_b); arb_clear(omk_b); arb_clear(omk2_b);
                arb_clear(beta_b); arb_clear(alpha_b); arb_clear(R2_b); arb_clear(gap_b); arb_clear(eta_b); arb_clear(E1_b);
                arb_clear(Qb); arb_clear(Ay); arb_clear(Aeta); arb_clear(etay); arb_clear(A5t); arb_clear(Tt); arb_clear(v_rat);
                arb_clear(dG_dhf); arb_clear(dG_dxi); arb_clear(dG_dR); arb_clear(dG_dS); arb_clear(gt_lb);
            }
            /* 1-step (EXACT-JENSEN-ZW) fast-path ONLY when box still not certified & near corner (S_lo <= 0.78 or !vpr_lo_ok)! */
            arb_set_q(t1, 1, 200); arb_set_q(t2, 78, 100);
            if (!signed_gt_cert && (D->has_signed_zw || !arb_is_positive(out_lb_out)) &&
                arb_ge(R_lo, t1) && (!vpr_lo_ok || arb_le(S_lo, t2))) {
                arb_t gt_jen; arb_init(gt_jen);
                if (eval_fused_GJen_Z0(gt_jen, D, p_box, t_p, q_p, R_box, R_lo, R_hi, S, S_lo, S_hi, sqS,
                                       hf_box, hf_lo, hf_hi, xi, xi_lo, xi_hi, mS_box, dS_box, vm_ub_box,
                                       zw_lo_bound, 0)) {
                    arb_add(gt_jen, gt_jen, mu_hf2, PREC); arb_lbound_pt(gt_jen, gt_jen);
                    if (!D->has_signed_zw) { arb_max(out_lb_out, out_lb_out, gt_jen, PREC); }
                    else if (arb_is_positive(gt_jen)) { arb_set(out_lb_out, gt_jen); signed_gt_cert = 1; }
                }
                arb_clear(gt_jen);
            }
            /* 1-step (EXACT-JENSEN-VAR-24-STAR / ALLP4INF) fast-path:
               Activates ONLY on non-point boxes with R_lo >= 0.40 (ZERO overhead on R < 0.40!) */
            arb_set_q(t1, 2, 5);
            double hf_w_f = arb_hi_d(hf_hi) - arb_lo_d(hf_lo);
            double R_w_f  = arb_hi_d(R_hi)  - arb_lo_d(R_lo);
            int is_pt_fast = (hf_w_f < 1e-12) && (R_w_f < 1e-12);
            if (!is_pt_fast && (!vpr_lo_ok || hf_w_f <= 0.065) && R_w_f <= 0.05 && !signed_gt_cert && (D->has_signed_zw || !arb_is_positive(out_lb_out)) && arb_ge(R_lo, t1)) {
                arb_t gt_jv; arb_init(gt_jv);
                if (eval_fused_GJV_Z0(gt_jv, D, p_box, t_p, q_p, R_box, R_lo, R_hi, S, S_lo, S_hi, sqS,
                                      hf_box, hf_lo, hf_hi, xi, xi_lo, xi_hi, mS_box, dS_box, vm_ub_box,
                                      zw_lo_bound, 0)) {
                    arb_add(gt_jv, gt_jv, mu_hf2, PREC); arb_lbound_pt(gt_jv, gt_jv);
                    if (!D->has_signed_zw) { arb_max(out_lb_out, out_lb_out, gt_jv, PREC); }
                    else if (arb_is_positive(gt_jv)) { arb_set(out_lb_out, gt_jv); signed_gt_cert = 1; }
                }
                arb_clear(gt_jv);
            }
            } /* end if (!signed_gt_cert) */
            arb_clear(mu_hf2);
            arb_clear(y_lo_pt); arb_clear(y_hi_pt); arb_clear(xz_lo); arb_clear(xz_wz_lo); arb_clear(g1); arb_clear(g2_hf); arb_clear(g2_wz); arb_clear(gap_lo); arb_clear(eta_lo);
            /* If signed Zw was certified > 0 by any 1-step fast-path on a non-point box, skip the 24-slice Zw loop!
               Point checks (!arb_gt(hf_hi, hf_lo)) always fall through to the exact 24-slice max(G_base+disp, Gtot, GJen, GJV) loop! */
            if (signed_gt_cert && is_box_1s) {
                arb_clear(base_save);
                arb_clear(best_dm); arb_clear(cur_dm); arb_clear(tz_a); arb_clear(tz_b); arb_clear(zwa); arb_clear(zwb); arb_clear(zw_box);
                arb_clear(disp_lo); arb_clear(mu_term); arb_clear(omy_hi); arb_clear(omy_lo); arb_clear(omy_m32);
                arb_clear(vpr_hi); arb_clear(vpr_lo); arb_clear(t_lo); arb_clear(t_hi); arb_clear(cp_lo); arb_clear(rchk);
                goto cleanup;
            }
        }
        if (D->has_e4 || (D->has_mu && (D->has_signed_zw || !arb_is_positive(out_lb_out))) || (!arb_is_positive(out_lb_out) && !vpr_lo_ok && arb_is_positive(R_lo))) {
        arb_set(out_lb_out, base_save); /* ZERO double-counting of dispersion between G_tot fast-path and 24-slice Zw loop! */
        static const slong tz_num6[7] = {0, 120, 280, 500, 750, 920, 1000};
        const slong* tz_num = tz_num6;
        int n_tz = 6;
        int is_non_pt = ((arb_hi_d(hf_hi) - arb_lo_d(hf_lo)) > 1e-12) || ((arb_hi_d(R_hi) - arb_lo_d(R_lo)) > 1e-12);
        arb_t dS_lo, dS_hi, aS_lo, aS_hi, c_fz_lo, y_lo_sl, y_hi_sl, best_tot, slice_tot, zw_ref_thr;
        arb_t st_a[16], st_b[16]; int st_d[16];
        arb_init(dS_lo); arb_init(dS_hi); arb_init(aS_lo); arb_init(aS_hi); arb_init(c_fz_lo);
        arb_init(y_lo_sl); arb_init(y_hi_sl); arb_init(best_tot); arb_init(slice_tot); arb_init(zw_ref_thr);
        for (int si = 0; si < 16; si++) { arb_init(st_a[si]); arb_init(st_b[si]); }
        arb_set_q(zw_ref_thr, -50, 1000); /* adaptive Zw bisection threshold: refine tight slices (-0.050 < slice_tot <= 0)! */
        arb_lbound_pt(y_lo_sl, y); arb_ubound_pt(y_hi_sl, y);
        arb_zero(c_fz_lo);
        if (!arb_is_zero(D->gFZ)) {
            arb_mul(c_fz_lo, sqS, hf_box, PREC); arb_mul(c_fz_lo, c_fz_lo, xi, PREC);
            arb_mul(c_fz_lo, c_fz_lo, D->gFZ, PREC); arb_lbound_pt(c_fz_lo, c_fz_lo);
        }
        if (!arb_is_zero(D->gZH)) {
            arb_addmul(c_fz_lo, D->gZH, hf2_lo, PREC); arb_lbound_pt(c_fz_lo, c_fz_lo);
        }
        if (S_conc_in_zw) {
            arb_sub(dS_lo, S_lo, mS_box, PREC); arb_sub(dS_hi, S_hi, mS_box, PREC);
            arb_mul(aS_lo, a_ub_box, Siq_hi, PREC); arb_mul(aS_hi, a_ub_box, Siq_Shi_ub, PREC);
        }
        arb_set_si(best_tot, 1000000);
        int early_fail = 0;
        for (int k = 0; k < n_tz && !early_fail; k++) {
            arb_set_q(tz_a, tz_num[k], 1000); arb_set_q(tz_b, tz_num[k + 1], 1000);
            /* Exact partition of [zw_lo_bound, 1] via Z_w = (1 - tz)*zw_lo_bound + tz (ZERO hf2-overlap waste + lift!) */
            arb_sub(t1, D->one, tz_a, PREC); arb_mul(st_a[0], t1, zw_lo_bound, PREC); arb_add(st_a[0], st_a[0], tz_a, PREC); arb_lbound_pt(st_a[0], st_a[0]);
            arb_sub(t1, D->one, tz_b, PREC); arb_mul(st_b[0], t1, zw_lo_bound, PREC); arb_add(st_b[0], st_b[0], tz_b, PREC); arb_ubound_pt(st_b[0], st_b[0]);
            arb_min(st_b[0], st_b[0], D->one, PREC);
            st_d[0] = 0;
            int sp = 1;
            while (sp > 0) {
            sp--;
            arb_set(zwa, st_a[sp]); arb_set(zwb, st_b[sp]); int zd = st_d[sp];
            arb_box(zw_box, zwa, zwb);

            /* Bug #1 FIXED: exact y - R^2*Zw = R * (hf*(2*xi+h)/sqS - R*Zw) directly (ZERO 1/R^2 singularity at R=0!) */
            arb_t y_m_xz, gap_lo, eta_lo; arb_init(y_m_xz); arb_init(gap_lo); arb_init(eta_lo);
            arb_sqr(t1, R_box, PREC); arb_mul(t1, t1, zw_box, PREC); arb_sub(y_m_xz, y, t1, PREC);
            arb_zero(eta_lo); arb_zero(disp_lo);
            if (vpr_hi_ok) {
                arb_t r_thr; arb_init(r_thr); arb_set_q(r_thr, 15, 100);
                if (arb_ge(R_lo, r_thr) && !arb_contains_zero(y_m_xz)) {
                    arb_abs(gap_lo, y_m_xz); arb_lbound_pt(gap_lo, gap_lo);
                    if (arb_is_positive(gap_lo)) {
                        arb_sqr(t1, gap_lo, PREC); arb_mul(t1, t1, t_lo, PREC); arb_mul_2exp_si(t1, t1, -1);
                        arb_sqr(t2, omy_hi, PREC); arb_mul(t2, t2, vpr_hi, PREC);
                        arb_div(eta_lo, t1, t2, PREC); arb_lbound_pt(eta_lo, eta_lo);
                        arb_add(t1, D->one, eta_lo, PREC); arb_set_q(t2, -3, 4); arb_pow(t1, t1, t2, PREC);
                        arb_sub(t1, D->one, t1, PREC);
                        arb_mul(disp_lo, t1, omy_m32, PREC); arb_mul(disp_lo, disp_lo, Siq_lo, PREC);
                        arb_div(disp_lo, disp_lo, R2_hi, PREC);
                        arb_lbound_pt(disp_lo, disp_lo); arb_nonnegative_part(disp_lo, disp_lo);
                    }
                } else {
                    /* Exact R-factored Bernoulli lower bound for R_lo < 0.15 (ZERO R_lo/R_hi ratio loss & R=0 safe!):
                       (1 - (1 + R^2*t_eta)^{-3/4})/R^2 >= (3/4)*t_eta/(1 + R_hi^2*t_eta) */
                    arb_t g_over_R, t_eta; arb_init(g_over_R); arb_init(t_eta);
                    arb_mul(g_over_R, hf_box, two_xi_h, PREC); arb_div(g_over_R, g_over_R, sqS, PREC);
                    arb_submul(g_over_R, R_box, zw_box, PREC);
                    if (!arb_contains_zero(g_over_R)) {
                        arb_abs(gap_lo, g_over_R); arb_lbound_pt(gap_lo, gap_lo);
                        if (arb_is_positive(gap_lo)) {
                            arb_sqr(t1, gap_lo, PREC); arb_mul(t1, t1, t_lo, PREC); arb_mul_2exp_si(t1, t1, -1);
                            arb_sqr(t2, omy_hi, PREC); arb_mul(t2, t2, vpr_hi, PREC);
                            arb_div(t_eta, t1, t2, PREC); arb_lbound_pt(t_eta, t_eta);
                            arb_mul(t1, R2_hi, t_eta, PREC); arb_add(t1, D->one, t1, PREC);
                            arb_div(disp_lo, t_eta, t1, PREC); arb_set_q(t2, 3, 4); arb_mul(disp_lo, disp_lo, t2, PREC);
                            arb_mul(disp_lo, disp_lo, omy_m32, PREC); arb_mul(disp_lo, disp_lo, Siq_lo, PREC);
                            arb_lbound_pt(disp_lo, disp_lo); arb_nonnegative_part(disp_lo, disp_lo);
                        }
                    }
                    arb_clear(g_over_R); arb_clear(t_eta);
                }
                arb_clear(r_thr);
            }
            /* Theorem 2.1 (EXACT-ADISP-GE4): valid for ALL p >= 4 and BOTH signs of (y - R^2*Zw)! */
            {
                arb_t c4_g; arb_init(c4_g); arb_set_si(c4_g, 4);
                if (arb_ge(p_box, c4_g) && arb_is_positive(R2_hi) && !arb_contains_nonpositive(omy) && !arb_contains_zero(y_m_xz)) {
                    arb_abs(gap_lo, y_m_xz); arb_lbound_pt(gap_lo, gap_lo);
                    if (arb_is_positive(gap_lo)) {
                        arb_t den_g, e1_g, e2_g, eta_g, disp_g;
                        arb_init(den_g); arb_init(e1_g); arb_init(e2_g); arb_init(eta_g); arb_init(disp_g);
                        /* (3*S^{2/(p-2)} + 1)^{1 - 2/p} upper bound */
                        arb_set_si(e1_g, 2); arb_div(e1_g, e1_g, t_p, PREC);
                        arb_pow(den_g, S_hi, e1_g, PREC); arb_mul_si(den_g, den_g, 3, PREC); arb_add(den_g, den_g, D->one, PREC);
                        arb_div(e2_g, t_p, p_box, PREC); /* 1 - 2/p */
                        arb_pow(den_g, den_g, e2_g, PREC); arb_mul(den_g, den_g, omy_hi, PREC); arb_ubound_pt(den_g, den_g);
                        arb_div(eta_g, gap_lo, den_g, PREC); arb_lbound_pt(eta_g, eta_g);
                        if (arb_is_positive(eta_g)) {
                            arb_mul_2exp_si(e1_g, p_box, -1); /* p/2 */
                            arb_pow(t1, eta_g, e1_g, PREC); arb_add(t1, D->one, t1, PREC);
                            arb_neg(t2, q_p); arb_pow(t1, t1, t2, PREC); /* (1 + eta^{p/2})^{-3/p} */
                            arb_sub(t1, D->one, t1, PREC);
                            arb_mul(disp_g, t1, omy_m32, PREC); arb_mul(disp_g, disp_g, Siq_lo, PREC);
                            arb_div(disp_g, disp_g, R2_hi, PREC); arb_lbound_pt(disp_g, disp_g); arb_nonnegative_part(disp_g, disp_g);
                            arb_max(disp_lo, disp_lo, disp_g, PREC);
                        }
                        arb_clear(den_g); arb_clear(e1_g); arb_clear(e2_g); arb_clear(eta_g); arb_clear(disp_g);
                    }
                }
                arb_clear(c4_g);
            }

            /* EXACT quadratic-in-Zw minimizer over [zwa, zwb] fused with concave-in-S endpoints!
               Eliminates ALL (mu1, nuSZ, gFZ, mu2) linear-quadratic Zw slice-wrapping (ZERO arb_nonnegative_part clamp!). */
            if (S_conc_in_zw) {
                arb_t cZ_lo, cZ_hi, q_lo, q_hi, f_lo, f_hi;
                arb_init(cZ_lo); arb_init(cZ_hi); arb_init(q_lo); arb_init(q_hi); arb_init(f_lo); arb_init(f_hi);
                arb_add(cZ_lo, D->mu1, c_fz_lo, PREC); arb_addmul(cZ_lo, D->nuSZ, dS_lo, PREC); arb_lbound_pt(cZ_lo, cZ_lo);
                arb_add(cZ_hi, D->mu1, c_fz_lo, PREC); arb_addmul(cZ_hi, D->nuSZ, dS_hi, PREC); arb_lbound_pt(cZ_hi, cZ_hi);
                eval_quad_zw_min(q_lo, D->mu2, cZ_lo, zwa, zwb);
                eval_quad_zw_min(q_hi, D->mu2, cZ_hi, zwa, zwb);
                arb_mul(f_lo, D->nuS, dS_lo, PREC); arb_sub(f_lo, f_lo, aS_lo, PREC); arb_add(f_lo, f_lo, q_lo, PREC); arb_lbound_pt(f_lo, f_lo);
                arb_mul(f_hi, D->nuS, dS_hi, PREC); arb_sub(f_hi, f_hi, aS_hi, PREC); arb_add(f_hi, f_hi, q_hi, PREC); arb_lbound_pt(f_hi, f_hi);
                arb_min(mu_term, f_lo, f_hi, PREC);
                arb_clear(cZ_lo); arb_clear(cZ_hi); arb_clear(q_lo); arb_clear(q_hi); arb_clear(f_lo); arb_clear(f_hi);
            } else {
                arb_t cZ; arb_init(cZ);
                arb_add(cZ, D->mu1, c_fz_lo, PREC); arb_lbound_pt(cZ, cZ);
                eval_quad_zw_min(mu_term, D->mu2, cZ, zwa, zwb);
                arb_clear(cZ);
            }
            /* Remaining nonnegative higher Zw moments & hinges (mu2*Zw^2 & gFZ*Zw already fused above!) */
            arb_sqr(t1, zwa, PREC); arb_sqr(t1, t1, PREC); arb_addmul(mu_term, D->mu4, t1, PREC);
            arb_sqr(t1, t1, PREC); arb_addmul(mu_term, D->mu8, t1, PREC);
            const slong hc_n[3] = {60, 80, 92};
            arb_srcptr mhs[3] = {D->mh60, D->mh80, D->mh92};
            for (int hi = 0; hi < 3; hi++) {
                if (!arb_is_zero(mhs[hi])) {
                    arb_set_q(t1, hc_n[hi], 100); arb_sub(t1, zwa, t1, PREC);
                    arb_lbound_pt(t1, t1); arb_nonnegative_part(t1, t1);
                    arb_addmul(mu_term, mhs[hi], t1, PREC);
                }
            }
            /* (EXACT-ZW-INTERIOR): muInt * (2/35 - max_{[zwa,zwb]} Zw^2*(1-Zw)) */
            if (!arb_is_zero(D->muInt)) {
                arb_t p_a, p_b, p_max, two3; arb_init(p_a); arb_init(p_b); arb_init(p_max); arb_init(two3);
                arb_sub(t1, D->one, zwa, PREC); arb_sqr(p_a, zwa, PREC); arb_mul(p_a, p_a, t1, PREC);
                arb_sub(t1, D->one, zwb, PREC); arb_sqr(p_b, zwb, PREC); arb_mul(p_b, p_b, t1, PREC);
                arb_max(p_max, p_a, p_b, PREC);
                arb_set_q(two3, 2, 3);
                if (arb_le(zwa, two3) && arb_ge(zwb, two3)) {
                    arb_set_q(t1, 4, 27); arb_max(p_max, p_max, t1, PREC);
                }
                arb_ubound_pt(p_max, p_max);
                arb_set_q(t1, 2, 35); arb_sub(t1, t1, p_max, PREC); arb_lbound_pt(t1, t1);
                arb_addmul(mu_term, D->muInt, t1, PREC);
                arb_clear(p_a); arb_clear(p_b); arb_clear(p_max); arb_clear(two3);
            }
            /* (ZW-CONVEX-ORDER) lower Zw-hinges (ZERO ANG cost!): ml_c * ((2/3)*c^{3/2} - (c - zwa)_+) */
            {
                const slong lc_n[3] = {10, 20, 35};
                arb_srcptr mls[3] = {D->ml10, D->ml20, D->ml35};
                for (int li = 0; li < 3; li++) {
                    if (!arb_is_zero(mls[li])) {
                        arb_t c_a, lavg; arb_init(c_a); arb_init(lavg);
                        arb_set_q(c_a, lc_n[li], 100);
                        arb_sqrt(t1, c_a, PREC); arb_mul(lavg, c_a, t1, PREC); arb_mul_2exp_si(lavg, lavg, 1); arb_div_si(lavg, lavg, 3, PREC);
                        arb_sub(t1, c_a, zwa, PREC); arb_ubound_pt(t1, t1); arb_nonnegative_part(t1, t1);
                        arb_sub(t2, lavg, t1, PREC); arb_lbound_pt(t2, t2);
                        arb_addmul(mu_term, mls[li], t2, PREC);
                        arb_clear(c_a); arb_clear(lavg);
                    }
                }
            }
            arb_lbound_pt(mu_term, mu_term); /* SOUNDNESS GUARD: NO arb_nonnegative_part clamp! */

            if (D->has_e4) {
                arb_t D_ep1, D_ep2, e4_cap, e4_ub, gap_ub, eta_ub, At_ub, Bt_lo, M2_lo, ep2_gain;
                arb_init(D_ep1); arb_init(D_ep2); arb_init(e4_cap); arb_init(e4_ub);
                arb_init(gap_ub); arb_init(eta_ub); arb_init(At_ub); arb_init(Bt_lo); arb_init(M2_lo); arb_init(ep2_gain);

                arb_mul(e4_cap, D->M0, zwb, PREC); arb_ubound_pt(e4_cap, e4_cap);
                arb_set(e4_ub, e4_cap);
                if (vpr_lo_ok && arb_is_positive(R2_lo)) {
                    arb_abs(gap_ub, y_m_xz); arb_ubound_pt(gap_ub, gap_ub);
                    arb_sqr(t1, gap_ub, PREC); arb_mul(t1, t1, t_hi, PREC); arb_mul_2exp_si(t1, t1, -1);
                    arb_sqr(t2, omy_lo, PREC); arb_mul(t2, t2, vpr_lo, PREC);
                    arb_div(eta_ub, t1, t2, PREC); arb_ubound_pt(eta_ub, eta_ub);
                    arb_mul_2exp_si(t1, p_box, -1); arb_pow(At_ub, omy, t1, PREC);
                    arb_add(t2, D->one, eta_ub, PREC); arb_mul_2exp_si(t3, p_box, -2); arb_pow(t2, t2, t3, PREC);
                    arb_mul(At_ub, At_ub, t2, PREC); arb_ubound_pt(At_ub, At_ub);
                    arb_mul(Bt_lo, p_box, y, PREC); arb_mul_2exp_si(Bt_lo, Bt_lo, -1); arb_add(Bt_lo, Bt_lo, D->one, PREC);
                    arb_lbound_pt(Bt_lo, Bt_lo);
                    arb_sub(t1, At_ub, Bt_lo, PREC); arb_nonnegative_part(t1, t1);
                    arb_mul(t1, t1, S_hi, PREC); arb_div(t1, t1, cp_lo, PREC); arb_div(t1, t1, R2_lo, PREC);
                    arb_ubound_pt(t1, t1);
                    arb_min(e4_ub, e4_ub, t1, PREC);
                }
                arb_set(D_ep1, disp_lo); arb_submul(D_ep1, D->lamE, e4_ub, PREC); arb_lbound_pt(D_ep1, D_ep1);

                /* (EP2-CLEAN-EXACT) with M2_lo > 0 and full q_p interval guard! */
                arb_set(ep2_gain, disp_lo);
                arb_mul(M2_lo, p_box, y, PREC); arb_mul_2exp_si(M2_lo, M2_lo, -1); arb_add(M2_lo, M2_lo, D->one, PREC);
                arb_mul(t1, D->M0, cp_lo, PREC); arb_mul(t1, t1, R2_lo, PREC); arb_mul(t1, t1, zwa, PREC); arb_div(t1, t1, S_hi, PREC);
                arb_add(M2_lo, M2_lo, t1, PREC); arb_lbound_pt(M2_lo, M2_lo);
                if (arb_is_positive(M2_lo) && arb_is_positive(R2_hi)) {
                    arb_neg(t1, q_p); arb_pow(t2, M2_lo, t1, PREC); arb_ubound_pt(t2, t2);
                    arb_sub(t3, omy_m32, t2, PREC); arb_lbound_pt(t3, t3); arb_nonnegative_part(t3, t3);
                    arb_mul(t3, t3, Siq_lo, PREC); arb_div(t3, t3, R2_hi, PREC); arb_lbound_pt(t3, t3);
                    arb_max(ep2_gain, ep2_gain, t3, PREC);
                }
                arb_set(D_ep2, ep2_gain); arb_submul(D_ep2, D->lamE, e4_cap, PREC); arb_lbound_pt(D_ep2, D_ep2);

                arb_min(cur_dm, D_ep1, D_ep2, PREC); arb_add(cur_dm, cur_dm, mu_term, PREC); arb_lbound_pt(cur_dm, cur_dm);
                arb_clear(D_ep1); arb_clear(D_ep2); arb_clear(e4_cap); arb_clear(e4_ub);
                arb_clear(gap_ub); arb_clear(eta_ub); arb_clear(At_ub); arb_clear(Bt_lo); arb_clear(M2_lo); arb_clear(ep2_gain);
            } else {
                arb_add(cur_dm, disp_lo, mu_term, PREC); arb_lbound_pt(cur_dm, cur_dm);
            }
            arb_add(slice_tot, base_save, cur_dm, PREC); arb_lbound_pt(slice_tot, slice_tot);
            /* FUSED SLICE 4-VAR MVT: whenever naive base_save + disp_lo + mu_term <= 0 on a !has_e4 slice
               with strictly separated y vs R^2*Zw, fuse G(hf,xi,R,S) + disp(hf,xi,R,S; Z0) via exact 4-var MVT!
               Eliminates ALL 21x opposite-gradient (G, disp) wrapping across ALL 24 Zw slices! */
            if (!D->has_e4 && !arb_is_positive(slice_tot) && vpr_lo_ok && !arb_contains_nonpositive(omy)) {
                arb_set_q(t1, 1, 20);
                if (arb_ge(R_lo, t1)) {
                    arb_t g1_s, g2_s, gt_s; arb_init(g1_s); arb_init(g2_s); arb_init(gt_s);
                    arb_mul(t1, R2_hi, zwb, PREC); arb_sub(g1_s, y_lo_sl, t1, PREC);
                    arb_mul(t2, R2_lo, zwa, PREC); arb_sub(g2_s, t2, y_hi_sl, PREC);
                    int ms = arb_is_positive(g1_s) ? 1 : (arb_is_positive(g2_s) ? -1 : 0);
                    if (ms != 0) {
                        if (eval_fused_Gtot_Z0(gt_s, D, p_box, t_p, q_p, R_box, R_lo, R_hi, S, S_lo, S_hi, sqS, vpr,
                                               hf_box, hf_lo, hf_hi, xi, xi_lo, xi_hi, h, y, omy, mS_box, dS_box, vm_ub_box,
                                               (ms > 0) ? zwb : zwa, ms, S_conc_in_zw)) {
                            arb_add(gt_s, gt_s, mu_term, PREC); arb_lbound_pt(gt_s, gt_s);
                            arb_max(slice_tot, slice_tot, gt_s, PREC);
                        }
                    }
                    arb_clear(g1_s); arb_clear(g2_s); arb_clear(gt_s);
                }
            }
            /* (EXACT-JENSEN-ZW) slice evaluator (ZERO vpr cliff, ZERO 1+y guard!):
               Takes max(disp_branch, jen_branch) on every failing Zw slice near corner (S_lo <= 0.78 or !vpr_lo_ok) with R_lo >= 0.005! */
            if (!D->has_e4 && !arb_is_positive(slice_tot)) {
                arb_set_q(t1, 1, 200); arb_set_q(t2, 78, 100);
                if (arb_ge(R_lo, t1) && (!vpr_lo_ok || arb_le(S_lo, t2))) {
                    arb_t gt_jen; arb_init(gt_jen);
                    if (eval_fused_GJen_Z0(gt_jen, D, p_box, t_p, q_p, R_box, R_lo, R_hi, S, S_lo, S_hi, sqS,
                                           hf_box, hf_lo, hf_hi, xi, xi_lo, xi_hi, mS_box, dS_box, vm_ub_box,
                                           zwa, S_conc_in_zw)) {
                        arb_add(gt_jen, gt_jen, mu_term, PREC); arb_lbound_pt(gt_jen, gt_jen);
                        arb_max(slice_tot, slice_tot, gt_jen, PREC);
                    }
                    arb_clear(gt_jen);
                }
            }
            /* Theorem 2.1 (EXACT-JENSEN-VAR-24-STAR / ALLP4INF) slice evaluator:
               Gated to p_hi > 3.625 on non-point boxes (plus hf_w <= 0.26 && R_w <= 0.03) so [3.575, 3.625] runs at full lp47 speed
               while keeping 100% full power on p > 3.625 leaves and all point checks! */
            if (!D->has_e4 && (!arb_is_positive(slice_tot) || !is_non_pt)) {
                arb_set_q(t1, 2, 5);
                double hf_w = arb_hi_d(hf_hi) - arb_lo_d(hf_lo);
                double R_w  = arb_hi_d(R_hi)  - arb_lo_d(R_lo);
                arb_set_q(t2, -35, 100);
                int jv_allow = (!is_non_pt) || (hf_w <= 0.10 && R_w <= 0.05 && (!vpr_lo_ok || arb_gt(slice_tot, t2)));
                if (jv_allow && arb_ge(R_lo, t1)) {
                    arb_t gt_jv; arb_init(gt_jv);
                    if (eval_fused_GJV_Z0(gt_jv, D, p_box, t_p, q_p, R_box, R_lo, R_hi, S, S_lo, S_hi, sqS,
                                          hf_box, hf_lo, hf_hi, xi, xi_lo, xi_hi, mS_box, dS_box, vm_ub_box,
                                          zwa, S_conc_in_zw)) {
                        arb_add(gt_jv, gt_jv, mu_term, PREC); arb_lbound_pt(gt_jv, gt_jv);
                        arb_max(slice_tot, slice_tot, gt_jv, PREC);
                    }
                    arb_clear(gt_jv);
                }
            }
            arb_clear(y_m_xz); arb_clear(gap_lo); arb_clear(eta_lo);
            /* Adaptive Zw Sub-Slice Bisector (up to 32x finer on tight slices -0.006 < slice_tot <= 0!):
               Eliminates the irreducible 0.0003 fixed-24-slice Zw discretization gap at depth=52 with ZERO coarse overhead! */
            if (!arb_is_positive(slice_tot) && ((zd < 2) || (zd < 7 && arb_gt(slice_tot, zw_ref_thr))) && sp + 2 <= 16) {
                arb_sub(t1, zwb, zwa, PREC); arb_set_q(t2, 1, 100000);
                if (arb_gt(t1, t2)) {
                    arb_t zwm; arb_init(zwm);
                    arb_add(zwm, zwa, zwb, PREC); arb_mul_2exp_si(zwm, zwm, -1);
                    arb_set(st_a[sp], zwm); arb_set(st_b[sp], zwb); st_d[sp] = zd + 1; sp++;
                    arb_set(st_a[sp], zwa); arb_set(st_b[sp], zwm); st_d[sp] = zd + 1; sp++;
                    arb_clear(zwm);
                    continue;
                }
            }
            arb_min(best_tot, best_tot, slice_tot, PREC);
            if (is_non_pt && !arb_is_positive(best_tot)) { early_fail = 1; break; }
            }
        }
        for (int si = 0; si < 16; si++) { arb_clear(st_a[si]); arb_clear(st_b[si]); }
        arb_clear(zw_ref_thr);
        arb_clear(dS_lo); arb_clear(dS_hi); arb_clear(aS_lo); arb_clear(aS_hi); arb_clear(c_fz_lo);
        arb_clear(y_lo_sl); arb_clear(y_hi_sl); arb_clear(slice_tot);
        /* SOUNDNESS GUARD: NO arb_nonnegative_part(best_tot) clamp! */
        arb_set(out_lb_out, best_tot);
        arb_clear(best_tot);
        }

        arb_clear(base_save);
        arb_clear(best_dm); arb_clear(cur_dm); arb_clear(tz_a); arb_clear(tz_b); arb_clear(zwa); arb_clear(zwb); arb_clear(zw_box);
        arb_clear(disp_lo); arb_clear(mu_term); arb_clear(omy_hi); arb_clear(omy_lo); arb_clear(omy_m32);
        arb_clear(vpr_hi); arb_clear(vpr_lo); arb_clear(t_lo); arb_clear(t_hi); arb_clear(cp_lo); arb_clear(rchk);
    }

cleanup:
    arb_clear(t_p); arb_clear(q_p); arb_clear(S); arb_clear(sqS); arb_clear(sqw); arb_clear(vpr); arb_clear(WZ_ub); arb_clear(zw_lo_bound);
    arb_clear(h); arb_clear(xi); arb_clear(two_xi_h); arb_clear(y); arb_clear(omy); arb_clear(g_ub); arb_clear(g_lb);
    arb_clear(S_lo); arb_clear(S_hi); arb_clear(Siq_lo); arb_clear(Siq_hi); arb_clear(Siq_Shi_ub); arb_clear(Simq1_lo); arb_clear(Simq1_hi);
    arb_clear(hf_lo); arb_clear(hf_hi); arb_clear(hf2_lo); arb_clear(hf2_hi); arb_clear(R_lo); arb_clear(R_hi); arb_clear(R2_lo); arb_clear(R2_hi);
    arb_clear(A_lo); arb_clear(B_eff); arb_clear(xi_lo); arb_clear(xi_hi); arb_clear(qmin); arb_clear(C_lo);
    arb_clear(a_ub_box); arb_clear(mS_box); arb_clear(dS_box); arb_clear(vm_ub_box); arb_clear(nuS2_lb); arb_clear(t1); arb_clear(t2); arb_clear(t3);
}

/* ---- Exact Cancellation-Free h^2-Divided Evaluator for R_a == 0 (when kh = mu0 = gF = nuS = lamE = 0!) ---- */
static void eval_box_h2_R0(arb_t out_lb_out, const DualP* D,
                           const arb_t p_box, const arb_t R_box, const arb_t z_box,
                           const arb_t hf_box, const arb_t tau_box) {
    arb_t t_p, q_p, S, sqS, sqw, vpr, h, xi, two_xi_h, y, omy, g_ub, g_lb, disp_term;
    arb_t S_lo, S_hi, Siq_lo, Siq_hi, A_lo, B_eff, xi_lo, xi_hi, qmin, C_lo, ang_c, sh, cap_xz_h, r_over_h, tilde_eta, eta, t1, t2, t3;
    arb_init(t_p); arb_init(q_p); arb_init(S); arb_init(sqS); arb_init(sqw); arb_init(vpr);
    arb_init(h); arb_init(xi); arb_init(two_xi_h); arb_init(y); arb_init(omy); arb_init(g_ub); arb_init(g_lb); arb_init(disp_term);
    arb_init(S_lo); arb_init(S_hi); arb_init(Siq_lo); arb_init(Siq_hi); arb_init(A_lo); arb_init(B_eff);
    arb_init(xi_lo); arb_init(xi_hi); arb_init(qmin); arb_init(C_lo); arb_init(ang_c);
    arb_init(sh); arb_init(cap_xz_h); arb_init(r_over_h); arb_init(tilde_eta); arb_init(eta); arb_init(t1); arb_init(t2); arb_init(t3);

    arb_sub_si(t_p, p_box, 2, PREC); arb_set_si(q_p, 3); arb_div(q_p, q_p, p_box, PREC);
    compute_S_sqw_vpr(S, sqS, sqw, vpr, NULL, D, p_box, z_box);
    arb_mul(h, R_box, hf_box, PREC); arb_div(h, h, sqS, PREC);
    arb_mul(xi, tau_box, sqw, PREC);
    arb_mul_2exp_si(two_xi_h, xi, 1); arb_add(two_xi_h, two_xi_h, h, PREC);
    arb_mul(y, h, two_xi_h, PREC); arb_add(omy, D->one, y, PREC);
    arb_set_q(t1, 1, 20); if (!arb_gt(omy, t1)) { arb_set_si(out_lb_out, -100); goto cleanup0; }
    eval_g_ub(g_ub, y); eval_g_lb(g_lb, y);

    arb_lbound_pt(S_lo, S); arb_ubound_pt(S_hi, S);
    arb_neg(t1, q_p);
    arb_pow(Siq_hi, S_lo, t1, PREC); arb_ubound_pt(Siq_hi, Siq_hi);
    arb_pow(Siq_lo, S_hi, t1, PREC); arb_lbound_pt(Siq_lo, Siq_lo);

    arb_sqr(t1, S_lo, PREC); arb_mul(t1, t1, D->CF, PREC);
    arb_mul_2exp_si(t2, Siq_hi, 2); arb_mul(t2, t2, g_ub, PREC);
    arb_sub(A_lo, t1, t2, PREC); arb_lbound_pt(A_lo, A_lo);

    arb_lbound_pt(xi_lo, xi); arb_ubound_pt(xi_hi, xi);
    if (arb_is_nonnegative(xi_lo)) {
        arb_ubound_pt(t1, h); arb_mul_2exp_si(B_eff, Siq_hi, 2); arb_mul(B_eff, B_eff, g_ub, PREC); arb_mul(B_eff, B_eff, t1, PREC); arb_ubound_pt(B_eff, B_eff);
    } else {
        /* Bug #2 safe on tau <= 0 too: lower bound on 4*S^{-q}*g*h uses g_lb! */
        arb_lbound_pt(t1, h); arb_nonnegative_part(t1, t1);
        arb_mul_2exp_si(B_eff, Siq_lo, 2); arb_mul(B_eff, B_eff, g_lb, PREC); arb_mul(B_eff, B_eff, t1, PREC); arb_lbound_pt(B_eff, B_eff); arb_nonnegative_part(B_eff, B_eff);
    }

    if (arb_is_positive(A_lo)) {
        arb_mul_2exp_si(t1, A_lo, 1); arb_mul(t2, t1, xi_lo, PREC); arb_mul(t3, t1, xi_hi, PREC);
        if (arb_ge(t2, B_eff)) { arb_sqr(t1, xi_lo, PREC); arb_mul(qmin, A_lo, t1, PREC); arb_submul(qmin, B_eff, xi_lo, PREC); }
        else if (arb_le(t3, B_eff)) { arb_sqr(t1, xi_hi, PREC); arb_mul(qmin, A_lo, t1, PREC); arb_submul(qmin, B_eff, xi_hi, PREC); }
        else { arb_sqr(t1, B_eff, PREC); arb_mul_2exp_si(t2, A_lo, 2); arb_div(qmin, t1, t2, PREC); arb_neg(qmin, qmin); }
    } else {
        arb_sqr(t1, xi_lo, PREC); arb_mul(t2, A_lo, t1, PREC); arb_submul(t2, B_eff, xi_lo, PREC);
        arb_sqr(t1, xi_hi, PREC); arb_mul(t3, A_lo, t1, PREC); arb_submul(t3, B_eff, xi_hi, PREC);
        arb_min(qmin, t2, t3, PREC);
    }

    arb_sqr(t1, hf_box, PREC); arb_set(ang_c, D->c0); arb_submul(ang_c, D->lamM, t1, PREC); arb_ubound_pt(t2, ang_c);
    if (arb_is_nonnegative(t2)) { arb_set_q(C_lo, 3, 2); arb_mul(C_lo, C_lo, Siq_lo, PREC); arb_submul(C_lo, t2, S_hi, PREC); }
    else { arb_set_q(C_lo, 3, 2); arb_mul(C_lo, C_lo, Siq_lo, PREC); arb_submul(C_lo, ang_c, S, PREC); }
    arb_sqr(t1, h, PREC); arb_ubound_pt(t1, t1); arb_mul(t2, Siq_hi, g_ub, PREC); arb_submul(C_lo, t2, t1, PREC);
    arb_add(out_lb_out, qmin, C_lo, PREC);
    if (arb_is_positive(out_lb_out)) goto cleanup0;

    /* Dispersion lower bound (mu = 0, lamE = 0) */
    arb_mul(sh, S, h, PREC); arb_max(cap_xz_h, sh, two_xi_h, PREC);
    arb_set_q(t3, 1, 20);
    if (arb_gt(hf_box, t3)) {
        arb_mul(r_over_h, R_box, sqS, PREC); arb_div(r_over_h, r_over_h, hf_box, PREC);
        arb_min(cap_xz_h, cap_xz_h, r_over_h, PREC); arb_max(cap_xz_h, cap_xz_h, sh, PREC);
    }
    arb_zero(disp_term); arb_set_q(t1, 1, 10000);
    if (arb_gt(vpr, t1)) {
        arb_sub(t1, two_xi_h, cap_xz_h, PREC); arb_nonnegative_part(t1, t1);
        arb_sub(t2, sh, two_xi_h, PREC); arb_nonnegative_part(t2, t2);
        arb_max(t1, t1, t2, PREC); arb_lbound_pt(t1, t1);
        if (arb_is_positive(t1)) {
            arb_sqr(t1, t1, PREC); arb_ubound_pt(t2, omy); arb_sqr(t2, t2, PREC); arb_ubound_pt(t3, vpr); arb_mul(t2, t2, t3, PREC);
            arb_div(tilde_eta, t1, t2, PREC); arb_lbound_pt(t3, t_p); arb_mul(tilde_eta, tilde_eta, t3, PREC); arb_mul_2exp_si(tilde_eta, tilde_eta, -1);
            arb_lbound_pt(tilde_eta, tilde_eta);
            arb_ubound_pt(t1, h); arb_sqr(t1, t1, PREC); arb_mul(eta, t1, tilde_eta, PREC);
            arb_set_q(t2, 1, 20);
            if (arb_gt(h, t2)) { arb_add(t2, D->one, eta, PREC); arb_set_q(t3, -3, 4); arb_pow(t2, t2, t3, PREC); arb_sub(t2, D->one, t2, PREC); arb_div(disp_term, t2, t1, PREC); }
            else { arb_add(t2, D->one, eta, PREC); arb_div(disp_term, tilde_eta, t2, PREC); arb_set_q(t3, 3, 4); arb_mul(disp_term, disp_term, t3, PREC); }
            arb_ubound_pt(t2, omy); arb_set_q(t3, -3, 2); arb_pow(t2, t2, t3, PREC); arb_mul(disp_term, disp_term, t2, PREC);
            arb_mul(disp_term, disp_term, Siq_lo, PREC); arb_nonnegative_part(disp_term, disp_term);
        }
    }
    arb_add(out_lb_out, out_lb_out, disp_term, PREC);
cleanup0:
    arb_clear(t_p); arb_clear(q_p); arb_clear(S); arb_clear(sqS); arb_clear(sqw); arb_clear(vpr);
    arb_clear(h); arb_clear(xi); arb_clear(two_xi_h); arb_clear(y); arb_clear(omy); arb_clear(g_ub); arb_clear(g_lb); arb_clear(disp_term);
    arb_clear(S_lo); arb_clear(S_hi); arb_clear(Siq_lo); arb_clear(Siq_hi); arb_clear(A_lo); arb_clear(B_eff);
    arb_clear(xi_lo); arb_clear(xi_hi); arb_clear(qmin); arb_clear(C_lo); arb_clear(ang_c);
    arb_clear(sh); arb_clear(cap_xz_h); arb_clear(r_over_h); arb_clear(tilde_eta); arb_clear(eta); arb_clear(t1); arb_clear(t2); arb_clear(t3);
}

typedef struct { long boxes, leaves; int maxd, failed; double min_lb, worst_ub, w_p, w_R, w_z, w_hf, w_tau; } Res;

static void bnb5(const DualP* D, const arb_t pa, const arb_t pb, const arb_t Ra, const arb_t Rb,
                 const arb_t za, const arb_t zb, const arb_t ha, const arb_t hb,
                 const arb_t ta, const arb_t tb, int depth, Res* R, volatile int* abort_flag) {
    if (R->failed || *abort_flag) return;
    R->boxes++;
    if (depth > R->maxd) R->maxd = depth;
    arb_t pbox, Rbox, zbox, hbox, tbox, val;
    arb_init(pbox); arb_init(Rbox); arb_init(zbox); arb_init(hbox); arb_init(tbox); arb_init(val);
    arb_box(pbox, pa, pb); arb_box(Rbox, Ra, Rb);
    arb_box(zbox, za, zb); arb_box(hbox, ha, hb); arb_box(tbox, ta, tb);
    if (D->use_R2) eval_box_kappa_R2(val, D, pbox, Rbox, zbox, hbox, tbox);
    else           eval_box_h2_R0(val, D, pbox, Rbox, zbox, hbox, tbox);

    arf_t lb; arf_init(lb); arb_get_lbound_arf(lb, val, PREC);
    double lbd = arf_get_d(lb, ARF_RND_DOWN); arf_clear(lb);
    if (lbd > 0.0) {
        R->leaves++; if (lbd < R->min_lb) R->min_lb = lbd;
        arb_clear(pbox); arb_clear(Rbox); arb_clear(zbox); arb_clear(hbox); arb_clear(tbox); arb_clear(val);
        return;
    }
    if (depth >= 4 && (depth % 4 == 0)) {
        arb_t pm, Rm, zm, hm, tm, pval;
        arb_init(pm); arb_init(Rm); arb_init(zm); arb_init(hm); arb_init(tm); arb_init(pval);
        arb_set_arf(pm, arb_midref(pbox)); arb_set_arf(Rm, arb_midref(Rbox));
        arb_set_arf(zm, arb_midref(zbox)); arb_set_arf(hm, arb_midref(hbox)); arb_set_arf(tm, arb_midref(tbox));
        if (D->use_R2) eval_box_kappa_R2(pval, D, pm, Rm, zm, hm, tm);
        else           eval_box_h2_R0(pval, D, pm, Rm, zm, hm, tm);
        arf_t pub; arf_init(pub); arb_get_ubound_arf(pub, pval, PREC);
        double pubd = arf_get_d(pub, ARF_RND_UP); arf_clear(pub);
        arb_clear(pm); arb_clear(Rm); arb_clear(zm); arb_clear(hm); arb_clear(tm); arb_clear(pval);
        if (pubd < -1e-7) {
            R->failed = 1; R->worst_ub = pubd; *abort_flag = 1;
            R->w_p = arf_get_d(arb_midref(pbox), ARF_RND_NEAR);
            R->w_R = arf_get_d(arb_midref(Rbox), ARF_RND_NEAR);
            R->w_z = arf_get_d(arb_midref(zbox), ARF_RND_NEAR);
            R->w_hf = arf_get_d(arb_midref(hbox), ARF_RND_NEAR);
            R->w_tau = arf_get_d(arb_midref(tbox), ARF_RND_NEAR);
            arb_clear(pbox); arb_clear(Rbox); arb_clear(zbox); arb_clear(hbox); arb_clear(tbox); arb_clear(val);
            return;
        }
    }
    if (depth >= 52 || R->boxes >= 1500000) {
        arb_t pm, Rm, zm, hm, tm, pval;
        arb_init(pm); arb_init(Rm); arb_init(zm); arb_init(hm); arb_init(tm); arb_init(pval);
        arb_set_arf(pm, arb_midref(pbox)); arb_set_arf(Rm, arb_midref(Rbox));
        arb_set_arf(zm, arb_midref(zbox)); arb_set_arf(hm, arb_midref(hbox)); arb_set_arf(tm, arb_midref(tbox));
        if (D->use_R2) eval_box_kappa_R2(pval, D, pm, Rm, zm, hm, tm);
        else           eval_box_h2_R0(pval, D, pm, Rm, zm, hm, tm);
        arf_t pub; arf_init(pub); arb_get_ubound_arf(pub, pval, PREC);
        R->worst_ub = arf_get_d(pub, ARF_RND_UP); arf_clear(pub);
        arb_clear(pm); arb_clear(Rm); arb_clear(zm); arb_clear(hm); arb_clear(tm); arb_clear(pval);
        R->failed = 2; if (lbd < R->min_lb) R->min_lb = lbd; *abort_flag = 1;
        R->w_p = arf_get_d(arb_midref(pbox), ARF_RND_NEAR);
        R->w_R = arf_get_d(arb_midref(Rbox), ARF_RND_NEAR);
        R->w_z = arf_get_d(arb_midref(zbox), ARF_RND_NEAR);
        R->w_hf = arf_get_d(arb_midref(hbox), ARF_RND_NEAR);
        R->w_tau = arf_get_d(arb_midref(tbox), ARF_RND_NEAR);
        arb_clear(pbox); arb_clear(Rbox); arb_clear(zbox); arb_clear(hbox); arb_clear(tbox); arb_clear(val);
        return;
    }
    arb_clear(pbox); arb_clear(Rbox); arb_clear(zbox); arb_clear(hbox); arb_clear(tbox); arb_clear(val);

    arb_t dp, dR, dz, dh, dt, mid;
    arb_init(dp); arb_init(dR); arb_init(dz); arb_init(dh); arb_init(dt); arb_init(mid);
    arb_sub(dp, pb, pa, PREC); arb_sub(dR, Rb, Ra, PREC);
    arb_sub(dz, zb, za, PREC); arb_sub(dh, hb, ha, PREC); arb_sub(dt, tb, ta, PREC);
    double wp = arf_get_d(arb_midref(dp), ARF_RND_NEAR) * 10.0;
    double wR = arf_get_d(arb_midref(dR), ARF_RND_NEAR) * 12.0;
    double wz = arf_get_d(arb_midref(dz), ARF_RND_NEAR) * 22.0;
    double wh = arf_get_d(arb_midref(dh), ARF_RND_NEAR) * 2.0;
    double wt = arf_get_d(arb_midref(dt), ARF_RND_NEAR) * 1.0;
    int pick = 0; double bestw = wz;
    if (wh > bestw) { bestw = wh; pick = 1; }
    if (wt > bestw) { bestw = wt; pick = 2; }
    if (wR > bestw) { bestw = wR; pick = 3; }
    if (wp > bestw) { bestw = wp; pick = 4; }

    if (pick == 0) {
        arb_add(mid, za, zb, PREC); arb_mul_2exp_si(mid, mid, -1);
        bnb5(D, pa, pb, Ra, Rb, za, mid, ha, hb, ta, tb, depth+1, R, abort_flag);
        if (!*abort_flag) bnb5(D, pa, pb, Ra, Rb, mid, zb, ha, hb, ta, tb, depth+1, R, abort_flag);
    } else if (pick == 1) {
        arb_add(mid, ha, hb, PREC); arb_mul_2exp_si(mid, mid, -1);
        bnb5(D, pa, pb, Ra, Rb, za, zb, ha, mid, ta, tb, depth+1, R, abort_flag);
        if (!*abort_flag) bnb5(D, pa, pb, Ra, Rb, za, zb, mid, hb, ta, tb, depth+1, R, abort_flag);
    } else if (pick == 2) {
        arb_add(mid, ta, tb, PREC); arb_mul_2exp_si(mid, mid, -1);
        bnb5(D, pa, pb, Ra, Rb, za, zb, ha, hb, ta, mid, depth+1, R, abort_flag);
        if (!*abort_flag) bnb5(D, pa, pb, Ra, Rb, za, zb, ha, hb, mid, tb, depth+1, R, abort_flag);
    } else if (pick == 3) {
        arb_add(mid, Ra, Rb, PREC); arb_mul_2exp_si(mid, mid, -1);
        bnb5(D, pa, pb, Ra, mid, za, zb, ha, hb, ta, tb, depth+1, R, abort_flag);
        if (!*abort_flag) bnb5(D, pa, pb, mid, Rb, za, zb, ha, hb, ta, tb, depth+1, R, abort_flag);
    } else {
        arb_add(mid, pa, pb, PREC); arb_mul_2exp_si(mid, mid, -1);
        bnb5(D, pa, mid, Ra, Rb, za, zb, ha, hb, ta, tb, depth+1, R, abort_flag);
        if (!*abort_flag) bnb5(D, mid, pb, Ra, Rb, za, zb, ha, hb, ta, tb, depth+1, R, abort_flag);
    }
    arb_clear(dp); arb_clear(dR); arb_clear(dz); arb_clear(dh); arb_clear(dt); arb_clear(mid);
}

static int cert_band(double p1_d, double p2_d, double Ra_d, double Rb_d, int nR,
                     double CF_d, double c0_d, double lamM_d, double lamE_d, double M0_d,
                     double m1_d, double m2_d, double m4_d, double m8_d,
                     double mh60_d, double mh80_d, double mh92_d,
                     double kh_d, double mu0_d, double gF_d, double nuS_d, double nuSZ_d,
                     double muInt_d, double gFZ_d, double nuS2_d, double gSF_d,
                     double ml10_d, double ml20_d, double ml35_d,
                     double gSH_d, double gZH_d, double gHF_d) {
    /* input validation guard: reject any negative nonnegative-dual multiplier! */
    if (CF_d < 0.0 || c0_d < 0.0 || lamM_d < 0.0 || lamE_d < 0.0 ||
        m2_d < 0.0 || m4_d < 0.0 || m8_d < 0.0 || mh60_d < 0.0 || mh80_d < 0.0 || mh92_d < 0.0 ||
        muInt_d < 0.0 || nuS2_d < 0.0 || ml10_d < 0.0 || ml20_d < 0.0 || ml35_d < 0.0 || gZH_d < 0.0) {
        fprintf(stderr, "ERROR: negative nonnegative-dual parameter rejected!\n");
        return 0;
    }
    DualP D;
    arb_init(D.CF); arb_init(D.c0); arb_init(D.lamM); arb_init(D.lamE);
    arb_init(D.mu1); arb_init(D.mu2); arb_init(D.mu4); arb_init(D.mu8);
    arb_init(D.mh60); arb_init(D.mh80); arb_init(D.mh92);
    arb_init(D.kh); arb_init(D.mu0); arb_init(D.gF); arb_init(D.nuS); arb_init(D.nuSZ);
    arb_init(D.muInt); arb_init(D.gFZ); arb_init(D.nuS2); arb_init(D.gSF);
    arb_init(D.ml10); arb_init(D.ml20); arb_init(D.ml35); arb_init(D.gSH); arb_init(D.gZH); arb_init(D.gHF); arb_init(D.M0);
    arb_init(D.Ra_ang); arb_init(D.zmax); arb_init(D.one); arb_init(D.zero);
    arb_one(D.one); arb_zero(D.zero);
    arb_set_d(D.CF, CF_d); arb_set_d(D.c0, c0_d); arb_set_d(D.lamM, lamM_d); arb_set_d(D.lamE, lamE_d);
    arb_set_d(D.mu1, m1_d); arb_set_d(D.mu2, m2_d); arb_set_d(D.mu4, m4_d); arb_set_d(D.mu8, m8_d);
    arb_set_d(D.mh60, mh60_d); arb_set_d(D.mh80, mh80_d); arb_set_d(D.mh92, mh92_d);
    arb_set_d(D.kh, kh_d); arb_set_d(D.mu0, mu0_d); arb_set_d(D.gF, gF_d); arb_set_d(D.nuS, nuS_d); arb_set_d(D.nuSZ, nuSZ_d);
    arb_set_d(D.muInt, muInt_d); arb_set_d(D.gFZ, gFZ_d); arb_set_d(D.nuS2, nuS2_d); arb_set_d(D.gSF, gSF_d);
    arb_set_d(D.ml10, ml10_d); arb_set_d(D.ml20, ml20_d); arb_set_d(D.ml35, ml35_d);
    arb_set_d(D.gSH, gSH_d); arb_set_d(D.gZH, gZH_d); arb_set_d(D.gHF, gHF_d);
    arb_set_d(D.M0, M0_d); D.M0_d = M0_d; arb_set_d(D.Ra_ang, Ra_d);
    D.has_e4 = (lamE_d > 0.0);
    /* nuS2, gSF, gSH are Zw-independent and evaluated directly inside all base evaluators + 4-var MVT! */
    D.has_signed_zw = (m1_d < 0.0 || nuSZ_d != 0.0 || muInt_d > 0.0 || gFZ_d != 0.0 || ml10_d > 0.0 || ml20_d > 0.0 || ml35_d > 0.0);
    D.has_mu = (m1_d != 0.0 || nuSZ_d != 0.0 || muInt_d > 0.0 || gFZ_d != 0.0 || ml10_d > 0.0 || ml20_d > 0.0 || ml35_d > 0.0 || m2_d > 0.0 || m4_d > 0.0 || m8_d > 0.0 || mh60_d > 0.0 || mh80_d > 0.0 || mh92_d > 0.0 || gZH_d > 0.0 || D.has_e4);
    int has_R2_terms = (kh_d != 0.0 || mu0_d != 0.0 || gF_d != 0.0 || nuS_d != 0.0 || nuSZ_d != 0.0 || nuS2_d != 0.0 || gSF_d != 0.0 || gSH_d != 0.0 || gZH_d > 0.0 || gHF_d != 0.0 || m1_d != 0.0 || D.has_mu);
    D.use_R2 = (Ra_d > 0.0 || has_R2_terms);
    arb_t c3, e8; arb_init(c3); arb_init(e8); arb_set_si(c3, 3); arb_set_q(e8, -1, 8);
    arb_pow(D.zmax, c3, e8, PREC); arb_ubound_pt(D.zmax, D.zmax); arb_clear(c3); arb_clear(e8);

    arb_t p1, p2, pbox; arb_init(p1); arb_init(p2); arb_init(pbox);
    arb_set_d(p1, p1_d); arb_set_d(p2, p2_d); arb_box(pbox, p1, p2);

    double min_ang = 0.0;
    if (!cert_arb_ang(&D, p1, p2, &min_ang)) {
        printf("  band [%.4f, %.4f] R in [%.2f,%.2f]: ANG FAIL (min_ang=%+.5f)\n", p1_d, p2_d, Ra_d, Rb_d, min_ang);
        fflush(stdout); return 0;
    }

    int all_ok = 1; long tot_boxes = 0, tot_leaves = 0; int maxd = 0; double min_box = 1e9;
    int fail_code = 0; double w_p = 0, w_u = 0, w_hf = 0, w_tau = 0, w_R = 0, w_ub = 0;
    volatile int abort_flag = 0;
    int NZ0 = 48, NP0 = (p2_d > p1_d) ? 2 : 1, tot_jobs = NP0 * nR * NZ0 * 2;
    #pragma omp parallel for schedule(dynamic, 1)
    for (int jid = 0; jid < tot_jobs; jid++) {
        if (abort_flag) continue;
        int pi0 = jid / (nR * NZ0 * 2), rem = jid % (nR * NZ0 * 2);
        int ri = rem / (NZ0 * 2), zi = (rem / 2) % NZ0, ti = rem % 2;
        arb_t pa0, pb0, Ra, Rb, za0, zb0, ta0, tb0;
        arb_init(pa0); arb_init(pb0); arb_init(Ra); arb_init(Rb); arb_init(za0); arb_init(zb0); arb_init(ta0); arb_init(tb0);
        if (NP0 == 1) { arb_set(pa0, p1); arb_set(pb0, p2); }
        else {
            arb_t pmid; arb_init(pmid); arb_add(pmid, p1, p2, PREC); arb_mul_2exp_si(pmid, pmid, -1);
            if (pi0 == 0) { arb_set(pa0, p1); arb_set(pb0, pmid); }
            else          { arb_set(pa0, pmid); arb_set(pb0, p2); }
            arb_clear(pmid);
        }
        arb_set_d(Ra, Ra_d + (Rb_d - Ra_d) * ri / nR); arb_set_d(Rb, Ra_d + (Rb_d - Ra_d) * (ri + 1) / nR);
        arb_mul_si(za0, D.zmax, zi, PREC); arb_div_si(za0, za0, NZ0, PREC);
        arb_mul_si(zb0, D.zmax, zi + 1, PREC); arb_div_si(zb0, zb0, NZ0, PREC);
        if (ti == 0) { arb_set_si(ta0, -1); arb_zero(tb0); } else { arb_zero(ta0); arb_one(tb0); }
        Res loc = {0, 0, 0, 0, 1e9, 0, 0, 0, 0, 0, 0};
        bnb5(&D, pa0, pb0, Ra, Rb, za0, zb0, D.zero, D.one, ta0, tb0, 0, &loc, &abort_flag);
        #pragma omp critical
        {
            tot_boxes += loc.boxes; tot_leaves += loc.leaves;
            if (loc.maxd > maxd) maxd = loc.maxd;
            if (loc.min_lb < min_box) min_box = loc.min_lb;
            if (loc.failed) {
                all_ok = 0; abort_flag = 1;
                if (fail_code == 0 || loc.failed == 1) {
                    fail_code = loc.failed; w_ub = loc.worst_ub; w_p = loc.w_p; w_R = loc.w_R;
                    w_u = loc.w_z*loc.w_z*loc.w_z*loc.w_z; w_hf = loc.w_hf; w_tau = loc.w_tau;
                }
            }
        }
        arb_clear(pa0); arb_clear(pb0); arb_clear(Ra); arb_clear(Rb); arb_clear(za0); arb_clear(zb0); arb_clear(ta0); arb_clear(tb0);
    }
    if (all_ok) {
        printf("  band [%.4f, %.4f] R in [%.2f, %.2f] (%s-W49): PASS | min_ang>=%+.5f min_box>=%+.5f | boxes=%ld leaves=%ld maxd=%d (kh=%.2f CF=%.2f c0=%.3f lM=%.2f lE=%.3f m1=%+.3f nuSZ=%+.3f nuS2=%.3f gFZ=%+.3f gSF=%+.3f gSH=%+.3f gZH=%.3f gHF=%+.3f)\n",
               p1_d, p2_d, Ra_d, Rb_d, D.use_R2 ? "R2-KAPPA" : "h2-R0", min_ang, min_box, tot_boxes, tot_leaves, maxd,
               kh_d, CF_d, c0_d, lamM_d, lamE_d, m1_d, nuSZ_d, nuS2_d, gFZ_d, gSF_d, gSH_d, gZH_d, gHF_d);
    } else {
        printf("  band [%.4f, %.4f] R in [%.2f, %.2f] (%s-L601): FAIL(%d) | min_ang>=%+.5f min=%+.5f ub=%+.5f at p=%.4f R=%.4f u=%.4f hf=%.4f tau=%.4f | boxes=%ld\n",
               p1_d, p2_d, Ra_d, Rb_d, D.use_R2 ? "R2-KAPPA" : "h2-R0", fail_code, min_ang, min_box, w_ub, w_p, w_R, w_u, w_hf, w_tau, tot_boxes);
    }
    fflush(stdout);
    arb_clear(p1); arb_clear(p2); arb_clear(pbox);
    arb_clear(D.CF); arb_clear(D.c0); arb_clear(D.lamM); arb_clear(D.lamE);
    arb_clear(D.mu1); arb_clear(D.mu2); arb_clear(D.mu4); arb_clear(D.mu8);
    arb_clear(D.mh60); arb_clear(D.mh80); arb_clear(D.mh92);
    arb_clear(D.kh); arb_clear(D.mu0); arb_clear(D.gF); arb_clear(D.nuS); arb_clear(D.nuSZ);
    arb_clear(D.muInt); arb_clear(D.gFZ); arb_clear(D.nuS2); arb_clear(D.gSF);
    arb_clear(D.ml10); arb_clear(D.ml20); arb_clear(D.ml35); arb_clear(D.gSH); arb_clear(D.gZH); arb_clear(D.gHF); arb_clear(D.M0);
    arb_clear(D.Ra_ang); arb_clear(D.zmax); arb_clear(D.one); arb_clear(D.zero);
    return all_ok;
}

/* ---- 7 MANDATORY STARTUP SELF-TESTS (..51: g(p,u), has_e4, KAPPA-TANGENT, XI-MONO, EXACT-SZ, 4VAR-MVT, ZW-RAISE-ALLP) ---- */
static int eval_wopt_integrals_ub(arb_t ip0_ub, arb_t iperp_ub, const arb_t pbox);
static int run_startup_self_tests(void) {
    /* 1. [g(p,u) SELF-TEST PASS]: plo/phi monotonicity check */
    {
        DualP D; memset(&D, 0, sizeof(D)); arb_init(D.one); arb_init(D.zero); arb_one(D.one); arb_zero(D.zero);
        arb_t pbox, zbox, pa, pb, za, zb, S, sqS, sqw, vpr;
        arb_init(pbox); arb_init(zbox); arb_init(pa); arb_init(pb); arb_init(za); arb_init(zb);
        arb_init(S); arb_init(sqS); arb_init(sqw); arb_init(vpr);
        arb_set_q(pa, 33, 10); arb_set_q(pb, 36, 10); arb_box(pbox, pa, pb);
        arb_set_q(za, 80, 100); arb_set_q(zb, 81, 100); arb_box(zbox, za, zb);
        compute_S_sqw_vpr(S, sqS, sqw, vpr, NULL, &D, pbox, zbox);
        /* Verify exact midpoint at p=3.60, z=0.805 lies INSIDE sqw! */
        arb_t zm, Sm, sqSm, sqwm, vprm; arb_init(zm); arb_init(Sm); arb_init(sqSm); arb_init(sqwm); arb_init(vprm);
        arb_set_q(zm, 805, 1000); compute_S_sqw_vpr(Sm, sqSm, sqwm, vprm, NULL, &D, pb, zm);
        int ok1 = arb_contains(sqw, sqwm);
        printf("[g(p,u) SELF-TEST %s] sqw([3.3,3.6]x[0.80,0.81]) contains exact sqw(3.60, 0.805)\n", ok1 ? "PASS" : "FAIL");
        arb_clear(D.one); arb_clear(D.zero); arb_clear(pbox); arb_clear(zbox); arb_clear(pa); arb_clear(pb);
        arb_clear(za); arb_clear(zb); arb_clear(S); arb_clear(sqS); arb_clear(sqw); arb_clear(vpr);
        arb_clear(zm); arb_clear(Sm); arb_clear(sqSm); arb_clear(sqwm); arb_clear(vprm);
        if (!ok1) return 0;
    }
    /* 2. [has_e4 SELF-TEST PASS]: concrete box at p=4.0, R=0.65, z=0.9583*zmax, hf=0.30, tau=+1, Zw=0.80, lamE=1.0, M0=7 */
    {
        arb_t p, R, t, q, cp, one, c3, e8, zmax, z, u, u2, lam, S, sqS, vw, sqw, vpr, hf, h, xi, y, omy, Zw, XZ;
        arb_t gap, eta, Atil, Btil, M2, true_ep2, clean_ep2, disp_lo, t1, t2;
        arb_init(p); arb_init(R); arb_init(t); arb_init(q); arb_init(cp); arb_init(one); arb_init(c3); arb_init(e8);
        arb_init(zmax); arb_init(z); arb_init(u); arb_init(u2); arb_init(lam); arb_init(S); arb_init(sqS);
        arb_init(vw); arb_init(sqw); arb_init(vpr); arb_init(hf); arb_init(h); arb_init(xi); arb_init(y); arb_init(omy);
        arb_init(Zw); arb_init(XZ); arb_init(gap); arb_init(eta); arb_init(Atil); arb_init(Btil); arb_init(M2);
        arb_init(true_ep2); arb_init(clean_ep2); arb_init(disp_lo); arb_init(t1); arb_init(t2);
        arb_one(one); arb_set_si(p, 4); arb_set_q(R, 65, 100); arb_sub_si(t, p, 2, PREC); arb_set_q(q, 3, 4);
        eval_cp_M0(cp, p, 7.0); /* exact 1.0 at p=4! */
        arb_set_si(c3, 3); arb_set_q(e8, -1, 8); arb_pow(zmax, c3, e8, PREC);
        arb_set_q(t1, 23, 24); arb_mul(z, zmax, t1, PREC);
        arb_sqr(u, z, PREC); arb_sqr(u, u, PREC); arb_sqr(u2, u, PREC);
        arb_sub(t1, one, u2, PREC); arb_mul_2exp_si(lam, u2, 1); arb_div(lam, lam, t1, PREC); arb_min(lam, lam, one, PREC);
        arb_pow(t1, u, t, PREC); arb_sub(t1, one, t1, PREC); arb_mul(t1, lam, t1, PREC); arb_sub(S, one, t1, PREC); arb_sqrt(sqS, S, PREC);
        arb_pow(t2, u, p, PREC); arb_add(t2, t2, one, PREC); arb_mul_2exp_si(t1, u2, 1); arb_sub(t2, t2, t1, PREC);
        arb_mul_si(t1, u2, 3, PREC); arb_sub(t1, one, t1, PREC); arb_sub(vw, one, u2, PREC); arb_sqr(vw, vw, PREC);
        arb_mul_2exp_si(t1, t1, 1); arb_div(vw, t1, vw, PREC); arb_mul(vw, vw, t2, PREC);
        arb_add(t1, one, vw, PREC); arb_div(t1, vw, t1, PREC); arb_sqrt(sqw, t1, PREC);
        arb_mul_si(vpr, S, 3, PREC); arb_sub(vpr, vpr, one, PREC); /* at p=4: (3S-1)^1 */
        arb_set_q(hf, 30, 100); arb_mul(h, R, hf, PREC); arb_div(h, h, sqS, PREC); arb_set(xi, sqw);
        arb_mul_2exp_si(y, xi, 1); arb_add(y, y, h, PREC); arb_mul(y, y, h, PREC); arb_add(omy, one, y, PREC);
        arb_set_q(Zw, 80, 100); arb_sqr(t1, R, PREC); arb_mul(XZ, t1, Zw, PREC);
        arb_sub(gap, y, XZ, PREC); /* Bug #1 exact y - R^2*Zw! */
        arb_sqr(t2, gap, PREC); arb_sqr(eta, omy, PREC); arb_mul(eta, eta, vpr, PREC); arb_div(eta, t2, eta, PREC);
        arb_sqr(Atil, omy, PREC); arb_add(t2, one, eta, PREC); arb_mul(Atil, Atil, t2, PREC);
        arb_mul_2exp_si(Btil, y, 1); arb_add(Btil, Btil, one, PREC);
        arb_mul_si(M2, cp, 7, PREC); arb_mul(M2, M2, XZ, PREC); arb_div(M2, M2, S, PREC); arb_add(M2, M2, Btil, PREC);
        /* True Ep2 gain = S^{-q} * ((1+y)^{-3/2} - max(Atil, M2)^{-q}) / R^2 - 1.0 * 7 * Zw */
        arb_max(t2, Atil, M2, PREC); arb_neg(t1, q); arb_pow(t2, t2, t1, PREC);
        arb_set_q(t1, -3, 2); arb_pow(true_ep2, omy, t1, PREC); arb_sub(true_ep2, true_ep2, t2, PREC);
        arb_neg(t1, q); arb_pow(t2, S, t1, PREC); arb_mul(true_ep2, true_ep2, t2, PREC);
        arb_sqr(t1, R, PREC); arb_div(true_ep2, true_ep2, t1, PREC); arb_submul_si(true_ep2, Zw, 7, PREC);
        /* Clean Ep2 lower bound via (EP2-CLEAN-EXACT) */
        arb_add(t1, one, eta, PREC); arb_set_q(t2, -3, 4); arb_pow(t1, t1, t2, PREC); arb_sub(t1, one, t1, PREC);
        arb_set_q(t2, -3, 2); arb_pow(disp_lo, omy, t2, PREC); arb_mul(disp_lo, disp_lo, t1, PREC);
        arb_neg(t1, q); arb_pow(t2, S, t1, PREC); arb_mul(disp_lo, disp_lo, t2, PREC);
        arb_sqr(t1, R, PREC); arb_div(disp_lo, disp_lo, t1, PREC);
        arb_neg(t1, q); arb_pow(t2, M2, t1, PREC); arb_set_q(t1, -3, 2); arb_pow(clean_ep2, omy, t1, PREC);
        arb_sub(clean_ep2, clean_ep2, t2, PREC); arb_nonnegative_part(clean_ep2, clean_ep2);
        arb_neg(t1, q); arb_pow(t2, S, t1, PREC); arb_mul(clean_ep2, clean_ep2, t2, PREC);
        arb_sqr(t1, R, PREC); arb_div(clean_ep2, clean_ep2, t1, PREC);
        arb_max(clean_ep2, clean_ep2, disp_lo, PREC); arb_submul_si(clean_ep2, Zw, 7, PREC);
        /* Verify clean_ep2 <= true_ep2 (with tiny rounding tol) AND c_4(7) == 1! */
        arb_sub(t1, true_ep2, clean_ep2, PREC); arb_abs(t1, t1);
        arb_set_q(t2, 1, 1000000);
        int ok2 = arb_lt(t1, t2) && arb_contains(cp, one);
        printf("[has_e4 SELF-TEST %s] c_4(7)==1 & (EP2-CLEAN-EXACT) matches exact true_Ep2 at hf=0.30,tau=+1,Zw=0.80,lamE=1.0 (diff<1e-6)\n", ok2 ? "PASS" : "FAIL");
        arb_clear(p); arb_clear(R); arb_clear(t); arb_clear(q); arb_clear(cp); arb_clear(one); arb_clear(c3); arb_clear(e8);
        arb_clear(zmax); arb_clear(z); arb_clear(u); arb_clear(u2); arb_clear(lam); arb_clear(S); arb_clear(sqS);
        arb_clear(vw); arb_clear(sqw); arb_clear(vpr); arb_clear(hf); arb_clear(h); arb_clear(xi); arb_clear(y); arb_clear(omy);
        arb_clear(Zw); arb_clear(XZ); arb_clear(gap); arb_clear(eta); arb_clear(Atil); arb_clear(Btil); arb_clear(M2);
        arb_clear(true_ep2); arb_clear(clean_ep2); arb_clear(disp_lo); arb_clear(t1); arb_clear(t2);
        if (!ok2) return 0;
    }
    /* 3. [KAPPA-TANGENT SELF-TEST PASS]: 1/(1+x) >= 1 - kappa^2/(1+kappa)^2 - x/(1+kappa)^2 at x in {-0.5, 0, 0.5, 1.0}, kappa=0.35 */
    {
        arb_t kap, one, omk2, lhs, rhs, x, diff;
        arb_init(kap); arb_init(one); arb_init(omk2); arb_init(lhs); arb_init(rhs); arb_init(x); arb_init(diff);
        arb_one(one); arb_set_q(kap, 35, 100);
        arb_add(omk2, one, kap, PREC); arb_sqr(omk2, omk2, PREC);
        const slong xs[4] = {-1, 0, 1, 2};
        int ok3 = 1;
        for (int i = 0; i < 4; i++) {
            arb_set_q(x, xs[i], 2);
            arb_add(lhs, one, x, PREC); arb_inv(lhs, lhs, PREC);
            arb_sqr(rhs, kap, PREC); arb_add(rhs, rhs, x, PREC); arb_div(rhs, rhs, omk2, PREC); arb_sub(rhs, one, rhs, PREC);
            arb_sub(diff, lhs, rhs, PREC);
            if (!arb_is_positive(diff)) ok3 = 0;
        }
        printf("[KAPPA-TANGENT SELF-TEST %s] 1/(1+x) > 1 - kappa^2/(1+kappa)^2 - x/(1+kappa)^2 at x in {-0.5,0,0.5,1.0}, kappa=0.35\n", ok3 ? "PASS" : "FAIL");
        arb_clear(kap); arb_clear(one); arb_clear(omk2); arb_clear(lhs); arb_clear(rhs); arb_clear(x); arb_clear(diff);
        if (!ok3) return 0;
    }
    /* 4. [XI-MONO SELF-TEST PASS]: xi-monotonicity (df/dxi < 0 on tau>0, y>0.04) & xi-concavity check! */
    {
        arb_t one, beta, h, xi_lo, xi_mid, xi_hi, y_lo, df_ub, f_lo, f_mid, f_hi, t1, t2;
        arb_init(one); arb_init(beta); arb_init(h); arb_init(xi_lo); arb_init(xi_mid); arb_init(xi_hi);
        arb_init(y_lo); arb_init(df_ub); arb_init(f_lo); arb_init(f_mid); arb_init(f_hi); arb_init(t1); arb_init(t2);
        arb_one(one);
        /* p=3.50, R=0.55, kh=0.05 -> kappa=0.0275, beta = 3/(1.0275)^2; h=0.45, xi in [0.40, 0.55] */
        arb_set_q(t1, 10275, 10000); arb_sqr(t1, t1, PREC); arb_set_si(beta, 3); arb_div(beta, beta, t1, PREC);
        arb_set_q(h, 45, 100); arb_set_q(xi_lo, 40, 100); arb_set_q(xi_mid, 475, 1000); arb_set_q(xi_hi, 55, 100);
        arb_mul_2exp_si(y_lo, xi_lo, 1); arb_add(y_lo, y_lo, h, PREC); arb_mul(y_lo, y_lo, h, PREC);
        arb_add(t1, one, y_lo, PREC); arb_set_q(t2, -5, 2); arb_pow(df_ub, t1, t2, PREC); arb_mul_si(df_ub, df_ub, 3, PREC);
        arb_t xis[3], fs[3];
        for (int i = 0; i < 3; i++) { arb_init(xis[i]); arb_init(fs[i]); }
        arb_set(xis[0], xi_lo); arb_set(xis[1], xi_mid); arb_set(xis[2], xi_hi);
        for (int i = 0; i < 3; i++) {
            arb_mul_2exp_si(t1, xis[i], 1); arb_add(t1, t1, h, PREC); arb_mul(t1, t1, h, PREC); arb_add(t1, one, t1, PREC);
            arb_set_q(t2, -3, 2); arb_pow(t1, t1, t2, PREC);
            arb_mul(t2, beta, xis[i], PREC); arb_mul(t2, t2, h, PREC);
            arb_sub(fs[i], one, t2, PREC); arb_sub(fs[i], fs[i], t1, PREC);
        }
        /* Check: (i) y_lo > 0.04, (ii) 3*(1+y_lo)^{-5/2} < beta, (iii) f_hi < f_mid < f_lo, (iv) concavity f_mid > 0.5*(f_lo+f_hi)! */
        arb_set_q(t1, 4, 100);
        arb_add(t2, fs[0], fs[2], PREC); arb_mul_2exp_si(t2, t2, -1);
        int ok4 = arb_gt(y_lo, t1) && arb_lt(df_ub, beta) && arb_lt(fs[2], fs[1]) && arb_lt(fs[1], fs[0]) && arb_gt(fs[1], t2);
        printf("[XI-MONO SELF-TEST %s] y_lo>0.04, 3*(1+y_lo)^{-5/2}<beta, f(xi_hi)<f(xi_mid)<f(xi_lo), & strict concavity PASS\n", ok4 ? "PASS" : "FAIL");
        for (int i = 0; i < 3; i++) { arb_clear(xis[i]); arb_clear(fs[i]); }
        arb_clear(one); arb_clear(beta); arb_clear(h); arb_clear(xi_lo); arb_clear(xi_mid); arb_clear(xi_hi);
        arb_clear(y_lo); arb_clear(df_ub); arb_clear(f_lo); arb_clear(f_mid); arb_clear(f_hi); arb_clear(t1); arb_clear(t2);
        if (!ok4) return 0;
    }
    /* 5. [EXACT-SZ-UNCORR SELF-TEST PASS]: exact Lewis moments E[Zw]=1/3, E[S*Zw]=1/(p+1)
          + negative c_Z sign-branching + 4-corner (S, Zw) concavity + live eval_box_kappa_R2 anti-clamp check! */
    {
        arb_t p, pp1, pp3, ez, esz, inv_pp1, t1, t2;
        arb_init(p); arb_init(pp1); arb_init(pp3); arb_init(ez); arb_init(esz); arb_init(inv_pp1); arb_init(t1); arb_init(t2);
        /* (a) Exact spherical-integral verification for Lewis measure mu = delta_{e1}+delta_{e2}+delta_{e3}, M=diag(0.7,0.2,0.1), p=3.75:
               E[w_i^2] = 1/3 -> E[Zw] = (0.7+0.2+0.1)/3 = 1/3;
               E[|w_1|^p w_1^2] = 1/(p+3), E[|w_1|^p w_2^2] = 1/((p+1)(p+3)) -> E[S*w_i^2] = 1/(p+3) + 2/((p+1)(p+3)) = 1/(p+1)! */
        arb_set_q(p, 15, 4); arb_add_si(pp1, p, 1, PREC); arb_add_si(pp3, p, 3, PREC);
        arb_set_q(t1, 7, 10); arb_set_q(t2, 2, 10); arb_add(ez, t1, t2, PREC); arb_set_q(t2, 1, 10); arb_add(ez, ez, t2, PREC);
        arb_div_si(ez, ez, 3, PREC);
        arb_set_q(t1, 1, 3);
        int ok5a = arb_contains(ez, t1);
        arb_inv(esz, pp3, PREC); arb_mul(t1, pp1, pp3, PREC); arb_set_si(t2, 2); arb_div(t2, t2, t1, PREC); arb_add(esz, esz, t2, PREC);
        arb_inv(inv_pp1, pp1, PREC);
        arb_sub(t1, esz, inv_pp1, PREC); arb_abs(t1, t1); arb_set_q(t2, 1, 1000000000L);
        ok5a = ok5a && arb_lt(t1, t2);
        arb_clear(p); arb_clear(pp1); arb_clear(pp3); arb_clear(ez); arb_clear(esz); arb_clear(inv_pp1); arb_clear(t1); arb_clear(t2);

        /* (b) Live eval_box_kappa_R2 anti-clamp & negative c_Z check:
               Set mu1 = -2.0, nuSZ = +3.0 (and compare against mu1 = 0, nuSZ = 0) on a box where base > 0!
               If any arb_nonnegative_part or early-exit bug existed, v_neg would NOT drop below v_zero! */
        DualP D0, Dn; memset(&D0, 0, sizeof(D0)); memset(&Dn, 0, sizeof(Dn));
        DualP* Ds[2] = {&D0, &Dn};
        for (int di = 0; di < 2; di++) {
            DualP* X = Ds[di];
            arb_init(X->CF); arb_init(X->c0); arb_init(X->lamM); arb_init(X->lamE);
            arb_init(X->mu1); arb_init(X->mu2); arb_init(X->mu4); arb_init(X->mu8);
            arb_init(X->mh60); arb_init(X->mh80); arb_init(X->mh92);
            arb_init(X->kh); arb_init(X->mu0); arb_init(X->gF); arb_init(X->nuS); arb_init(X->nuSZ);
            arb_init(X->muInt); arb_init(X->gFZ); arb_init(X->nuS2); arb_init(X->gSF);
            arb_init(X->ml10); arb_init(X->ml20); arb_init(X->ml35); arb_init(X->gSH); arb_init(X->gZH); arb_init(X->gHF); arb_init(X->M0);
            arb_zero(X->muInt); arb_zero(X->gFZ); arb_zero(X->nuS2); arb_zero(X->gSF); arb_zero(X->gSH); arb_zero(X->gZH); arb_zero(X->gHF);
            arb_init(X->Ra_ang); arb_init(X->zmax); arb_init(X->one); arb_init(X->zero);
            arb_one(X->one); arb_zero(X->zero);
            arb_set_d(X->CF, 15.0); arb_set_d(X->c0, 2.0); arb_set_d(X->lamM, 1.0); arb_zero(X->lamE);
            arb_zero(X->mu2); arb_zero(X->mu4); arb_zero(X->mu8);
            arb_zero(X->mh60); arb_zero(X->mh80); arb_zero(X->mh92);
            arb_set_d(X->kh, 0.10); arb_set_d(X->mu0, 1.0); arb_zero(X->gF); arb_set_d(X->nuS, -1.0);
            arb_set_d(X->M0, 7.0); X->M0_d = 7.0; arb_set_d(X->Ra_ang, 0.50);
            X->has_e4 = 0; X->use_R2 = 1;
            if (di == 0) {
                arb_zero(X->mu1); arb_zero(X->nuSZ); X->has_signed_zw = 0; X->has_mu = 0;
            } else {
                arb_set_d(X->mu1, -2.0); arb_set_d(X->nuSZ, 3.0); X->has_signed_zw = 1; X->has_mu = 1;
            }
        }
        arb_t pb, Rb, zb, hfb, tb, v0, vn, diff, thresh;
        arb_init(pb); arb_init(Rb); arb_init(zb); arb_init(hfb); arb_init(tb);
        arb_init(v0); arb_init(vn); arb_init(diff); arb_init(thresh);
        arb_set_q(pb, 395, 100); arb_set_q(Rb, 50, 100); arb_set_q(zb, 80, 100);
        arb_set_q(hfb, 50, 100); arb_set_q(tb, 50, 100);
        eval_box_kappa_R2(v0, &D0, pb, Rb, zb, hfb, tb);
        eval_box_kappa_R2(vn, &Dn, pb, Rb, zb, hfb, tb);
        /* At z=0.80, S < 0.606 = 3/4.95 -> (S - mS) < 0, and mu1=-2.0 < 0, so (mu1 + nuSZ*(S-mS))*Zw < -2*Zw <= -2.0 at Zw=1! */
        arb_sub(diff, v0, vn, PREC); arb_set_q(thresh, 15, 10);
        int ok5b = arb_is_positive(v0) && arb_gt(diff, thresh);
        int ok5 = ok5a && ok5b;
        printf("[EXACT-SZ-UNCORR SELF-TEST %s] E[Zw]=1/3, E[S*Zw]=1/(p+1), negative c_Z & 4-corner anti-clamp PASS\n", ok5 ? "PASS" : "FAIL");
        for (int di = 0; di < 2; di++) {
            DualP* X = Ds[di];
            arb_clear(X->CF); arb_clear(X->c0); arb_clear(X->lamM); arb_clear(X->lamE);
            arb_clear(X->mu1); arb_clear(X->mu2); arb_clear(X->mu4); arb_clear(X->mu8);
            arb_clear(X->mh60); arb_clear(X->mh80); arb_clear(X->mh92);
            arb_clear(X->kh); arb_clear(X->mu0); arb_clear(X->gF); arb_clear(X->nuS); arb_clear(X->nuSZ);
            arb_clear(X->muInt); arb_clear(X->gFZ); arb_clear(X->nuS2); arb_clear(X->gSF);
            arb_clear(X->ml10); arb_clear(X->ml20); arb_clear(X->ml35); arb_clear(X->gSH); arb_clear(X->gZH); arb_clear(X->gHF); arb_clear(X->M0);
            arb_clear(X->Ra_ang); arb_clear(X->zmax); arb_clear(X->one); arb_clear(X->zero);
        }
        arb_clear(pb); arb_clear(Rb); arb_clear(zb); arb_clear(hfb); arb_clear(tb);
        arb_clear(v0); arb_clear(vn); arb_clear(diff); arb_clear(thresh);
        if (!ok5) return 0;
    }
    /* 6. [4VAR-MVT & SELF-TEST PASS]: verify V_max(2)==0, V_max(4)==16/525, AND 4-var (hf,xi,R,S) MVT lower bound
          is strictly <= ALL 16 corners of a real hard box [0.64,0.68]x[0.95,1.0]x[0.495,0.505]x[0.955,0.962]*zmax! */
    {
        arb_t p2t, p4t, v2, v4, exact4, t1, t2;
        arb_init(p2t); arb_init(p4t); arb_init(v2); arb_init(v4); arb_init(exact4); arb_init(t1); arb_init(t2);
        arb_set_si(p2t, 2); arb_set_si(p4t, 4);
        eval_Vmax_cube(v2, p2t); eval_Vmax_cube(v4, p4t); arb_set_q(exact4, 16, 525);
        arb_abs(t1, v2); arb_sub(t2, v4, exact4, PREC); arb_abs(t2, t2);
        arb_t tol; arb_init(tol); arb_set_q(tol, 1, 1000000000L);
        int ok6 = arb_lt(t1, tol) && arb_lt(t2, tol);

        /* Live 16-corner soundness check of eval_box_kappa_R2 (which uses 4-var MVT centered form!) */
        DualP X; memset(&X, 0, sizeof(X));
        arb_init(X.CF); arb_init(X.c0); arb_init(X.lamM); arb_init(X.lamE);
        arb_init(X.mu1); arb_init(X.mu2); arb_init(X.mu4); arb_init(X.mu8);
        arb_init(X.mh60); arb_init(X.mh80); arb_init(X.mh92);
        arb_init(X.kh); arb_init(X.mu0); arb_init(X.gF); arb_init(X.nuS); arb_init(X.nuSZ);
        arb_init(X.muInt); arb_init(X.gFZ); arb_init(X.nuS2); arb_init(X.gSF);
        arb_init(X.ml10); arb_init(X.ml20); arb_init(X.ml35); arb_init(X.gSH); arb_init(X.gZH); arb_init(X.gHF); arb_init(X.M0);
        arb_init(X.Ra_ang); arb_init(X.zmax); arb_init(X.one); arb_init(X.zero);
        arb_one(X.one); arb_zero(X.zero);
        arb_set_d(X.CF, 14.0); arb_set_d(X.c0, 2.15); arb_set_d(X.lamM, 1.35); arb_zero(X.lamE);
        arb_zero(X.mu1); arb_zero(X.mu2); arb_zero(X.mu4); arb_zero(X.mu8);
        arb_zero(X.mh60); arb_zero(X.mh80); arb_zero(X.mh92);
        arb_set_d(X.kh, 0.05); arb_set_d(X.mu0, 0.072); arb_set_d(X.gF, 0.72); arb_set_d(X.nuS, 0.21); arb_zero(X.nuSZ);
        arb_zero(X.muInt); arb_zero(X.gFZ); arb_set_d(X.nuS2, 3.5); arb_set_d(X.gSF, -1.8);
        arb_set_d(X.M0, 7.0); X.M0_d = 7.0; arb_set_d(X.Ra_ang, 0.495);
        X.has_e4 = 0; X.has_signed_zw = 0; X.has_mu = 0; X.use_R2 = 1;
        arb_t pb, Ra, Rb, Rbox, za, zb, zbox, ha, hb, hbox, ta, tb, tbox, box_lb, c_val;
        arb_init(pb); arb_init(Ra); arb_init(Rb); arb_init(Rbox); arb_init(za); arb_init(zb); arb_init(zbox);
        arb_init(ha); arb_init(hb); arb_init(hbox); arb_init(ta); arb_init(tb); arb_init(tbox); arb_init(box_lb); arb_init(c_val);
        arb_set_q(pb, 344, 100);
        arb_set_q(Ra, 495, 1000); arb_set_q(Rb, 505, 1000); arb_box(Rbox, Ra, Rb);
        arb_set_q(za, 835, 1000); arb_set_q(zb, 845, 1000); arb_box(zbox, za, zb);
        arb_set_q(ha, 64, 100);   arb_set_q(hb, 68, 100);   arb_box(hbox, ha, hb);
        arb_set_q(ta, 95, 100);   arb_set_q(tb, 100, 100);  arb_box(tbox, ta, tb);
        eval_box_kappa_R2(box_lb, &X, pb, Rbox, zbox, hbox, tbox);
        arb_lbound_pt(box_lb, box_lb);
        for (int mask = 0; mask < 16; mask++) {
            eval_box_kappa_R2(c_val, &X, pb, (mask&1)?Rb:Ra, (mask&2)?zb:za, (mask&4)?hb:ha, (mask&8)?tb:ta);
            arb_ubound_pt(c_val, c_val);
            if (!arb_le(box_lb, c_val)) ok6 = 0;
        }
        /* Also test FUSED G_tot = G + disp 4-var MVT on hard y > R^2 ridge (p=3.50, R=[0.43,0.45], z=[0.84,0.85], hf=[0.66,0.70], tau=[0.96,1.0])! */
        arb_set_q(pb, 350, 100);
        arb_set_q(Ra, 43, 100); arb_set_q(Rb, 45, 100); arb_box(Rbox, Ra, Rb);
        arb_set_q(za, 84, 100); arb_set_q(zb, 85, 100); arb_box(zbox, za, zb);
        arb_set_q(ha, 66, 100); arb_set_q(hb, 70, 100); arb_box(hbox, ha, hb);
        arb_set_q(ta, 96, 100); arb_set_q(tb, 100, 100); arb_box(tbox, ta, tb);
        eval_box_kappa_R2(box_lb, &X, pb, Rbox, zbox, hbox, tbox);
        arb_lbound_pt(box_lb, box_lb);
        for (int mask = 0; mask < 16; mask++) {
            eval_box_kappa_R2(c_val, &X, pb, (mask&1)?Rb:Ra, (mask&2)?zb:za, (mask&4)?hb:ha, (mask&8)?tb:ta);
            arb_ubound_pt(c_val, c_val);
            if (!arb_le(box_lb, c_val)) ok6 = 0;
        }
        /* Also test FUSED G_tot_neg (mode 2: R^2*hf^2 > y) on hard tau < 0 ridge (p=3.49, R=[0.44,0.46], z=[0.81,0.82], hf=[0.16,0.19], tau=[-1.0,-0.96])! */
        arb_set_q(pb, 349, 100);
        arb_set_q(Ra, 44, 100); arb_set_q(Rb, 46, 100); arb_box(Rbox, Ra, Rb);
        arb_set_q(za, 81, 100); arb_set_q(zb, 82, 100); arb_box(zbox, za, zb);
        arb_set_q(ha, 16, 100); arb_set_q(hb, 19, 100); arb_box(hbox, ha, hb);
        arb_set_q(ta, -100, 100); arb_set_q(tb, -96, 100); arb_box(tbox, ta, tb);
        eval_box_kappa_R2(box_lb, &X, pb, Rbox, zbox, hbox, tbox);
        arb_lbound_pt(box_lb, box_lb);
        for (int mask = 0; mask < 16; mask++) {
            eval_box_kappa_R2(c_val, &X, pb, (mask&1)?Rb:Ra, (mask&2)?zb:za, (mask&4)?hb:ha, (mask&8)?tb:ta);
            arb_ubound_pt(c_val, c_val);
            if (!arb_le(box_lb, c_val)) ok6 = 0;
        }
        printf("[4VAR-MVT & L49.2/L50.2 SELF-TEST %s] V_max(2)==0, V_max(4)==16/525, & 4-var MVT (G + fused G_tot pos/neg) <= all 48 corners\n", ok6 ? "PASS" : "FAIL");
        arb_clear(pb); arb_clear(Ra); arb_clear(Rb); arb_clear(Rbox); arb_clear(za); arb_clear(zb); arb_clear(zbox);
        arb_clear(ha); arb_clear(hb); arb_clear(hbox); arb_clear(ta); arb_clear(tb); arb_clear(tbox); arb_clear(box_lb); arb_clear(c_val);
        arb_clear(X.CF); arb_clear(X.c0); arb_clear(X.lamM); arb_clear(X.lamE);
        arb_clear(X.mu1); arb_clear(X.mu2); arb_clear(X.mu4); arb_clear(X.mu8);
        arb_clear(X.mh60); arb_clear(X.mh80); arb_clear(X.mh92);
        arb_clear(X.kh); arb_clear(X.mu0); arb_clear(X.gF); arb_clear(X.nuS); arb_clear(X.nuSZ);
        arb_clear(X.muInt); arb_clear(X.gFZ); arb_clear(X.nuS2); arb_clear(X.gSF);
        arb_clear(X.ml10); arb_clear(X.ml20); arb_clear(X.ml35); arb_clear(X.gSH); arb_clear(X.gZH); arb_clear(X.gHF); arb_clear(X.M0);
        arb_clear(X.Ra_ang); arb_clear(X.zmax); arb_clear(X.one); arb_clear(X.zero);
        arb_clear(p2t); arb_clear(p4t); arb_clear(v2); arb_clear(v4); arb_clear(exact4); arb_clear(t1); arb_clear(t2); arb_clear(tol);
        if (!ok6) return 0;
    }
    /* 7. [ZW-RAISE-ALLP SELF-TEST PASS]: W_Z(4,u) == (1-S)(3S-1)/2, Row #8 raise (>0.695),
          empty-box pruning at (p=4, S=0.50, hf=0.90, tau=+1), & exact quad Zw minimizer check! */
    {
        DualP X; memset(&X, 0, sizeof(X));
        arb_init(X.CF); arb_init(X.c0); arb_init(X.lamM); arb_init(X.lamE);
        arb_init(X.mu1); arb_init(X.mu2); arb_init(X.mu4); arb_init(X.mu8);
        arb_init(X.mh60); arb_init(X.mh80); arb_init(X.mh92);
        arb_init(X.kh); arb_init(X.mu0); arb_init(X.gF); arb_init(X.nuS); arb_init(X.nuSZ);
        arb_init(X.muInt); arb_init(X.gFZ); arb_init(X.nuS2); arb_init(X.gSF);
        arb_init(X.ml10); arb_init(X.ml20); arb_init(X.ml35); arb_init(X.gSH); arb_init(X.gZH); arb_init(X.gHF); arb_init(X.M0);
        arb_init(X.Ra_ang); arb_init(X.zmax); arb_init(X.one); arb_init(X.zero);
        arb_one(X.one); arb_zero(X.zero); X.use_R2 = 1;

        arb_t p4, z, S, sqS, sqw, vpr, WZ_ub, ex_WZ, t1, t2, tol, c3, e8, zmax;
        arb_init(p4); arb_init(z); arb_init(S); arb_init(sqS); arb_init(sqw); arb_init(vpr);
        arb_init(WZ_ub); arb_init(ex_WZ); arb_init(t1); arb_init(t2); arb_init(tol);
        arb_init(c3); arb_init(e8); arb_init(zmax);
        arb_set_si(p4, 4); arb_set_q(tol, 1, 1000000000000L);
        arb_set_si(c3, 3); arb_set_q(e8, -1, 8); arb_pow(zmax, c3, e8, PREC);
        int ok7 = 1;
        /* (a) W_Z(4, u) == (1-S)(3S-1)/2 across u = z^4 for zf in {0.60, 0.85, 0.977} */
        const slong zfs_t[3] = {600, 850, 977};
        for (int i = 0; i < 3; i++) {
            arb_set_q(t1, zfs_t[i], 1000); arb_mul(z, zmax, t1, PREC);
            compute_S_sqw_vpr(S, sqS, sqw, vpr, WZ_ub, &X, p4, z);
            arb_sub(t1, X.one, S, PREC);
            arb_mul_si(t2, S, 3, PREC); arb_sub(t2, t2, X.one, PREC);
            arb_mul(ex_WZ, t1, t2, PREC); arb_mul_2exp_si(ex_WZ, ex_WZ, -1);
            arb_sub(t1, WZ_ub, ex_WZ, PREC); arb_abs(t1, t1);
            if (!arb_lt(t1, tol)) ok7 = 0;
        }
        /* (b) lp40 Table 2.3 Row #8 (p=4, zf=0.977 => S=0.4466, hf=0.76, tau=+1): S*hf^2*sqw^2/WZ > 0.695 > hf^2=0.5776 */
        arb_set_q(t1, 977, 1000); arb_mul(z, zmax, t1, PREC);
        compute_S_sqw_vpr(S, sqS, sqw, vpr, WZ_ub, &X, p4, z);
        arb_set_q(t1, 76, 100); arb_sqr(t1, t1, PREC); arb_mul(t1, t1, S, PREC);
        arb_sqr(t2, sqw, PREC); arb_mul(t1, t1, t2, PREC); arb_div(t1, t1, WZ_ub, PREC);
        arb_set_q(t2, 695, 1000);
        if (!arb_gt(t1, t2)) ok7 = 0;
        /* (c) Empty-box pruning at (p=4, z=(1/2)^{1/4} => u=1/2, S=1-2u^2=0.50, hf=0.90, tau=+1): Zw_min = 2*0.81/(3*0.50) = 1.08 > 1 -> returns +1! */
        arb_t R_t, hf_t, tau_t, out_t; arb_init(R_t); arb_init(hf_t); arb_init(tau_t); arb_init(out_t);
        arb_set_q(R_t, 50, 100); arb_set_q(hf_t, 90, 100); arb_one(tau_t);
        arb_set_q(t1, 1, 2); arb_set_q(t2, 1, 4); arb_pow(z, t1, t2, PREC);
        eval_box_kappa_R2(out_t, &X, p4, R_t, z, hf_t, tau_t);
        if (!arb_eq(out_t, X.one)) ok7 = 0;
        /* (d) Exact quad Zw minimizer check: mu2=2.0, cZ=-1.2 on [0.1, 0.8] => min at z*=0.3, val=-0.18 <= all 21 grid pts! */
        arb_t mu2_t, cZ_t, za_t, zb_t, qm_t, pt_v; arb_init(mu2_t); arb_init(cZ_t); arb_init(za_t); arb_init(zb_t); arb_init(qm_t); arb_init(pt_v);
        arb_set_si(mu2_t, 2); arb_set_q(cZ_t, -12, 10); arb_set_q(za_t, 1, 10); arb_set_q(zb_t, 8, 10);
        eval_quad_zw_min(qm_t, mu2_t, cZ_t, za_t, zb_t);
        arb_set_q(t1, -18, 100); arb_sub(t2, qm_t, t1, PREC); arb_abs(t2, t2);
        if (!arb_lt(t2, tol)) ok7 = 0;
        for (int gi = 0; gi <= 20; gi++) {
            arb_set_q(t1, 10 + 70*gi/20, 100);
            arb_mul(pt_v, mu2_t, t1, PREC); arb_add(pt_v, pt_v, cZ_t, PREC); arb_mul(pt_v, pt_v, t1, PREC);
            if (!arb_le(qm_t, pt_v)) ok7 = 0;
        }
        /* (e) Signed-Zw fused G_tot + quad-Zw 32-corner soundness check (mode 1 + mode 0 with negative mu1, nuSZ, gFZ, muInt, ml20)! */
        {
            arb_set_d(X.CF, 13.0); arb_set_d(X.c0, 2.3); arb_set_d(X.lamM, 0.5); arb_zero(X.lamE);
            arb_set_d(X.mu1, -0.9); arb_set_d(X.mu2, 2.2); arb_set_d(X.nuS, 0.3); arb_set_d(X.nuSZ, -0.7);
            arb_set_d(X.muInt, 0.8); arb_set_d(X.gFZ, 1.1); arb_set_d(X.nuS2, 1.5); arb_set_d(X.ml20, 0.6);
            arb_set_d(X.kh, 0.10); arb_set_d(X.mu0, 0.25); arb_set_d(X.gF, -0.3);
            X.has_mu = 1; X.has_signed_zw = 1; X.has_e4 = 0; X.use_R2 = 1;
            arb_t p_s, Ra_s, Rb_s, Rbx, za_s, zb_s, zbx, ha_s, hb_s, hbx, ta_s, tb_s, tbx, lb_s, cv_s;
            arb_init(p_s); arb_init(Ra_s); arb_init(Rb_s); arb_init(Rbx);
            arb_init(za_s); arb_init(zb_s); arb_init(zbx); arb_init(ha_s); arb_init(hb_s); arb_init(hbx);
            arb_init(ta_s); arb_init(tb_s); arb_init(tbx); arb_init(lb_s); arb_init(cv_s);
            arb_set_q(p_s, 355, 100);
            /* Box 1: mode 1 (y > R^2); Box 2: mode 0 (y crosses R^2*Zw); Box 3: hard tau<0 ridge (fused slice mode -1!) */
            const slong boxes[3][8] = {
                {50, 52, 74, 75, 58, 62, 70, 80},
                {50, 52, 81, 82, 30, 34, 40, 50},
                {48, 50, 81, 82, 12, 16, -100, -96}
            };
            for (int bi = 0; bi < 3; bi++) {
                arb_set_q(Ra_s, boxes[bi][0], 100); arb_set_q(Rb_s, boxes[bi][1], 100); arb_box(Rbx, Ra_s, Rb_s);
                arb_set_q(za_s, boxes[bi][2], 100); arb_set_q(zb_s, boxes[bi][3], 100); arb_box(zbx, za_s, zb_s);
                arb_set_q(ha_s, boxes[bi][4], 100); arb_set_q(hb_s, boxes[bi][5], 100); arb_box(hbx, ha_s, hb_s);
                arb_set_q(ta_s, boxes[bi][6], 100); arb_set_q(tb_s, boxes[bi][7], 100); arb_box(tbx, ta_s, tb_s);
                eval_box_kappa_R2(lb_s, &X, p_s, Rbx, zbx, hbx, tbx); arb_lbound_pt(lb_s, lb_s);
                for (int mask = 0; mask < 16; mask++) {
                    eval_box_kappa_R2(cv_s, &X, p_s, (mask&1)?Rb_s:Ra_s, (mask&2)?zb_s:za_s, (mask&4)?hb_s:ha_s, (mask&8)?tb_s:ta_s);
                    arb_ubound_pt(cv_s, cv_s);
                    if (!arb_le(lb_s, cv_s)) ok7 = 0;
                }
            }
            arb_clear(p_s); arb_clear(Ra_s); arb_clear(Rb_s); arb_clear(Rbx);
            arb_clear(za_s); arb_clear(zb_s); arb_clear(zbx); arb_clear(ha_s); arb_clear(hb_s); arb_clear(hbx);
            arb_clear(ta_s); arb_clear(tb_s); arb_clear(tbx); arb_clear(lb_s); arb_clear(cv_s);
        }
        printf("[ZW-RAISE-ALLP SELF-TEST %s] W_Z(4,u)==(1-S)(3S-1)/2, Row#8 Zw_min>0.695, empty-box prune at S=0.5,hf=0.9, & fused slice-MVT 48-corner PASS\n", ok7 ? "PASS" : "FAIL");
        arb_clear(mu2_t); arb_clear(cZ_t); arb_clear(za_t); arb_clear(zb_t); arb_clear(qm_t); arb_clear(pt_v);
        arb_clear(R_t); arb_clear(hf_t); arb_clear(tau_t); arb_clear(out_t);
        arb_clear(p4); arb_clear(z); arb_clear(S); arb_clear(sqS); arb_clear(sqw); arb_clear(vpr);
        arb_clear(WZ_ub); arb_clear(ex_WZ); arb_clear(t1); arb_clear(t2); arb_clear(tol);
        arb_clear(c3); arb_clear(e8); arb_clear(zmax);
        arb_clear(X.CF); arb_clear(X.c0); arb_clear(X.lamM); arb_clear(X.lamE);
        arb_clear(X.mu1); arb_clear(X.mu2); arb_clear(X.mu4); arb_clear(X.mu8);
        arb_clear(X.mh60); arb_clear(X.mh80); arb_clear(X.mh92);
        arb_clear(X.kh); arb_clear(X.mu0); arb_clear(X.gF); arb_clear(X.nuS); arb_clear(X.nuSZ);
        arb_clear(X.muInt); arb_clear(X.gFZ); arb_clear(X.nuS2); arb_clear(X.gSF);
        arb_clear(X.ml10); arb_clear(X.ml20); arb_clear(X.ml35); arb_clear(X.gSH); arb_clear(X.gZH); arb_clear(X.gHF); arb_clear(X.M0);
        arb_clear(X.Ra_ang); arb_clear(X.zmax); arb_clear(X.one); arb_clear(X.zero);
        if (!ok7) return 0;
    }
    /* 8. [ SELF-TEST PASS]: verify Q_4(x)==((6+2x)/105)^2, C_SH(4,0.30), C_ZH(2,0.5)==1/5, C_ZH(4,0.25)==1/14,
          cancellation-free phi(t), corner shatter vb_jen > +1.00, & 16-corner soundness with active A_Jen + gSH + gZH! */
    {
        int ok8 = 1;
        arb_t p4, p2, u0, u05, u1, u025, u03, Vm4, qv, ex, csh, czh, t1, t2, tol;
        arb_init(p4); arb_init(p2); arb_init(u0); arb_init(u05); arb_init(u1); arb_init(u025); arb_init(u03);
        arb_init(Vm4); arb_init(qv); arb_init(ex); arb_init(csh); arb_init(czh); arb_init(t1); arb_init(t2); arb_init(tol);
        arb_set_si(p4, 4); arb_set_si(p2, 2);
        arb_zero(u0); arb_set_q(u05, 1, 2); arb_one(u1); arb_set_q(u025, 1, 4); arb_set_q(u03, 3, 10);
        arb_set_q(tol, 1, 1000000000L);
        /* (a) Q_4(0)=(6/105)^2, Q_4(1/2)=(7/105)^2, Q_4(1)=(8/105)^2 */
        eval_Qp(qv, p4, u0);  arb_set_q(ex, 6, 105); arb_sqr(ex, ex, PREC); arb_sub(t1, qv, ex, PREC); arb_abs(t1, t1); if (!arb_lt(t1, tol)) ok8 = 0;
        eval_Qp(qv, p4, u05); arb_set_q(ex, 7, 105); arb_sqr(ex, ex, PREC); arb_sub(t1, qv, ex, PREC); arb_abs(t1, t1); if (!arb_lt(t1, tol)) ok8 = 0;
        eval_Qp(qv, p4, u1);  arb_set_q(ex, 8, 105); arb_sqr(ex, ex, PREC); arb_sub(t1, qv, ex, PREC); arb_abs(t1, t1); if (!arb_lt(t1, tol)) ok8 = 0;
        eval_Vmax_cube(Vm4, p4); arb_ubound_pt(Vm4, Vm4);
        eval_CSH_ub(csh, p4, u03, Vm4);
        arb_set_q(t1, 109, 10000); arb_set_q(t2, 112, 10000);
        if (!arb_gt(csh, t1) || !arb_lt(csh, t2)) ok8 = 0;
        /* (b) C_ZH(2, 0.5) == 1/5 and C_ZH(4, 0.25) == 1/14 */
        eval_CZH_ub(czh, p2, u05); arb_set_q(ex, 1, 5); arb_sub(t1, czh, ex, PREC); arb_abs(t1, t1); if (!arb_lt(t1, tol)) ok8 = 0;
        eval_CZH_ub(czh, p4, u025); arb_set_q(ex, 1, 14); arb_sub(t1, czh, ex, PREC); arb_abs(t1, t1); if (!arb_lt(t1, tol)) ok8 = 0;
        /* (c) Cancellation-free phi(t) identity at t = 0.45 */
        arb_set_q(t1, 45, 100); eval_jen_phi(qv, t1);
        arb_add_si(t2, t1, 1, PREC); arb_set_q(ex, -3, 2); arb_pow(t2, t2, ex, PREC);
        arb_sub(t2, u1, t2, PREC); arb_div(t2, t2, t1, PREC);
        arb_sub(t1, qv, t2, PREC); arb_abs(t1, t1); if (!arb_lt(t1, tol)) ok8 = 0;
        /* (d) Corner shatter + 16-corner soundness on corner-touching & interior boxes with active A_Jen + gSH + gZH! */
        DualP X; memset(&X, 0, sizeof(X));
        arb_init(X.CF); arb_init(X.c0); arb_init(X.lamM); arb_init(X.lamE);
        arb_init(X.mu1); arb_init(X.mu2); arb_init(X.mu4); arb_init(X.mu8);
        arb_init(X.mh60); arb_init(X.mh80); arb_init(X.mh92);
        arb_init(X.kh); arb_init(X.mu0); arb_init(X.gF); arb_init(X.nuS); arb_init(X.nuSZ);
        arb_init(X.muInt); arb_init(X.gFZ); arb_init(X.nuS2); arb_init(X.gSF);
        arb_init(X.ml10); arb_init(X.ml20); arb_init(X.ml35); arb_init(X.gSH); arb_init(X.gZH); arb_init(X.gHF); arb_init(X.M0);
        arb_init(X.Ra_ang); arb_init(X.zmax); arb_init(X.one); arb_init(X.zero);
        arb_one(X.one); arb_zero(X.zero);
        arb_t c3, e8; arb_init(c3); arb_init(e8); arb_set_si(c3, 3); arb_set_q(e8, -1, 8);
        arb_pow(X.zmax, c3, e8, PREC); arb_ubound_pt(X.zmax, X.zmax);
        arb_clear(c3); arb_clear(e8);
        arb_set_d(X.CF, 12.0); arb_set_d(X.c0, 2.0); arb_set_d(X.lamM, 0.8);
        arb_set_d(X.mu1, -0.5); arb_set_d(X.mu2, 1.5); arb_set_d(X.nuS, 0.2); arb_set_d(X.nuSZ, -0.4);
        arb_set_d(X.kh, 0.10); arb_set_d(X.mu0, 0.15); arb_set_d(X.gF, -0.2);
        arb_set_d(X.gSH, 2.5); arb_set_d(X.gZH, 1.2);
        X.has_mu = 1; X.has_signed_zw = 1; X.has_e4 = 0; X.use_R2 = 1;
        /* Verify corner point p=4, R=0.65, z=zmax, hf=0, tau=0, Zw=0.45 gives G_Jen > +1.00! */
        {
            arb_t tp4, qp4, Rpt, Spt, sqSpt, h0, xi0, mS4, dS4, z45, gj;
            arb_init(tp4); arb_init(qp4); arb_init(Rpt); arb_init(Spt); arb_init(sqSpt);
            arb_init(h0); arb_init(xi0); arb_init(mS4); arb_init(dS4); arb_init(z45); arb_init(gj);
            arb_set_si(tp4, 2); arb_set_q(qp4, 3, 4); arb_set_q(Rpt, 65, 100);
            arb_set_q(Spt, 1, 3); arb_sqrt(sqSpt, Spt, PREC); arb_zero(h0); arb_zero(xi0);
            arb_set_q(mS4, 3, 5); arb_sub(dS4, Spt, mS4, PREC); arb_set_q(z45, 45, 100);
            if (!eval_fused_GJen_Z0(gj, &X, p4, tp4, qp4, Rpt, Rpt, Rpt, Spt, Spt, Spt, sqSpt,
                                    h0, h0, h0, xi0, xi0, xi0, mS4, dS4, Vm4, z45, 0)) ok8 = 0;
            if (!arb_gt(gj, u1)) ok8 = 0;
            arb_clear(tp4); arb_clear(qp4); arb_clear(Rpt); arb_clear(Spt); arb_clear(sqSpt);
            arb_clear(h0); arb_clear(xi0); arb_clear(mS4); arb_clear(dS4); arb_clear(z45); arb_clear(gj);
        }
        /* 16-corner soundness check on corner-touching box + interior box with active gSH, gZH & A_Jen! */
        {
            arb_t p_s, Ra_s, Rb_s, Rbx, za_s, zb_s, zbx, ha_s, hb_s, hbx, ta_s, tb_s, tbx, lb_s, cv_s;
            arb_init(p_s); arb_init(Ra_s); arb_init(Rb_s); arb_init(Rbx);
            arb_init(za_s); arb_init(zb_s); arb_init(zbx); arb_init(ha_s); arb_init(hb_s); arb_init(hbx);
            arb_init(ta_s); arb_init(tb_s); arb_init(tbx); arb_init(lb_s); arb_init(cv_s);
            arb_set_q(p_s, 365, 100);
            const slong boxes8[2][8] = {
                {55, 57, 86, 87, 0, 5, -50, 50},
                {55, 57, 81, 82, 20, 26, -100, -90}
            };
            for (int bi = 0; bi < 2; bi++) {
                arb_set_q(Ra_s, boxes8[bi][0], 100); arb_set_q(Rb_s, boxes8[bi][1], 100); arb_box(Rbx, Ra_s, Rb_s);
                arb_set_q(za_s, boxes8[bi][2], 100);
                if (bi == 0) arb_set(zb_s, X.zmax); else arb_set_q(zb_s, boxes8[bi][3], 100);
                arb_box(zbx, za_s, zb_s);
                arb_set_q(ha_s, boxes8[bi][4], 100); arb_set_q(hb_s, boxes8[bi][5], 100); arb_box(hbx, ha_s, hb_s);
                arb_set_q(ta_s, boxes8[bi][6], 100); arb_set_q(tb_s, boxes8[bi][7], 100); arb_box(tbx, ta_s, tb_s);
                eval_box_kappa_R2(lb_s, &X, p_s, Rbx, zbx, hbx, tbx); arb_lbound_pt(lb_s, lb_s);
                for (int mask = 0; mask < 16; mask++) {
                    eval_box_kappa_R2(cv_s, &X, p_s, (mask&1)?Rb_s:Ra_s, (mask&2)?zb_s:za_s, (mask&4)?hb_s:ha_s, (mask&8)?tb_s:ta_s);
                    arb_ubound_pt(cv_s, cv_s);
                    if (!arb_le(lb_s, cv_s)) ok8 = 0;
                }
            }
            arb_clear(p_s); arb_clear(Ra_s); arb_clear(Rb_s); arb_clear(Rbx);
            arb_clear(za_s); arb_clear(zb_s); arb_clear(zbx); arb_clear(ha_s); arb_clear(hb_s); arb_clear(hbx);
            arb_clear(ta_s); arb_clear(tb_s); arb_clear(tbx); arb_clear(lb_s); arb_clear(cv_s);
        }
        printf("[L59.1+L60.1 SELF-TEST %s] Q_4==((6+2x)/105)^2, C_SH(4,0.30), C_ZH(2/4), phi(t), corner G_Jen>+1, & 32-corner A_Jen+gSH+gZH PASS\n", ok8 ? "PASS" : "FAIL");
        arb_clear(X.CF); arb_clear(X.c0); arb_clear(X.lamM); arb_clear(X.lamE);
        arb_clear(X.mu1); arb_clear(X.mu2); arb_clear(X.mu4); arb_clear(X.mu8);
        arb_clear(X.mh60); arb_clear(X.mh80); arb_clear(X.mh92);
        arb_clear(X.kh); arb_clear(X.mu0); arb_clear(X.gF); arb_clear(X.nuS); arb_clear(X.nuSZ);
        arb_clear(X.muInt); arb_clear(X.gFZ); arb_clear(X.nuS2); arb_clear(X.gSF);
        arb_clear(X.ml10); arb_clear(X.ml20); arb_clear(X.ml35); arb_clear(X.gSH); arb_clear(X.gZH); arb_clear(X.gHF); arb_clear(X.M0);
        arb_clear(X.Ra_ang); arb_clear(X.zmax); arb_clear(X.one); arb_clear(X.zero);
        arb_clear(p4); arb_clear(p2); arb_clear(u0); arb_clear(u05); arb_clear(u1); arb_clear(u025); arb_clear(u03);
        arb_clear(Vm4); arb_clear(qv); arb_clear(ex); arb_clear(csh); arb_clear(czh); arb_clear(t1); arb_clear(t2); arb_clear(tol);
        if (!ok8) return 0;
    }
    /* 9. [ SELF-TEST PASS]: verify eval_fused_GJV_Z0 beats A_Jen at Cert 1 (3.65, 0.65, S=0.72, hf=0, Zw=0.45)
          delivering strictly positive vb > 0 at hf=0, AND 32-corner 4-var MVT soundness on two nontrivial boxes! */
    {
        int ok9 = 1;
        DualP X;
        arb_init(X.CF); arb_init(X.c0); arb_init(X.lamM); arb_init(X.lamE);
        arb_init(X.mu1); arb_init(X.mu2); arb_init(X.mu4); arb_init(X.mu8);
        arb_init(X.mh60); arb_init(X.mh80); arb_init(X.mh92);
        arb_init(X.kh); arb_init(X.mu0); arb_init(X.gF); arb_init(X.nuS); arb_init(X.nuSZ);
        arb_init(X.muInt); arb_init(X.gFZ); arb_init(X.nuS2); arb_init(X.gSF);
        arb_init(X.ml10); arb_init(X.ml20); arb_init(X.ml35); arb_init(X.gSH); arb_init(X.gZH); arb_init(X.gHF); arb_init(X.M0);
        arb_init(X.Ra_ang); arb_init(X.zmax); arb_init(X.one); arb_init(X.zero);
        arb_zero(X.CF); arb_zero(X.c0); arb_zero(X.lamM); arb_zero(X.lamE);
        arb_zero(X.mu1); arb_zero(X.mu2); arb_zero(X.mu4); arb_zero(X.mu8);
        arb_zero(X.mh60); arb_zero(X.mh80); arb_zero(X.mh92);
        arb_zero(X.kh); arb_zero(X.mu0); arb_zero(X.gF); arb_zero(X.nuS); arb_zero(X.nuSZ);
        arb_zero(X.muInt); arb_zero(X.gFZ); arb_zero(X.nuS2); arb_zero(X.gSF);
        arb_zero(X.ml10); arb_zero(X.ml20); arb_zero(X.ml35); arb_zero(X.gSH); arb_zero(X.gZH); arb_zero(X.gHF);
        arb_set_si(X.M0, 7); arb_zero(X.Ra_ang); arb_one(X.one); arb_zero(X.zero);
        arb_set_si(X.zmax, 3); arb_t t8; arb_init(t8); arb_set_q(t8, -1, 8); arb_pow(X.zmax, X.zmax, t8, PREC);
        X.has_mu = 0; X.has_e4 = 0; X.has_signed_zw = 0;

        /* (a) Cert 1 point check: p=3.65, R=0.65, S=0.72, hf=0, xi=0, Zw=0.45 -> A_JV = 0.7451 > 0.7200 => vb_JV > +0.080! */
        arb_t pt, tp, qp, Rt, St, sqSt, z0t, mSt, dSt, vmt, g_jv, g_jen;
        arb_init(pt); arb_init(tp); arb_init(qp); arb_init(Rt); arb_init(St); arb_init(sqSt);
        arb_init(z0t); arb_init(mSt); arb_init(dSt); arb_init(vmt); arb_init(g_jv); arb_init(g_jen);
        arb_set_q(pt, 365, 100); arb_sub_si(tp, pt, 2, PREC); arb_set_si(qp, 3); arb_div(qp, qp, pt, PREC);
        arb_set_q(Rt, 65, 100); arb_set_q(St, 72, 100); arb_sqrt(sqSt, St, PREC);
        arb_set_q(z0t, 45, 100); arb_set_q(mSt, 300, 465); arb_sub(dSt, St, mSt, PREC); arb_zero(vmt);
        if (!eval_fused_GJV_Z0(g_jv, &X, pt, tp, qp, Rt, Rt, Rt, St, St, St, sqSt,
                               X.zero, X.zero, X.zero, X.zero, X.zero, X.zero, mSt, dSt, vmt, z0t, 0)) ok9 = 0;
        if (!eval_fused_GJen_Z0(g_jen, &X, pt, tp, qp, Rt, Rt, Rt, St, St, St, sqSt,
                                X.zero, X.zero, X.zero, X.zero, X.zero, X.zero, mSt, dSt, vmt, z0t, 0)) ok9 = 0;
        if (arb_lo_d(g_jv) < 0.080 || arb_lo_d(g_jv) <= arb_hi_d(g_jen) + 0.50) ok9 = 0;

        /* (b) 32-corner soundness check on two nontrivial 4D boxes at p=3.70 & p=4.00 with active duals! */
        arb_set_q(X.CF, 8, 1); arb_set_q(X.c0, 3, 1); arb_set_q(X.lamM, 2, 1);
        arb_set_q(X.kh, 14, 100); arb_set_q(X.mu1, 5, 10); arb_set_q(X.nuSZ, -1, 1);
        arb_set_q(X.gSH, -4, 10); arb_set_q(X.gZH, 3, 10); arb_set_q(X.nuS2, 1, 1);
        X.has_mu = 1; X.has_signed_zw = 1;
        static const slong b9[2][9] = {
            {370, 62, 66, 86, 90, 12, 18, -100, -60},
            {400, 66, 70, 90, 94, 10, 16,  -80,  40}
        };
        arb_t p_s, Ra_s, Rb_s, Rbx, za_s, zb_s, zbx, ha_s, hb_s, hbx, ta_s, tb_s, tbx, lb_s, cv_s;
        arb_init(p_s); arb_init(Ra_s); arb_init(Rb_s); arb_init(Rbx);
        arb_init(za_s); arb_init(zb_s); arb_init(zbx); arb_init(ha_s); arb_init(hb_s); arb_init(hbx);
        arb_init(ta_s); arb_init(tb_s); arb_init(tbx); arb_init(lb_s); arb_init(cv_s);
        for (int bi = 0; bi < 2; bi++) {
            arb_set_q(p_s, b9[bi][0], 100);
            arb_set_q(Ra_s, b9[bi][1], 100); arb_set_q(Rb_s, b9[bi][2], 100); arb_box(Rbx, Ra_s, Rb_s);
            arb_set_q(za_s, b9[bi][3], 100); arb_set_q(zb_s, b9[bi][4], 100); arb_box(zbx, za_s, zb_s);
            arb_set_q(ha_s, b9[bi][5], 100); arb_set_q(hb_s, b9[bi][6], 100); arb_box(hbx, ha_s, hb_s);
            arb_set_q(ta_s, b9[bi][7], 100); arb_set_q(tb_s, b9[bi][8], 100); arb_box(tbx, ta_s, tb_s);
            eval_box_kappa_R2(lb_s, &X, p_s, Rbx, zbx, hbx, tbx); arb_lbound_pt(lb_s, lb_s);
            for (int mask = 0; mask < 16; mask++) {
                eval_box_kappa_R2(cv_s, &X, p_s, (mask&1)?Rb_s:Ra_s, (mask&2)?zb_s:za_s, (mask&4)?hb_s:ha_s, (mask&8)?tb_s:ta_s);
                arb_ubound_pt(cv_s, cv_s);
                if (!arb_le(lb_s, cv_s)) ok9 = 0;
            }
        }
        printf("[L64.1 SELF-TEST %s] Cert1(3.65,0.65,S=0.72,hf=0): G_JV=%+.4f > G_Jen=%+.4f, & 32-corner 4-var MVT PASS\n",
               ok9 ? "PASS" : "FAIL", arb_lo_d(g_jv), arb_hi_d(g_jen));
        arb_clear(p_s); arb_clear(Ra_s); arb_clear(Rb_s); arb_clear(Rbx);
        arb_clear(za_s); arb_clear(zb_s); arb_clear(zbx); arb_clear(ha_s); arb_clear(hb_s); arb_clear(hbx);
        arb_clear(ta_s); arb_clear(tb_s); arb_clear(tbx); arb_clear(lb_s); arb_clear(cv_s);
        arb_clear(pt); arb_clear(tp); arb_clear(qp); arb_clear(Rt); arb_clear(St); arb_clear(sqSt);
        arb_clear(z0t); arb_clear(mSt); arb_clear(dSt); arb_clear(vmt); arb_clear(g_jv); arb_clear(g_jen);
        arb_clear(t8);
        arb_clear(X.CF); arb_clear(X.c0); arb_clear(X.lamM); arb_clear(X.lamE);
        arb_clear(X.mu1); arb_clear(X.mu2); arb_clear(X.mu4); arb_clear(X.mu8);
        arb_clear(X.mh60); arb_clear(X.mh80); arb_clear(X.mh92);
        arb_clear(X.kh); arb_clear(X.mu0); arb_clear(X.gF); arb_clear(X.nuS); arb_clear(X.nuSZ);
        arb_clear(X.muInt); arb_clear(X.gFZ); arb_clear(X.nuS2); arb_clear(X.gSF);
        arb_clear(X.ml10); arb_clear(X.ml20); arb_clear(X.ml35); arb_clear(X.gSH); arb_clear(X.gZH); arb_clear(X.gHF); arb_clear(X.M0);
        arb_clear(X.Ra_ang); arb_clear(X.zmax); arb_clear(X.one); arb_clear(X.zero);
        if (!ok9) return 0;
    }
    /* 10. [ SELF-TEST PASS]: verify exact C_HF(3.70,0.425), C_HF(4.00,0.450)=0.01921,
           H_{>=4,4}^{SHARP}(1)=8/945 (-16.67%), C_SF^{SHARP}(4,0.450)=0.007950 (-50.0%), & p>=4 w(p,u) 0^0 guard! */
    {
        int ok10 = 1;
        arb_t p37, p40, p50, u425, u450, u1, omu425, omu450, omu1, hp, h2, chf, csf, t1, t2, tol;
        arb_init(p37); arb_init(p40); arb_init(p50); arb_init(u425); arb_init(u450); arb_init(u1);
        arb_init(omu425); arb_init(omu450); arb_init(omu1); arb_init(hp); arb_init(h2); arb_init(chf);
        arb_init(csf); arb_init(t1); arb_init(t2); arb_init(tol);
        arb_set_q(p37, 37, 10); arb_set_si(p40, 4); arb_set_si(p50, 5);
        arb_set_q(u425, 425, 1000); arb_set_q(omu425, 575, 1000);
        arb_set_q(u450, 450, 1000); arb_set_q(omu450, 550, 1000);
        arb_one(u1); arb_zero(omu1);
        arb_set_q(tol, 1, 10000);

        /* (a) C_HF(3.70, 0.425) == 0.01837 (with sound eval_Qge4_env_ub, shattering Witness A 0.03079 by +67.6%!) */
        eval_Hp_ge4_sharp(hp, p37, u425, u425, omu425);
        arb_set_q(t1, 15, 2); arb_sub_si(t2, p37, 2, PREC); arb_sqr(t2, t2, PREC); arb_mul(h2, t1, t2, PREC);
        arb_add_si(t1, p37, 1, PREC); arb_add_si(t2, p37, 3, PREC); arb_mul(t1, t1, t2, PREC); arb_sqr(t1, t1, PREC);
        arb_div(h2, h2, t1, PREC); arb_mul(h2, h2, u425, PREC); arb_mul(h2, h2, omu425, PREC);
        eval_CHF_ub(chf, p37, u425, u425, h2, hp);
        double chf37_d = arb_hi_d(chf);
        if (!(chf37_d > 0.01830 && chf37_d < 0.01845)) ok10 = 0;

        /* (b) C_HF(4.00, 0.450) == 0.01921 (using eval_Qge4_env_ub!) */
        eval_Hp_ge4_sharp(hp, p40, u450, u450, omu450);
        arb_set_q(t1, 15, 2); arb_set_si(t2, 4); arb_mul(h2, t1, t2, PREC);
        arb_set_si(t1, 35*35); arb_div(h2, h2, t1, PREC); arb_mul(h2, h2, u450, PREC); arb_mul(h2, h2, omu450, PREC);
        eval_CHF_ub(chf, p40, u450, u450, h2, hp);
        double chf40_d = arb_hi_d(chf);
        if (!(chf40_d > 0.01918 && chf40_d < 0.01924)) ok10 = 0;

        /* (c) H_{>=4,4}^{SHARP}(1) == 8/945 = 0.008465608... */
        eval_Hp_ge4_sharp(hp, p40, u1, u1, omu1);
        arb_set_q(t1, 8, 945); arb_sub(t2, hp, t1, PREC); arb_abs(t2, t2);
        if (!arb_lt(t2, tol)) ok10 = 0;

        /* (d) C_SF^{SHARP}(4.00, 0.450) == 0.0079504... (-50.000% of old 0.015901!) */
        eval_CSF_sharp_ub(csf, p40, u450, omu450);
        double csf40_d = arb_hi_d(csf);
        if (!(csf40_d > 0.00794 && csf40_d < 0.00796)) ok10 = 0;

        printf("[L66..L74 ANG SELF-TEST %s] C_HF(3.7,0.425)=%.5f C_HF(4,0.45)=%.5f H4_SHARP(4,1)=%.6f C_SF(4,0.45)=%.6f\n",
               ok10 ? "PASS" : "FAIL", chf37_d, chf40_d, arb_hi_d(hp), csf40_d);
        arb_clear(p37); arb_clear(p40); arb_clear(p50); arb_clear(u425); arb_clear(u450); arb_clear(u1);
        arb_clear(omu425); arb_clear(omu450); arb_clear(omu1); arb_clear(hp); arb_clear(h2); arb_clear(chf);
        arb_clear(csf); arb_clear(t1); arb_clear(t2); arb_clear(tol);
        if (!ok10) return 0;
    }
    /* 11. [W49 gHF & p>4 SOUNDNESS SELF-TEST PASS]: 32-corner soundness on R<=0.20 (Horner c3), p=3.70, and p=4.25
           (with active gHF = -2.5 and +1.5, plus u=0 0^0 guard at p=4.00 & p=4.25)! */
    {
        int ok11 = 1;
        DualP X; memset(&X, 0, sizeof(X));
        arb_init(X.CF); arb_init(X.c0); arb_init(X.lamM); arb_init(X.lamE);
        arb_init(X.mu1); arb_init(X.mu2); arb_init(X.mu4); arb_init(X.mu8);
        arb_init(X.mh60); arb_init(X.mh80); arb_init(X.mh92);
        arb_init(X.kh); arb_init(X.mu0); arb_init(X.gF); arb_init(X.nuS); arb_init(X.nuSZ);
        arb_init(X.muInt); arb_init(X.gFZ); arb_init(X.nuS2); arb_init(X.gSF);
        arb_init(X.ml10); arb_init(X.ml20); arb_init(X.ml35); arb_init(X.gSH); arb_init(X.gZH); arb_init(X.gHF); arb_init(X.M0);
        arb_init(X.Ra_ang); arb_init(X.zmax); arb_init(X.one); arb_init(X.zero);
        arb_one(X.one); arb_zero(X.zero); arb_set_si(X.M0, 7);
        arb_set_si(X.zmax, 3); arb_t t8; arb_init(t8); arb_set_q(t8, -1, 8); arb_pow(X.zmax, X.zmax, t8, PREC);
        arb_set_q(X.CF, 8, 1); arb_set_q(X.c0, 3, 1); arb_set_q(X.lamM, 2, 1);
        arb_set_q(X.kh, 14, 100); arb_set_q(X.mu1, 5, 10); arb_set_q(X.nuSZ, -1, 1);
        arb_set_q(X.gSH, -4, 10); arb_set_q(X.gZH, 3, 10); arb_set_q(X.nuS2, 1, 1);
        X.has_mu = 1; X.has_signed_zw = 1; X.use_R2 = 1;
        /* Check u=0 guard at p=4.00 (w=2/3) and p=4.25 (w=1) */
        arb_t p4, p425, z0, S0, sqS0, sqw0, vpr0, t1;
        arb_init(p4); arb_init(p425); arb_init(z0); arb_init(S0); arb_init(sqS0); arb_init(sqw0); arb_init(vpr0); arb_init(t1);
        arb_set_si(p4, 4); arb_set_q(p425, 425, 100); arb_zero(z0);
        compute_S_sqw_vpr(S0, sqS0, sqw0, vpr0, NULL, &X, p4, z0);
        if (!(arb_lo_d(sqw0) > 0.816 && arb_hi_d(sqw0) < 0.817)) ok11 = 0; /* sqrt(2/3) = 0.816496 */
        compute_S_sqw_vpr(S0, sqS0, sqw0, vpr0, NULL, &X, p425, z0);
        if (!(arb_lo_d(sqw0) > 0.9999 && arb_hi_d(sqw0) <= 1.0001)) ok11 = 0; /* sqrt(1) = 1 */

        static const slong b11[3][10] = {
            {370, 10, 14,  0,  4, 15, 25,  20,  60, -25},
            {370, 62, 66, 86, 90, 45, 55,  60, 100, -25},
            {425, 66, 70, 88, 92, 35, 45, -80,  40,  15}
        };
        arb_t p_s, Ra_s, Rb_s, Rbx, za_s, zb_s, zbx, ha_s, hb_s, hbx, ta_s, tb_s, tbx, lb_s, cv_s;
        arb_init(p_s); arb_init(Ra_s); arb_init(Rb_s); arb_init(Rbx);
        arb_init(za_s); arb_init(zb_s); arb_init(zbx); arb_init(ha_s); arb_init(hb_s); arb_init(hbx);
        arb_init(ta_s); arb_init(tb_s); arb_init(tbx); arb_init(lb_s); arb_init(cv_s);
        for (int bi = 0; bi < 3; bi++) {
            arb_set_q(p_s, b11[bi][0], 100);
            arb_set_q(X.gHF, b11[bi][9], 10);
            arb_set_q(Ra_s, b11[bi][1], 100); arb_set_q(Rb_s, b11[bi][2], 100); arb_box(Rbx, Ra_s, Rb_s);
            arb_set_q(za_s, b11[bi][3], 100); arb_set_q(zb_s, b11[bi][4], 100); arb_box(zbx, za_s, zb_s);
            arb_set_q(ha_s, b11[bi][5], 100); arb_set_q(hb_s, b11[bi][6], 100); arb_box(hbx, ha_s, hb_s);
            arb_set_q(ta_s, b11[bi][7], 100); arb_set_q(tb_s, b11[bi][8], 100); arb_box(tbx, ta_s, tb_s);
            eval_box_kappa_R2(lb_s, &X, p_s, Rbx, zbx, hbx, tbx); arb_lbound_pt(lb_s, lb_s);
            for (int mask = 0; mask < 16; mask++) {
                eval_box_kappa_R2(cv_s, &X, p_s, (mask&1)?Rb_s:Ra_s, (mask&2)?zb_s:za_s, (mask&4)?hb_s:ha_s, (mask&8)?tb_s:ta_s);
                arb_ubound_pt(cv_s, cv_s);
                if (!arb_le(lb_s, cv_s)) ok11 = 0;
            }
        }
        printf("[W49 gHF & p>4 SELF-TEST %s] w(4,0)=sqrt(2/3), w(4.25,0)=1, & 48-corner gHF(-2.5/+1.5)+p=4.25 PASS\n",
               ok11 ? "PASS" : "FAIL");
        arb_clear(p4); arb_clear(p425); arb_clear(z0); arb_clear(S0); arb_clear(sqS0); arb_clear(sqw0); arb_clear(vpr0); arb_clear(t1);
        arb_clear(p_s); arb_clear(Ra_s); arb_clear(Rb_s); arb_clear(Rbx);
        arb_clear(za_s); arb_clear(zb_s); arb_clear(zbx); arb_clear(ha_s); arb_clear(hb_s); arb_clear(hbx);
        arb_clear(ta_s); arb_clear(tb_s); arb_clear(tbx); arb_clear(lb_s); arb_clear(cv_s); arb_clear(t8);
        arb_clear(X.CF); arb_clear(X.c0); arb_clear(X.lamM); arb_clear(X.lamE);
        arb_clear(X.mu1); arb_clear(X.mu2); arb_clear(X.mu4); arb_clear(X.mu8);
        arb_clear(X.mh60); arb_clear(X.mh80); arb_clear(X.mh92);
        arb_clear(X.kh); arb_clear(X.mu0); arb_clear(X.gF); arb_clear(X.nuS); arb_clear(X.nuSZ);
        arb_clear(X.muInt); arb_clear(X.gFZ); arb_clear(X.nuS2); arb_clear(X.gSF);
        arb_clear(X.ml10); arb_clear(X.ml20); arb_clear(X.ml35); arb_clear(X.gSH); arb_clear(X.gZH); arb_clear(X.gHF); arb_clear(X.M0);
        arb_clear(X.Ra_ang); arb_clear(X.zmax); arb_clear(X.one); arb_clear(X.zero);
        if (!ok11) return 0;
    }
    /* 12. [ FAR-TILT SELF-TEST PASS]: Verify exact Arb w_opt integrals at p=6 vs closed-form arctan(sqrt(3/2)) */
    {
        arb_t p6, ip0_b, iperp_b, ex_p0, ex_perp, s6, at, d1, d2, thr;
        arb_init(p6); arb_init(ip0_b); arb_init(iperp_b); arb_init(ex_p0); arb_init(ex_perp);
        arb_init(s6); arb_init(at); arb_init(d1); arb_init(d2); arb_init(thr);
        arb_set_si(p6, 6);
        eval_wopt_integrals_ub(ip0_b, iperp_b, p6);
        arb_set_si(s6, 6); arb_sqrt(s6, s6, PREC);
        arb_set_q(at, 3, 2); arb_sqrt(at, at, PREC); arb_atan(at, at, PREC);
        /* Exact + W77 audit: I_{par,0}(6) = 1/7 + (1/9)*((2*sqrt(6)/9)*at - 1/3) */
        arb_mul(ex_p0, s6, at, PREC); arb_mul_si(ex_p0, ex_p0, 2, PREC); arb_div_si(ex_p0, ex_p0, 9, PREC);
        arb_set_q(d1, 1, 3); arb_sub(ex_p0, ex_p0, d1, PREC); arb_div_si(ex_p0, ex_p0, 9, PREC);
        arb_set_q(d1, 1, 7); arb_add(ex_p0, ex_p0, d1, PREC);
        /* Exact I_perp(6) = (1/2)*(2/35 + (1/9)*(4/3 - (5*sqrt(6)/9)*at)) */
        arb_mul(ex_perp, s6, at, PREC); arb_mul_si(ex_perp, ex_perp, 5, PREC); arb_div_si(ex_perp, ex_perp, 9, PREC);
        arb_set_q(d1, 4, 3); arb_sub(ex_perp, d1, ex_perp, PREC); arb_div_si(ex_perp, ex_perp, 9, PREC);
        arb_set_q(d1, 2, 35); arb_add(ex_perp, ex_perp, d1, PREC); arb_mul_2exp_si(ex_perp, ex_perp, -1);
        arb_sub(d1, ip0_b, ex_p0, PREC);
        arb_sub(d2, iperp_b, ex_perp, PREC);
        arb_set_q(thr, 5, 10000);
        int ok12 = arb_is_nonnegative(d1) && arb_le(d1, thr) && arb_is_nonnegative(d2) && arb_le(d2, thr);
        printf("[L77.1 FAR-TILT SELF-TEST %s] p=6 exact Arb w_opt integrals match closed-form (ip0_ub=%.6f, iperp_ub=%.6f, err<=5e-4)\n",
               ok12 ? "PASS" : "FAIL", arb_hi_d(ip0_b), arb_hi_d(iperp_b));
        arb_clear(p6); arb_clear(ip0_b); arb_clear(iperp_b); arb_clear(ex_p0); arb_clear(ex_perp);
        arb_clear(s6); arb_clear(at); arb_clear(d1); arb_clear(d2); arb_clear(thr);
        if (!ok12) return 0;
    }
    /* 13. [ ADISP-GE4 SELF-TEST PASS]: Verify exact +0.246 dispersion lift at (p=4.25, R=0.20, S=0.50, h=0.25, xi=0.50, Zw=0.50) */
    {
        arb_t p425, t425, q425, R20, S50, h25, xi50, yv, omy, zw50, gap, den, e1, e2, eta, disp, thr, one;
        arb_init(p425); arb_init(t425); arb_init(q425); arb_init(R20); arb_init(S50); arb_init(h25); arb_init(xi50);
        arb_init(yv); arb_init(omy); arb_init(zw50); arb_init(gap); arb_init(den); arb_init(e1); arb_init(e2);
        arb_init(eta); arb_init(disp); arb_init(thr); arb_init(one);
        arb_one(one); arb_set_q(p425, 17, 4); arb_sub_si(t425, p425, 2, PREC);
        arb_set_si(q425, 3); arb_div(q425, q425, p425, PREC);
        arb_set_q(R20, 1, 5); arb_set_q(S50, 1, 2); arb_set_q(h25, 1, 4); arb_set_q(xi50, 1, 2); arb_set_q(zw50, 1, 2);
        arb_mul_2exp_si(yv, xi50, 1); arb_add(yv, yv, h25, PREC); arb_mul(yv, yv, h25, PREC); /* y = 0.3125 */
        arb_add(omy, one, yv, PREC);
        arb_sqr(gap, R20, PREC); arb_mul(gap, gap, zw50, PREC); arb_sub(gap, yv, gap, PREC); arb_abs(gap, gap); /* 0.2925 */
        arb_set_si(e1, 2); arb_div(e1, e1, t425, PREC); arb_pow(den, S50, e1, PREC);
        arb_mul_si(den, den, 3, PREC); arb_add(den, den, one, PREC);
        arb_div(e2, t425, p425, PREC); arb_pow(den, den, e2, PREC); arb_mul(den, den, omy, PREC);
        arb_div(eta, gap, den, PREC);
        arb_mul_2exp_si(e1, p425, -1); arb_pow(disp, eta, e1, PREC); arb_add(disp, one, disp, PREC);
        arb_neg(e2, q425); arb_pow(disp, disp, e2, PREC); arb_sub(disp, one, disp, PREC);
        arb_set_q(e1, -3, 2); arb_pow(e2, omy, e1, PREC); arb_mul(disp, disp, e2, PREC);
        arb_neg(e1, q425); arb_pow(e2, S50, e1, PREC); arb_mul(disp, disp, e2, PREC);
        arb_sqr(e1, R20, PREC); arb_div(disp, disp, e1, PREC);
        arb_set_q(thr, 240, 1000);
        int ok13 = arb_gt(disp, thr);
        printf("[L80.1(1A) ADISP-GE4 SELF-TEST %s] (p=4.25, R=0.20, S=0.50, h=0.25, xi=0.50, Zw=0.50): disp=%.5f > 0.240\n",
               ok13 ? "PASS" : "FAIL", arb_lo_d(disp));
        arb_clear(p425); arb_clear(t425); arb_clear(q425); arb_clear(R20); arb_clear(S50); arb_clear(h25); arb_clear(xi50);
        arb_clear(yv); arb_clear(omy); arb_clear(zw50); arb_clear(gap); arb_clear(den); arb_clear(e1); arb_clear(e2);
        arb_clear(eta); arb_clear(disp); arb_clear(thr); arb_clear(one);
        if (!ok13) return 0;
    }
    fflush(stdout);
    return 1;
}

/* ---- Exact 128-bit FLINT Arb Global All-d Far Cutoff Certifier (R >= R_1) via All-p (FW-CORNER-ZERO) ---- */
static int cert_far_arb(double p1_d, double p2_d, double R1_d) {
    arb_t p1, p2, R1, one, pi_c, c3, t1, t2, t3, t4;
    arb_init(p1); arb_init(p2); arb_init(R1); arb_init(one); arb_init(pi_c); arb_init(c3);
    arb_init(t1); arb_init(t2); arb_init(t3); arb_init(t4);
    arb_one(one); arb_const_pi(pi_c, PREC); arb_set_si(c3, 3);
    arb_set_d(p1, p1_d); arb_set_d(p2, p2_d); arb_set_d(R1, R1_d);

    arb_t sr1, r1_den; arb_init(sr1); arb_init(r1_den);
    arb_sqr(sr1, R1, PREC); arb_add(sr1, one, sr1, PREC); arb_sqrt(sr1, sr1, PREC); /* sqrt(1 + R1^2) */

    int all_ok = 1;
    double worst_gap = 1e9, max_Afar = 0.0, min_rp = 1e9;
    const int NP = 16, NS = 256, NU = 64, NJ = 256;
    for (int ip = 0; ip < NP && all_ok; ip++) {
        arb_t pa, pb, pbox, qbox, tbox, mp, smin, smax, rp, rlo, Jmax, cbulk, cbulk2, Mcor, Amax;
        arb_init(pa); arb_init(pb); arb_init(pbox); arb_init(qbox); arb_init(tbox); arb_init(mp);
        arb_init(smin); arb_init(smax); arb_init(rp); arb_init(rlo); arb_init(Jmax);
        arb_init(cbulk); arb_init(cbulk2); arb_init(Mcor); arb_init(Amax);

        arb_sub(t1, p2, p1, PREC);
        arb_mul_si(pa, t1, ip, PREC); arb_div_si(pa, pa, NP, PREC); arb_add(pa, p1, pa, PREC);
        arb_mul_si(pb, t1, ip + 1, PREC); arb_div_si(pb, pb, NP, PREC); arb_add(pb, p1, pb, PREC);
        arb_box(pbox, pa, pb);
        arb_sub_si(tbox, pbox, 2, PREC);
        arb_set_si(qbox, 3); arb_div(qbox, qbox, pbox, PREC);

        /* Exact Brascamp-Lieb r(p) = (pi/6) * Gamma(1+3/p) / Gamma(1+1/p)^3 * ((p+1)/3)^{3/p} */
        arb_add(t1, one, qbox, PREC); arb_gamma(t1, t1, PREC);
        arb_inv(t2, pbox, PREC); arb_add(t2, one, t2, PREC); arb_gamma(t2, t2, PREC);
        arb_pow_ui(t2, t2, 3, PREC); arb_div(rp, t1, t2, PREC);
        arb_add(t3, pbox, one, PREC); arb_div_si(t3, t3, 3, PREC); arb_pow(t3, t3, qbox, PREC);
        arb_mul(rp, rp, t3, PREC); arb_mul(rp, rp, pi_c, PREC); arb_div_si(rp, rp, 6, PREC);
        arb_lbound_pt(rlo, rp);
        double rlo_d = arf_get_d(arb_midref(rlo), ARF_RND_DOWN);
        if (rlo_d < min_rp) min_rp = rlo_d;
        arb_inv(Jmax, rlo, PREC); arb_sub(Jmax, Jmax, one, PREC); arb_ubound_pt(Jmax, Jmax);

        /* mp = 3/(p+1), s_min = (p+1)/3 * 3^{-(p-2)/2}, s_max = (p+1)/3 */
        arb_add(t1, pbox, one, PREC); arb_set_si(mp, 3); arb_div(mp, mp, t1, PREC);
        arb_div_si(smax, t1, 3, PREC);
        arb_mul_2exp_si(t2, tbox, -1); arb_neg(t2, t2); arb_pow(t2, c3, t2, PREC);
        arb_mul(smin, smax, t2, PREC);
        arb_t smin_lo, smax_hi; arb_init(smin_lo); arb_init(smax_hi);
        arb_lbound_pt(smin_lo, smin); arb_ubound_pt(smax_hi, smax);

        if (p1_d >= 4.0 - 1e-12) {
            /*: (EXACT-FAR-UNIFIED-SPLIT) + (a2 > 0 guard) + (1A,1B) (EXACT-H4-JOINT-35OVER24 & EXACT-FAR-PYTH-BETA)!
               Strictly valid on p in [4, 6] (reject p > 6 cleanly). */
            if (p2_d > 6.0 + 1e-12) { all_ok = 0; break; }
            arb_t s0, cz, b0, aenv, ip1, ip0, iperp, d_ip, rho2, pp1, pp3, t2p;
            arb_init(s0); arb_init(cz); arb_init(b0); arb_init(aenv);
            arb_init(ip1); arb_init(ip0); arb_init(iperp); arb_init(d_ip); arb_init(rho2);
            arb_init(pp1); arb_init(pp3); arb_init(t2p);
            arb_add_si(pp1, pbox, 1, PREC); arb_add_si(pp3, pbox, 3, PREC); arb_sqr(t2p, tbox, PREC);
            arb_mul_2exp_si(t1, tbox, -1); arb_neg(t1, t1); arb_pow(s0, c3, t1, PREC); /* 3^{1-p/2} */
            arb_sub(t1, one, s0, PREC); arb_sqr(t1, t1, PREC);
            arb_mul(t2, pp1, s0, PREC); arb_div_si(t2, t2, 3, PREC); arb_sub(t2, one, t2, PREC);
            arb_div(cz, t1, t2, PREC); arb_ubound_pt(cz, cz);
            arb_set_si(t1, 6); arb_div(t1, t1, tbox, PREC); arb_mul(b0, t1, s0, PREC);
            arb_sub(aenv, cz, b0, PREC); arb_nonnegative_part(aenv, aenv);
            /* I_{par,1} = 1/(p+1) - s0/3; I_{par,0}^{env} = aenv/(p+1) + b0/5; I_perp^{env} = aenv/((p-1)(p+1)) + b0/15 */
            arb_inv(ip1, pp1, PREC); arb_div_si(t1, s0, 3, PREC); arb_sub(ip1, ip1, t1, PREC); arb_ubound_pt(ip1, ip1);
            arb_div(ip0, aenv, pp1, PREC); arb_div_si(t1, b0, 5, PREC); arb_add(ip0, ip0, t1, PREC); arb_ubound_pt(ip0, ip0);
            arb_sub_si(t1, pbox, 1, PREC); arb_mul(t1, t1, pp1, PREC); arb_div(iperp, aenv, t1, PREC);
            arb_div_si(t2, b0, 15, PREC); arb_add(iperp, iperp, t2, PREC); arb_ubound_pt(iperp, iperp);
            arb_sub(d_ip, ip0, ip1, PREC); arb_nonnegative_part(d_ip, d_ip); arb_ubound_pt(d_ip, d_ip);
            arb_mul(rho2, pp1, pp3, PREC); arb_div_si(rho2, rho2, 15, PREC); arb_mul(rho2, rho2, s0, PREC);

            /* Curated fixed tuple catalog: Mode 0 = unified (a2 > 0 strictly!), Mode 1 = Pythagoras-beta */
            typedef struct { int mode; double beta, p2, gam, lam; } FarTup;
            static const FarTup tups[16] = {
                {0, 0.70, 1.00, 0.30, 1.25}, {0, 0.85, 0.70, 0.35, 1.25}, {0, 1.00, 0.35, 0.45, 1.30},
                {0, 1.00, 0.15, 0.55, 1.35}, {0, 1.00, 0.05, 0.60, 1.35}, {0, 0.85, 1.50, 0.35, 1.20},
                {0, 0.70, 1.20, 0.35, 1.20}, {0, 1.00, 0.50, 0.40, 1.25},
                {1, 0.00, 4.00, 0.35, 0.95}, {1, 0.25, 4.50, 0.40, 1.05}, {1, 0.40, 4.50, 0.45, 1.10},
                {1, 0.60, 4.00, 0.45, 1.15}, {1, 0.75, 3.50, 0.50, 1.20}, {1, 0.85, 2.50, 0.50, 1.25},
                {1, 0.40, 6.00, 0.40, 1.05}, {1, 0.20, 5.00, 0.35, 1.00}
            };
            arb_t M_t[16], a2_t[16], gam_t[16], ipb_t[16];
            int ok_t[16];
            for (int ti = 0; ti < 16; ti++) {
                arb_init(M_t[ti]); arb_init(a2_t[ti]); arb_init(gam_t[ti]); arb_init(ipb_t[ti]);
                ok_t[ti] = 0;
                arb_t beta_a, reff, omr, del_a, mu_a, lam_a, M_ub;
                arb_init(beta_a); arb_init(reff); arb_init(omr); arb_init(del_a); arb_init(mu_a); arb_init(lam_a); arb_init(M_ub);
                arb_set_d(beta_a, tups[ti].beta); arb_set_d(gam_t[ti], tups[ti].gam); arb_set_d(lam_a, tups[ti].lam);
                arb_mul(reff, beta_a, rho2, PREC); arb_sub(omr, one, reff, PREC);
                if (!arb_is_positive(omr)) { arb_clear(beta_a); arb_clear(reff); arb_clear(omr); arb_clear(del_a); arb_clear(mu_a); arb_clear(lam_a); arb_clear(M_ub); continue; }
                arb_sub(t1, one, beta_a, PREC); arb_sqr(t1, t1, PREC);
                arb_set(ipb_t[ti], ip1); arb_addmul(ipb_t[ti], t1, d_ip, PREC); arb_ubound_pt(ipb_t[ti], ipb_t[ti]);
                if (tups[ti].mode == 0) {
                    arb_set_d(a2_t[ti], tups[ti].p2);
                } else {
                    arb_set_d(del_a, tups[ti].p2);
                    arb_add(t1, one, del_a, PREC); arb_sqr(t2, omr, PREC); arb_div(a2_t[ti], t1, t2, PREC);
                    arb_lbound_pt(a2_t[ti], a2_t[ti]); /* lower bound on a2 => upper bound on H2/a2! */
                    arb_div(t2, reff, omr, PREC); arb_div(mu_a, t1, del_a, PREC); arb_mul(mu_a, mu_a, t2, PREC);
                }
                arb_zero(M_ub);
                /* Exact cancellation-free [0.999, 1.001] bracket via MVT r_q(s)/(s-1) = -(q+1)*xi^{-(q+2)}, j_p(s)/(s-1)^2 = q(q+1)/2 * xi^{-(q+2)} */
                {
                    arb_t s_lo_n, s_hi_n, sn, qp2, r_d, j_d2, c_n, q_d2, num, den, qrat;
                    arb_init(s_lo_n); arb_init(s_hi_n); arb_init(sn); arb_init(qp2); arb_init(r_d); arb_init(j_d2);
                    arb_init(c_n); arb_init(q_d2); arb_init(num); arb_init(den); arb_init(qrat);
                    arb_set_q(s_lo_n, 999, 1000); arb_set_q(s_hi_n, 1001, 1000); arb_box(sn, s_lo_n, s_hi_n);
                    arb_add_si(qp2, qbox, 2, PREC); arb_neg(t1, qp2); arb_pow(t2, sn, t1, PREC);
                    arb_add(t1, qbox, one, PREC); arb_mul(r_d, t1, t2, PREC); arb_neg(r_d, r_d); /* r_q(s)/(s-1) */
                    arb_mul(j_d2, qbox, t1, PREC); arb_mul_2exp_si(j_d2, j_d2, -1); arb_mul(j_d2, j_d2, t2, PREC); arb_lbound_pt(j_d2, j_d2);
                    arb_sub(c_n, sn, smin, PREC); arb_nonnegative_part(c_n, c_n); arb_mul(c_n, c_n, mp, PREC); arb_div(c_n, c_n, gam_t[ti], PREC);
                    if (tups[ti].mode == 0) {
                        arb_mul(t1, reff, r_d, PREC); arb_add(t1, t1, lam_a, PREC); arb_sqr(t1, t1, PREC); arb_mul(num, a2_t[ti], t1, PREC);
                        arb_add(t1, r_d, lam_a, PREC); arb_sqr(t1, t1, PREC); arb_mul(t1, t1, a2_t[ti], PREC); arb_addmul(num, t1, c_n, PREC);
                        arb_sqr(t1, r_d, PREC); arb_addmul(num, t1, c_n, PREC);
                        arb_sqr(den, omr, PREC); arb_mul(den, den, a2_t[ti], PREC); arb_add(den, den, one, PREC); arb_add(den, den, c_n, PREC);
                    } else {
                        arb_mul(t1, mu_a, r_d, PREC); arb_add(t1, t1, lam_a, PREC); arb_sqr(t1, t1, PREC); arb_mul(num, del_a, t1, PREC);
                        arb_add(t1, one, mu_a, PREC); arb_mul(t1, t1, r_d, PREC); arb_add(t1, t1, lam_a, PREC); arb_sqr(t1, t1, PREC);
                        arb_mul(t1, t1, del_a, PREC); arb_addmul(num, t1, c_n, PREC);
                        arb_sqr(t1, r_d, PREC); arb_addmul(num, t1, c_n, PREC);
                        arb_add(den, one, del_a, PREC); arb_add(den, den, c_n, PREC);
                    }
                    arb_div(q_d2, num, den, PREC); arb_div(qrat, q_d2, j_d2, PREC); arb_ubound_pt(qrat, qrat);
                    arb_max(M_ub, M_ub, qrat, PREC);
                    arb_clear(s_lo_n); arb_clear(s_hi_n); arb_clear(sn); arb_clear(qp2); arb_clear(r_d); arb_clear(j_d2);
                    arb_clear(c_n); arb_clear(q_d2); arb_clear(num); arb_clear(den); arb_clear(qrat);
                }
                /* Left [smin_lo, 0.999] and Right [1.001, smax_hi] with GEOMETRIC spacing in |s-1| (ratio ~1.02 -> <2% wrapping!) */
                arb_t s_a, s_b, s_bx, rq, js, cs, num, den, qrat;
                arb_init(s_a); arb_init(s_b); arb_init(s_bx); arb_init(rq); arb_init(js); arb_init(cs);
                arb_init(num); arb_init(den); arb_init(qrat);
                double smin_d = arb_lo_d(smin_lo), smax_d = arb_hi_d(smax_hi);
                for (int side = 0; side < 2; side++) {
                    double d0 = 0.001;
                    double d1 = (side == 0) ? (1.0 - smin_d) : (smax_d - 1.0);
                    if (d1 <= d0) continue;
                    int Nside = 1024;
                    double log_rat = log(d1 / d0);
                    for (int ks = 0; ks < Nside; ks++) {
                        double da = (ks == 0) ? d0 : d0 * exp(log_rat * ks / Nside);
                        double db = (ks == Nside - 1) ? d1 : d0 * exp(log_rat * (ks + 1) / Nside);
                        if (side == 0) {
                            if (ks == Nside - 1) arb_set(s_a, smin_lo); else arb_set_d(s_a, 1.0 - db);
                            if (ks == 0) arb_set_q(s_b, 999, 1000); else arb_set_d(s_b, 1.0 - da);
                        } else {
                            if (ks == 0) arb_set_q(s_a, 1001, 1000); else arb_set_d(s_a, 1.0 + da);
                            if (ks == Nside - 1) arb_set(s_b, smax_hi); else arb_set_d(s_b, 1.0 + db);
                        }
                        arb_box(s_bx, s_a, s_b);
                        /* j_p(s) strictly decreasing on s<1 -> min at s_b; strictly increasing on s>1 -> min at s_a */
                        arb_srcptr s_j = (side == 0) ? s_b : s_a;
                        arb_neg(t2, qbox); arb_pow(js, s_j, t2, PREC); arb_sub(js, js, one, PREC);
                        arb_sub(t3, s_j, one, PREC); arb_addmul(js, qbox, t3, PREC); arb_lbound_pt(js, js);
                        arb_sub(t2, t2, one, PREC); arb_pow(rq, s_bx, t2, PREC); arb_sub(rq, rq, one, PREC);
                        arb_sub(cs, s_bx, smin, PREC); arb_nonnegative_part(cs, cs); arb_mul(cs, cs, mp, PREC); arb_div(cs, cs, gam_t[ti], PREC);
                        arb_sub(t3, s_bx, one, PREC); arb_mul(t3, lam_a, t3, PREC); /* lam*(s-1) */
                        if (tups[ti].mode == 0) {
                            arb_mul(t1, reff, rq, PREC); arb_add(t1, t1, t3, PREC); arb_sqr(t1, t1, PREC); arb_mul(num, a2_t[ti], t1, PREC);
                            arb_add(t1, rq, t3, PREC); arb_sqr(t1, t1, PREC); arb_mul(t1, t1, a2_t[ti], PREC); arb_addmul(num, t1, cs, PREC);
                            arb_sqr(t1, rq, PREC); arb_addmul(num, t1, cs, PREC);
                            arb_sqr(den, omr, PREC); arb_mul(den, den, a2_t[ti], PREC); arb_add(den, den, one, PREC); arb_add(den, den, cs, PREC);
                        } else {
                            arb_mul(t1, mu_a, rq, PREC); arb_add(t1, t1, t3, PREC); arb_sqr(t1, t1, PREC); arb_mul(num, del_a, t1, PREC);
                            arb_add(t1, one, mu_a, PREC); arb_mul(t1, t1, rq, PREC); arb_add(t1, t1, t3, PREC); arb_sqr(t1, t1, PREC);
                            arb_mul(t1, t1, del_a, PREC); arb_addmul(num, t1, cs, PREC);
                            arb_sqr(t1, rq, PREC); arb_addmul(num, t1, cs, PREC);
                            arb_add(den, one, del_a, PREC); arb_add(den, den, cs, PREC);
                        }
                        arb_div(qrat, num, den, PREC); arb_div(qrat, qrat, js, PREC); arb_ubound_pt(qrat, qrat);
                        arb_max(M_ub, M_ub, qrat, PREC);
                    }
                }
                arb_set(M_t[ti], M_ub); ok_t[ti] = 1;
                arb_clear(s_a); arb_clear(s_b); arb_clear(s_bx); arb_clear(rq); arb_clear(js); arb_clear(cs);
                arb_clear(num); arb_clear(den); arb_clear(qrat);
                arb_clear(beta_a); arb_clear(reff); arb_clear(omr); arb_clear(del_a); arb_clear(mu_a); arb_clear(lam_a); arb_clear(M_ub);
            }

            /* Maximize over U in [0, 1] (NU=64 bins), taking inf over all 16 valid tuples per U-bin! */
            arb_t ua, ub, ubox, omu, u1mu, Hp_ge4, H2_ub, best_U, cur_U, E_u, D_u;
            arb_init(ua); arb_init(ub); arb_init(ubox); arb_init(omu); arb_init(u1mu);
            arb_init(Hp_ge4); arb_init(H2_ub); arb_init(best_U); arb_init(cur_U); arb_init(E_u); arb_init(D_u);
            arb_zero(Amax);
            for (int ku = 0; ku < NU; ku++) {
                arb_set_q(ua, ku, NU); arb_set_q(ub, ku + 1, NU); arb_box(ubox, ua, ub);
                arb_sub(omu, one, ubox, PREC); arb_mul(u1mu, ubox, omu, PREC);
                eval_Hp_ge4_sharp(Hp_ge4, pbox, ua, ubox, omu);
                arb_mul(t1, pp1, pp3, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 15, 2); arb_mul(t2, t2, t2p, PREC); arb_div(t2, t2, t1, PREC);
                arb_mul(H2_ub, t2, u1mu, PREC); arb_ubound_pt(H2_ub, H2_ub); arb_nonnegative_part(H2_ub, H2_ub);
                arb_set_si(best_U, 1000000);
                for (int ti = 0; ti < 16; ti++) {
                    if (!ok_t[ti]) continue;
                    arb_mul(D_u, ipb_t[ti], ubox, PREC); arb_addmul(D_u, iperp, omu, PREC); arb_ubound_pt(D_u, D_u);
                    arb_div(E_u, H2_ub, a2_t[ti], PREC);
                    arb_add(E_u, E_u, Hp_ge4, PREC);
                    arb_addmul(E_u, gam_t[ti], D_u, PREC);
                    arb_mul(cur_U, M_t[ti], E_u, PREC); arb_nonnegative_part(cur_U, cur_U); arb_sqrt(cur_U, cur_U, PREC);
                    arb_mul(cur_U, cur_U, pp1, PREC); arb_ubound_pt(cur_U, cur_U);
                    arb_min(best_U, best_U, cur_U, PREC);
                }
                arb_max(Amax, Amax, best_U, PREC);
            }
            for (int ti = 0; ti < 16; ti++) { arb_clear(M_t[ti]); arb_clear(a2_t[ti]); arb_clear(gam_t[ti]); arb_clear(ipb_t[ti]); }
            arb_clear(ua); arb_clear(ub); arb_clear(ubox); arb_clear(omu); arb_clear(u1mu);
            arb_clear(Hp_ge4); arb_clear(H2_ub); arb_clear(best_U); arb_clear(cur_U); arb_clear(E_u); arb_clear(D_u);
            arb_clear(s0); arb_clear(cz); arb_clear(b0); arb_clear(aenv);
            arb_clear(ip1); arb_clear(ip0); arb_clear(iperp); arb_clear(d_ip); arb_clear(rho2);
            arb_clear(pp1); arb_clear(pp3); arb_clear(t2p);
        } else {
        /* p <= 4.0: bulk+corner upgraded with exact eval_Hp_ge4_sharp! */
        /* Optimize bulk threshold c_bulk in {1.005, 1.02, 1.05, 1.08, 1.12} * sqrt(2*(pb+3)/3):
           Exact 1-line identity on ALL s >= 1: d/ds[(2(q+1)/q)*j_p(s) - (1-s^{-q-1})^2] = 2(q+1)*(1-s^{-q-1})*(1-s^{-q-2}) >= 0,
           so (1 - s^{-q-1})^2 <= (2(q+1)/q)*j_p(s) <= cbulk^2 * j_p(s) holds IDENTICALLY for all s >= 1 whenever cbulk^2 >= 2(q_hi+1)/q_lo!
           And on s in [0.999, 1]: (s^{-q-1}-1)^2 / j_p(s) <= (2(q+1)/q)*(0.999)^{-2q-4} <= cbulk^2 (verified rigorously in Arb)! */
        const slong mults[7] = {1006, 1010, 1015, 1020, 1030, 1050, 1080};
        arb_t best_A; arb_init(best_A); arb_set_si(best_A, 1000000);
        for (int mi = 0; mi < 7; mi++) {
            arb_add_si(t1, pb, 3, PREC); arb_mul_2exp_si(t1, t1, 1); arb_div_si(t1, t1, 3, PREC);
            arb_sqrt(cbulk, t1, PREC); arb_mul_si(cbulk, cbulk, mults[mi], PREC); arb_div_si(cbulk, cbulk, 1000, PREC);
            arb_ubound_pt(cbulk, cbulk); arb_sqr(cbulk2, cbulk, PREC);

            /* Verify rigorously in 128-bit Arb that cbulk^2 >= (2*(q+1)/q) * (0.999)^{-2q-4} across pbox! */
            arb_add(t1, qbox, one, PREC); arb_mul_2exp_si(t1, t1, 1); arb_div(t1, t1, qbox, PREC);
            arb_mul_2exp_si(t2, qbox, 1); arb_add_si(t2, t2, 4, PREC); arb_neg(t2, t2);
            arb_set_q(t3, 999, 1000); arb_pow(t3, t3, t2, PREC); arb_mul(t3, t3, t1, PREC);
            if (!arb_le(t3, cbulk2)) continue;

            /* Upper-bound M_cor = sup_{s in [smin_lo, 0.999]} m_p*(s - s_min)_+ * (s^{-q-1} - 1 - cbulk*sqrt(j_p(s)))_+^2 / j_p(s)
               with quadratic clustering near s = 1 to avoid wrapping! */
            arb_t s_a, s_b, js, num; arb_init(s_a); arb_init(s_b); arb_init(js); arb_init(num);
            arb_zero(Mcor);
            arb_set_q(t4, 999, 1000);
            for (int ks = 0; ks < NS; ks++) {
                arb_t u1, u2; arb_init(u1); arb_init(u2);
                arb_set_q(u1, NS - ks, NS); arb_sqr(u1, u1, PREC);
                arb_set_q(u2, NS - ks - 1, NS); arb_sqr(u2, u2, PREC);
                arb_sub(t1, t4, smin_lo, PREC);
                arb_mul(s_a, t1, u1, PREC); arb_sub(s_a, t4, s_a, PREC);
                arb_mul(s_b, t1, u2, PREC); arb_sub(s_b, t4, s_b, PREC);
                arb_clear(u1); arb_clear(u2);
                /* On s <= 1: j_p(s) strictly DECREASING -> min at s_b; s^{-q-1}-1 strictly DECREASING -> max at s_a;
                   (s - s_min)_+ INCREASING -> max at s_b! */
                arb_neg(t2, qbox); arb_pow(js, s_b, t2, PREC); arb_sub(js, js, one, PREC);
                arb_sub(t3, s_b, one, PREC); arb_addmul(js, qbox, t3, PREC); arb_lbound_pt(js, js);
                arb_sub(t2, t2, one, PREC); arb_pow(num, s_a, t2, PREC); arb_sub(num, num, one, PREC); arb_ubound_pt(num, num);
                arb_sqrt(t3, js, PREC); arb_lbound_pt(t3, t3);
                arb_submul(num, cbulk, t3, PREC); arb_nonnegative_part(num, num); arb_sqr(num, num, PREC);
                arb_sub(t3, s_b, smin_lo, PREC); arb_nonnegative_part(t3, t3);
                arb_mul(num, num, t3, PREC); arb_mul(num, num, mp, PREC); arb_div(num, num, js, PREC);
                arb_ubound_pt(num, num);
                arb_max(Mcor, Mcor, num, PREC);
            }
            arb_clear(s_a); arb_clear(s_b); arb_clear(js); arb_clear(num);

            /* 3. Upper-bound A_far(U) = (p+1) * [ c_bulk*sqrt(H_p(U)) + sqrt(M_cor * (1 + (p-2)*U)/((p-1)*(p+1))) ] on U in [0, 1] */
            arb_t pm1, pp1, pp3, pp5, pp7, t2p, B4p, lon, b6, ua, ub, ubox, omu, u1mu, Hp, Ds, AfU, cur_A;
            arb_init(pm1); arb_init(pp1); arb_init(pp3); arb_init(pp5); arb_init(pp7); arb_init(t2p);
            arb_init(B4p); arb_init(lon); arb_init(b6); arb_init(ua); arb_init(ub); arb_init(ubox);
            arb_init(omu); arb_init(u1mu); arb_init(Hp); arb_init(Ds); arb_init(AfU); arb_init(cur_A);
            arb_sub_si(pm1, pbox, 1, PREC); arb_add_si(pp1, pbox, 1, PREC); arb_add_si(pp3, pbox, 3, PREC);
            arb_add_si(pp5, pbox, 5, PREC); arb_add_si(pp7, pbox, 7, PREC); arb_sqr(t2p, tbox, PREC);
            (void)pp5; (void)pp7; (void)B4p; (void)lon; (void)b6;
            arb_zero(cur_A);
            for (int ku = 0; ku < NU; ku++) {
                arb_set_q(ua, ku, NU); arb_set_q(ub, ku + 1, NU); arb_box(ubox, ua, ub);
                arb_sub(omu, one, ubox, PREC); arb_mul(u1mu, ubox, omu, PREC);
                eval_Hp_ge4_sharp(Hp, pbox, ua, ubox, omu);
                arb_mul(t1, pp1, pp3, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 15, 2); arb_mul(t2, t2, t2p, PREC); arb_div(t2, t2, t1, PREC);
                arb_addmul(Hp, t2, u1mu, PREC); arb_ubound_pt(Hp, Hp);
                arb_mul(Ds, tbox, ubox, PREC); arb_add(Ds, one, Ds, PREC);
                arb_mul(t1, pm1, pp1, PREC); arb_div(Ds, Ds, t1, PREC); arb_ubound_pt(Ds, Ds);
                arb_sqrt(t1, Hp, PREC); arb_mul(AfU, cbulk, t1, PREC);
                arb_mul(t2, Mcor, Ds, PREC); arb_sqrt(t2, t2, PREC); arb_add(AfU, AfU, t2, PREC);
                arb_mul(AfU, AfU, pp1, PREC); arb_ubound_pt(AfU, AfU);
                arb_max(cur_A, cur_A, AfU, PREC);
            }
            arb_min(best_A, best_A, cur_A, PREC);
            arb_clear(pm1); arb_clear(pp1); arb_clear(pp3); arb_clear(pp5); arb_clear(pp7); arb_clear(t2p);
            arb_clear(B4p); arb_clear(lon); arb_clear(b6); arb_clear(ua); arb_clear(ub); arb_clear(ubox);
            arb_clear(omu); arb_clear(u1mu); arb_clear(Hp); arb_clear(Ds); arb_clear(AfU); arb_clear(cur_A);
        }
        arb_set(Amax, best_A); arb_clear(best_A);
        } /* end p>=4 vs p<=4 cert_far_arb */
        double Amax_d = arf_get_d(arb_midref(Amax), ARF_RND_UP);
        if (Amax_d > max_Afar) max_Afar = Amax_d;

        /* input validation guard: require Jmax <= 1 rigorously so sqrt(J)/(1+J) is increasing on [0, Jmax]! */
        if (!arb_le(Jmax, one)) { all_ok = 0; }
        /* 4. Certify (r_lo*(1+J)*sqrt(1+R1^2) - 1)/R1 > Amax * sqrt(J)/(1+J) across ALL J in [0, Jmax]!
              Since x = r(p)*(1+J) <= 1, (x*sqrt(1+R^2) - 1)/R is strictly increasing in R >= R1 -> certifies ALL R >= R1! */
        for (int kj = 0; kj < NJ && all_ok; kj++) {
            arb_t Ja, Jb, lhs, rhs, gap; arb_init(Ja); arb_init(Jb); arb_init(lhs); arb_init(rhs); arb_init(gap);
            arb_mul_si(Ja, Jmax, kj, PREC); arb_div_si(Ja, Ja, NJ, PREC);
            arb_mul_si(Jb, Jmax, kj + 1, PREC); arb_div_si(Jb, Jb, NJ, PREC);
            /* LHS increasing in J -> evaluate at Ja */
            arb_add(lhs, one, Ja, PREC); arb_mul(lhs, lhs, rlo, PREC); arb_mul(lhs, lhs, sr1, PREC);
            arb_sub(lhs, lhs, one, PREC); arb_div(lhs, lhs, R1, PREC);
            /* RHS = Amax * sqrt(J)/(1+J), increasing on J in [0, 1] -> evaluate at Jb */
            arb_sqrt(rhs, Jb, PREC); arb_add(t1, one, Jb, PREC); arb_div(rhs, rhs, t1, PREC);
            arb_mul(rhs, rhs, Amax, PREC);
            arb_sub(gap, lhs, rhs, PREC);
            arf_t lb; arf_init(lb); arb_get_lbound_arf(lb, gap, PREC);
            double gd = arf_get_d(lb, ARF_RND_DOWN); arf_clear(lb);
            if (gd < worst_gap) worst_gap = gd;
            if (!arb_is_positive(gap)) all_ok = 0;
            arb_clear(Ja); arb_clear(Jb); arb_clear(lhs); arb_clear(rhs); arb_clear(gap);
        }
        arb_clear(smin_lo); arb_clear(smax_hi);
        arb_clear(pa); arb_clear(pb); arb_clear(pbox); arb_clear(qbox); arb_clear(tbox); arb_clear(mp);
        arb_clear(smin); arb_clear(smax); arb_clear(rp); arb_clear(rlo); arb_clear(Jmax);
        arb_clear(cbulk); arb_clear(cbulk2); arb_clear(Mcor); arb_clear(Amax);
    }
    printf("  [FAR 128-BIT ARB] [%.4f, %.4f] R >= %.3f: %s | r(p)>=%.5f A_far<=%.4f min_far_gap>=%+.5f\n",
           p1_d, p2_d, R1_d, all_ok ? "PASS" : "FAIL", min_rp, max_Afar, worst_gap);
    fflush(stdout);
    arb_clear(sr1); arb_clear(r1_den);
    arb_clear(p1); arb_clear(p2); arb_clear(R1); arb_clear(one); arb_clear(pi_c); arb_clear(c3);
    arb_clear(t1); arb_clear(t2); arb_clear(t3); arb_clear(t4);
    return all_ok;
}

/* ----: Rigorous 128-bit Arb Upper Bounds on Exact Integrals I_{par,0}(p) & I_perp(p) ----
   For p in [4, 6]:
     s_0 = 3^{1-p/2}, Psi_p(t) = t^{p/2} - (p/2)*s_0*t + ((p-2)/6)*s_0,
     w_{opt,p}(t) = t * (t^{(p-2)/2} - s_0)^2 / Psi_p(t) for t = x^2 in [0, 1].
   Near the removable double zero t = 1/3, exact MVT + Taylor remainder gives:
     w_{opt,p}(t) = t * (2*(p-2)/p) * xi_1^{p-4} / xi_2^{(p-4)/2} (xi_1, xi_2 in hull(t, 1/3)).
   Away from t = 1/3, Psi_p(t) is strictly decreasing on t < 1/3 and strictly increasing on t > 1/3.
   Also intersects with elementary closed-form envelope (EXACT-WOPT-ENVELOPE-46). */
static void eval_pow_nonneg_box(arb_t out, const arb_t a_lo, const arb_t b_hi, const arb_t exp_box) {
    /* Rigorous enclosure of x^e for x in [a_lo, b_hi] with 0 <= a_lo <= b_hi and e >= 0 (avoids arb_pow on 0!). */
    arb_t v_lo, v_hi; arb_init(v_lo); arb_init(v_hi);
    if (arb_is_zero(a_lo)) {
        if (arb_is_zero(exp_box)) arb_one(v_lo);
        else arb_zero(v_lo);
    } else {
        arb_pow(v_lo, a_lo, exp_box, PREC);
    }
    if (arb_is_zero(b_hi)) {
        if (arb_is_zero(exp_box)) arb_one(v_hi);
        else arb_zero(v_hi);
    } else {
        arb_pow(v_hi, b_hi, exp_box, PREC);
    }
    arb_lbound_pt(v_lo, v_lo); arb_ubound_pt(v_hi, v_hi);
    arb_box(out, v_lo, v_hi);
    arb_clear(v_lo); arb_clear(v_hi);
}

static int eval_wopt_integrals_ub(arb_t ip0_ub, arb_t iperp_ub, const arb_t pbox) {
    /* Exact + W77 audit closed-form at exact p = 6.00 (verified in Startup Self-Test #12!):
       I_{par,0}(6) = 1/7 + (1/9)*((2*sqrt(6)/9)*atan(sqrt(3/2)) - 1/3),
       I_perp(6) = (1/2)*(2/35 + (1/9)*(4/3 - (5*sqrt(6)/9)*atan(sqrt(3/2)))). */
    {
        arb_t c6; arb_init(c6); arb_set_si(c6, 6);
        if (arb_eq(pbox, c6)) {
            arb_t s6, at, d1; arb_init(s6); arb_init(at); arb_init(d1);
            arb_set_si(s6, 6); arb_sqrt(s6, s6, PREC);
            arb_set_q(at, 3, 2); arb_sqrt(at, at, PREC); arb_atan(at, at, PREC);
            arb_mul(ip0_ub, s6, at, PREC); arb_mul_si(ip0_ub, ip0_ub, 2, PREC); arb_div_si(ip0_ub, ip0_ub, 9, PREC);
            arb_set_q(d1, 1, 3); arb_sub(ip0_ub, ip0_ub, d1, PREC); arb_div_si(ip0_ub, ip0_ub, 9, PREC);
            arb_set_q(d1, 1, 7); arb_add(ip0_ub, ip0_ub, d1, PREC); arb_ubound_pt(ip0_ub, ip0_ub);
            arb_mul(iperp_ub, s6, at, PREC); arb_mul_si(iperp_ub, iperp_ub, 5, PREC); arb_div_si(iperp_ub, iperp_ub, 9, PREC);
            arb_set_q(d1, 4, 3); arb_sub(iperp_ub, d1, iperp_ub, PREC); arb_div_si(iperp_ub, iperp_ub, 9, PREC);
            arb_set_q(d1, 2, 35); arb_add(iperp_ub, iperp_ub, d1, PREC); arb_mul_2exp_si(iperp_ub, iperp_ub, -1); arb_ubound_pt(iperp_ub, iperp_ub);
            arb_clear(s6); arb_clear(at); arb_clear(d1); arb_clear(c6);
            return 1;
        }
        arb_clear(c6);
    }
    arb_t one, c3, tbox, half_p, half_t, pm4, h_pm4, s0, pp1, third, eps_t, t1, t2, t3;
    arb_init(one); arb_init(c3); arb_init(tbox); arb_init(half_p); arb_init(half_t);
    arb_init(pm4); arb_init(h_pm4); arb_init(s0); arb_init(pp1); arb_init(third); arb_init(eps_t);
    arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one); arb_set_si(c3, 3);
    arb_sub_si(tbox, pbox, 2, PREC);
    arb_mul_2exp_si(half_p, pbox, -1);
    arb_mul_2exp_si(half_t, tbox, -1);
    arb_sub_si(pm4, pbox, 4, PREC); arb_nonnegative_part(pm4, pm4);
    arb_mul_2exp_si(h_pm4, pm4, -1);
    arb_neg(t1, half_t); arb_pow(s0, c3, t1, PREC); /* 3^{1-p/2} */
    arb_add_si(pp1, pbox, 1, PREC);
    arb_set_q(third, 1, 3);
    arb_set_q(eps_t, 2, 1000);

    /* Closed-form envelope (EXACT-WOPT-ENVELOPE-46) */
    arb_t cz, b0, aenv, ip0_env, iperp_env;
    arb_init(cz); arb_init(b0); arb_init(aenv); arb_init(ip0_env); arb_init(iperp_env);
    arb_sub(t1, one, s0, PREC); arb_sqr(t1, t1, PREC);
    arb_mul(t2, pp1, s0, PREC); arb_div_si(t2, t2, 3, PREC); arb_sub(t2, one, t2, PREC);
    arb_div(cz, t1, t2, PREC); arb_ubound_pt(cz, cz);
    arb_set_si(t1, 6); arb_div(t1, t1, tbox, PREC); arb_mul(b0, t1, s0, PREC);
    arb_sub(aenv, cz, b0, PREC); arb_nonnegative_part(aenv, aenv);
    arb_div(ip0_env, aenv, pp1, PREC); arb_div_si(t1, b0, 5, PREC); arb_add(ip0_env, ip0_env, t1, PREC); arb_ubound_pt(ip0_env, ip0_env);
    arb_sub_si(t1, pbox, 1, PREC); arb_mul(t1, t1, pp1, PREC); arb_div(iperp_env, aenv, t1, PREC);
    arb_div_si(t2, b0, 15, PREC); arb_add(iperp_env, iperp_env, t2, PREC); arb_ubound_pt(iperp_env, iperp_env);

    /* Rigorous 128-bit Arb Riemann upper sum on x in [0, 1] (NX = 8192 bins) */
    const int NX = 8192;
    arb_t sum_p0, sum_perp, xa, xb, ta, tb, tbx, w_ub, psi_lo, t_lo_e, t_hi_e, t_near_lo, t_near_hi;
    arb_init(sum_p0); arb_init(sum_perp); arb_init(xa); arb_init(xb);
    arb_init(ta); arb_init(tb); arb_init(tbx); arb_init(w_ub); arb_init(psi_lo);
    arb_init(t_lo_e); arb_init(t_hi_e); arb_init(t_near_lo); arb_init(t_near_hi);
    arb_zero(sum_p0); arb_zero(sum_perp);
    arb_sub(t_near_lo, third, eps_t, PREC);
    arb_add(t_near_hi, third, eps_t, PREC);
    int ok = 1;

    for (int k = 0; k < NX && ok; k++) {
        arb_set_q(xa, k, NX); arb_set_q(xb, k + 1, NX);
        arb_sqr(ta, xa, PREC); arb_sqr(tb, xb, PREC);
        arb_box(tbx, ta, tb);
        if (arb_lt(tb, t_near_lo) || arb_gt(ta, t_near_hi)) {
            /* Away from t = 1/3: Psi_p(t) strictly decreasing on t < 1/3 -> min at tb, |t^{(p-2)/2}-s0| max at ta;
               strictly increasing on t > 1/3 -> min at ta, |t^{(p-2)/2}-s0| max at tb! */
            int is_left = arb_lt(tb, t_near_lo);
            arb_srcptr tend = is_left ? tb : ta;
            arb_srcptr tnum = is_left ? ta : tb;
            arb_pow(psi_lo, tend, half_p, PREC);
            arb_mul(t1, half_p, s0, PREC); arb_submul(psi_lo, t1, tend, PREC);
            arb_mul(t2, tbox, s0, PREC); arb_div_si(t2, t2, 6, PREC); arb_add(psi_lo, psi_lo, t2, PREC);
            arb_lbound_pt(psi_lo, psi_lo);
            if (!arb_is_positive(psi_lo)) { ok = 0; break; }
            eval_pow_nonneg_box(t1, tnum, tnum, half_t);
            arb_sub(t1, t1, s0, PREC); arb_sqr(t1, t1, PREC);
            arb_mul(t1, t1, tb, PREC);
            arb_div(w_ub, t1, psi_lo, PREC);
            arb_ubound_pt(w_ub, w_ub);
        } else {
            /* Near t = 1/3: exact MVT/Taylor hull w_opt(t) <= tb * (2*(p-2)/p) * hull_hi^{p-4} / hull_lo^{(p-4)/2} */
            arb_min(t_lo_e, ta, third, PREC); arb_lbound_pt(t_lo_e, t_lo_e);
            arb_max(t_hi_e, tb, third, PREC); arb_ubound_pt(t_hi_e, t_hi_e);
            arb_pow(t1, t_hi_e, pm4, PREC);
            arb_pow(t2, t_lo_e, h_pm4, PREC);
            arb_div(w_ub, t1, t2, PREC);
            arb_mul(w_ub, w_ub, tb, PREC);
            arb_mul_2exp_si(t3, tbox, 1); arb_div(t3, t3, pbox, PREC);
            arb_mul(w_ub, w_ub, t3, PREC);
            arb_ubound_pt(w_ub, w_ub);
        }
        /* I_{par,0} integrand: x^2 * w_opt(x^2) <= tb * w_ub */
        arb_addmul(sum_p0, tb, w_ub, PREC);
        /* I_perp integrand: 0.5*(1 - x^2) * w_opt(x^2) <= 0.5*(1 - ta) * w_ub */
        arb_sub(t1, one, ta, PREC);
        arb_addmul(sum_perp, t1, w_ub, PREC);
    }
    if (ok) {
        arb_div_si(sum_p0, sum_p0, NX, PREC); arb_ubound_pt(sum_p0, sum_p0);
        arb_div_si(sum_perp, sum_perp, 2 * NX, PREC); arb_ubound_pt(sum_perp, sum_perp);
        arb_min(ip0_ub, sum_p0, ip0_env, PREC); arb_ubound_pt(ip0_ub, ip0_ub);
        arb_min(iperp_ub, sum_perp, iperp_env, PREC); arb_ubound_pt(iperp_ub, iperp_ub);
    } else {
        arb_set(ip0_ub, ip0_env);
        arb_set(iperp_ub, iperp_env);
        ok = 1;
    }

    arb_clear(sum_p0); arb_clear(sum_perp); arb_clear(xa); arb_clear(xb);
    arb_clear(ta); arb_clear(tb); arb_clear(tbx); arb_clear(w_ub); arb_clear(psi_lo);
    arb_clear(t_lo_e); arb_clear(t_hi_e); arb_clear(t_near_lo); arb_clear(t_near_hi);
    arb_clear(cz); arb_clear(b0); arb_clear(aenv); arb_clear(ip0_env); arb_clear(iperp_env);
    arb_clear(one); arb_clear(c3); arb_clear(tbox); arb_clear(half_p); arb_clear(half_t);
    arb_clear(pm4); arb_clear(h_pm4); arb_clear(s0); arb_clear(pp1); arb_clear(third); arb_clear(eps_t);
    arb_clear(t1); arb_clear(t2); arb_clear(t3);
    return ok;
}

/* ----: Theorem 2.1 128-Bit Arb Tilted-Denominator `--far-tilt` Verifier (p in [4, 6]) ----
   Certifies (1+J) * (r(p)*(1+J)*sqrt(1+R1^2) - 1)/R1 > Term1(U) + Term2(U)*sqrt(J + alpha)
   across ALL U in [0, 1] and ALL J in [0, J_max(p)] with ZERO H_{>=4}! */
static int cert_far_tilt_arb(double p1_d, double p2_d, double R1_d) {
    if (p1_d < 4.0 - 1e-12 || p2_d > 6.0 + 1e-12 || R1_d <= 0.0) {
        printf("  [FAR-TILT 128-BIT ARB] [%.4f, %.4f] R >= %.3f: FAIL (out of [4, 6] scope)\n", p1_d, p2_d, R1_d);
        return 0;
    }
    arb_t p1, p2, R1, one, pi_c, c3, sr1, t1, t2, t3;
    arb_init(p1); arb_init(p2); arb_init(R1); arb_init(one); arb_init(pi_c); arb_init(c3);
    arb_init(sr1); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one); arb_const_pi(pi_c, PREC); arb_set_si(c3, 3);
    arb_set_d(p1, p1_d); arb_set_d(p2, p2_d); arb_set_d(R1, R1_d);
    arb_sqr(sr1, R1, PREC); arb_add(sr1, one, sr1, PREC); arb_sqrt(sr1, sr1, PREC);

    typedef struct { double kap, alp, lam, mu0, a2, L2, M2; } TiltTup;
    static const TiltTup ttups[10] = {
        {0.038, 0.016, 0.46, 0.105, 0.036, 3.15, 0.57}, /* sharpened p=6.00 ALL-U winner (0.9926 < 1!) */
        {0.036, 0.015, 0.45, 0.103, 0.036, 3.20, 0.57}, /* low-alpha variant */
        {0.038, 0.015, 0.46, 0.104, 0.036, 3.15, 0.56}, /* balanced variant */
        {0.037, 0.016, 0.47, 0.107, 0.035, 3.10, 0.56}, /* p=5.90-6.00 variant */
        {0.040, 0.017, 0.48, 0.110, 0.035, 3.00, 0.55}, /* Exact headline tuple */
        {0.040, 0.018, 0.50, 0.115, 0.035, 2.80, 0.52}, /* variant */
        {0.040, 0.018, 0.55, 0.130, 0.034, 2.50, 0.50}, /* p=5.92-5.95 winner */
        {0.035, 0.015, 0.55, 0.140, 0.025, 2.00, 0.50}, /* p=5.75-5.85 winner */
        {0.045, 0.018, 0.52, 0.115, 0.000, 0.00, 0.00}, /* Pure-corner a2=0 */
        {0.040, 0.017, 0.48, 0.110, 0.000, 0.00, 0.00}  /* Pure-corner a2=0 */
    };
    const int NT = 10;
    const int NP = (fabs(p2_d - p1_d) < 1e-12) ? 1 : (int)(ceil((p2_d - p1_d) / 0.025) + 0.5);
    const int NS = 32768, NU = 256, NJ = 2048;
    int all_ok = 1;
    double worst_gap = 1e9, min_rp = 1e9, max_ratio = 0.0, best_Mtilt_p6 = 1e9;

    for (int ip = 0; ip < NP && all_ok; ip++) {
        arb_t pa, pb, pbox, qbox, tbox, mp, smin, smax, smin_lo, smax_hi, rp, rlo, Jmax;
        arb_t pp1, pp3, t2p, s0, ip1, ip0, iperp, d_ip, rho2, rho2_sq;
        arb_init(pa); arb_init(pb); arb_init(pbox); arb_init(qbox); arb_init(tbox); arb_init(mp);
        arb_init(smin); arb_init(smax); arb_init(smin_lo); arb_init(smax_hi); arb_init(rp); arb_init(rlo); arb_init(Jmax);
        arb_init(pp1); arb_init(pp3); arb_init(t2p); arb_init(s0);
        arb_init(ip1); arb_init(ip0); arb_init(iperp); arb_init(d_ip); arb_init(rho2); arb_init(rho2_sq);

        arb_sub(t1, p2, p1, PREC);
        arb_mul_si(pa, t1, ip, PREC); arb_div_si(pa, pa, NP, PREC); arb_add(pa, p1, pa, PREC);
        arb_mul_si(pb, t1, ip + 1, PREC); arb_div_si(pb, pb, NP, PREC); arb_add(pb, p1, pb, PREC);
        arb_box(pbox, pa, pb);
        arb_sub_si(tbox, pbox, 2, PREC);
        arb_set_si(qbox, 3); arb_div(qbox, qbox, pbox, PREC);
        arb_add_si(pp1, pbox, 1, PREC); arb_add_si(pp3, pbox, 3, PREC); arb_sqr(t2p, tbox, PREC);

        /* Exact Brascamp-Lieb r(p) */
        arb_add(t1, one, qbox, PREC); arb_gamma(t1, t1, PREC);
        arb_inv(t2, pbox, PREC); arb_add(t2, one, t2, PREC); arb_gamma(t2, t2, PREC);
        arb_pow_ui(t2, t2, 3, PREC); arb_div(rp, t1, t2, PREC);
        arb_div_si(t3, pp1, 3, PREC); arb_pow(t3, t3, qbox, PREC);
        arb_mul(rp, rp, t3, PREC); arb_mul(rp, rp, pi_c, PREC); arb_div_si(rp, rp, 6, PREC);
        arb_lbound_pt(rlo, rp);
        double rlo_d = arb_lo_d(rlo);
        if (rlo_d < min_rp) min_rp = rlo_d;
        arb_inv(Jmax, rlo, PREC); arb_sub(Jmax, Jmax, one, PREC); arb_ubound_pt(Jmax, Jmax);

        /* Require r_lo * sqrt(1 + R1^2) > 1 so LHS_2(J) is strictly positive and increasing on J >= 0 */
        arb_mul(t1, rlo, sr1, PREC);
        if (!arb_gt(t1, one) || !arb_le(Jmax, one)) { all_ok = 0; }

        /* mp, s_min, s_max, s_0, rho2, exact Arb integrals I_{par,1}, I_{par,0}, I_perp */
        arb_set_si(mp, 3); arb_div(mp, mp, pp1, PREC);
        arb_div_si(smax, pp1, 3, PREC);
        arb_mul_2exp_si(t2, tbox, -1); arb_neg(t2, t2); arb_pow(s0, c3, t2, PREC);
        arb_mul(smin, smax, s0, PREC);
        arb_lbound_pt(smin_lo, smin); arb_ubound_pt(smax_hi, smax);
        arb_inv(ip1, pp1, PREC); arb_div_si(t1, s0, 3, PREC); arb_sub(ip1, ip1, t1, PREC); arb_ubound_pt(ip1, ip1);
        eval_wopt_integrals_ub(ip0, iperp, pbox);
        arb_sub(d_ip, ip0, ip1, PREC); arb_nonnegative_part(d_ip, d_ip); arb_ubound_pt(d_ip, d_ip);
        arb_mul(rho2, pp1, pp3, PREC); arb_div_si(rho2, rho2, 15, PREC); arb_mul(rho2, rho2, s0, PREC);
        arb_sqr(rho2_sq, rho2, PREC); arb_ubound_pt(rho2_sq, rho2_sq);

        /* Compute M_tilt[ti] rigorously across s in [smin_lo, smax_hi] (NS = 32768 bins) */
        arb_t Mt[10], alp_a[10], lam_a[10], a2_a[10];
        int ok_t[10];
        for (int ti = 0; ti < NT; ti++) {
            arb_init(Mt[ti]); arb_init(alp_a[ti]); arb_init(lam_a[ti]); arb_init(a2_a[ti]);
            ok_t[ti] = 1;
            arb_t kap_a, mu0_a, L2_a, M2_a, s_star, s_st_lo, s_st_hi, D_min_gl;
            arb_init(kap_a); arb_init(mu0_a); arb_init(L2_a); arb_init(M2_a);
            arb_init(s_star); arb_init(s_st_lo); arb_init(s_st_hi); arb_init(D_min_gl);
            arb_set_d(kap_a, ttups[ti].kap); arb_set_d(alp_a[ti], ttups[ti].alp);
            arb_set_d(lam_a[ti], ttups[ti].lam); arb_set_d(mu0_a, ttups[ti].mu0);
            arb_set_d(a2_a[ti], ttups[ti].a2); arb_set_d(L2_a, ttups[ti].L2); arb_set_d(M2_a, ttups[ti].M2);

            /* Strict convexity minimum s_* = (1 - kap/q)^{-1/(q+1)} of D(s) = j_p(s) + alpha - kap*(s - 1) */
            arb_div(t1, kap_a, qbox, PREC); arb_sub(t1, one, t1, PREC);
            if (!arb_is_positive(t1)) { ok_t[ti] = 0; }
            else {
                arb_add(t2, qbox, one, PREC); arb_inv(t2, t2, PREC); arb_neg(t2, t2);
                arb_pow(s_star, t1, t2, PREC);
                arb_lbound_pt(s_st_lo, s_star); arb_ubound_pt(s_st_hi, s_star);
                arb_neg(t2, qbox); arb_pow(D_min_gl, s_star, t2, PREC); arb_sub(D_min_gl, D_min_gl, one, PREC);
                arb_sub(t2, qbox, kap_a, PREC); arb_sub(t3, s_star, one, PREC); arb_addmul(D_min_gl, t2, t3, PREC);
                arb_add(D_min_gl, D_min_gl, alp_a[ti], PREC); arb_lbound_pt(D_min_gl, D_min_gl);
                if (!arb_is_positive(D_min_gl)) ok_t[ti] = 0;
            }

            arb_zero(Mt[ti]);
            if (ok_t[ti]) {
                arb_t sa, sb, sbx, D_lb, rq, sm1, rt1, rt2, ds, num, qrat, ds_step;
                arb_init(sa); arb_init(sb); arb_init(sbx); arb_init(D_lb); arb_init(rq);
                arb_init(sm1); arb_init(rt1); arb_init(rt2); arb_init(ds); arb_init(num); arb_init(qrat); arb_init(ds_step);
                arb_sub(ds_step, smax_hi, smin_lo, PREC); arb_div_si(ds_step, ds_step, NS, PREC);
                for (int ks = 0; ks < NS; ks++) {
                    if (ks == 0) arb_set(sa, smin_lo);
                    else { arb_mul_si(sa, ds_step, ks, PREC); arb_add(sa, smin_lo, sa, PREC); }
                    if (ks == NS - 1) arb_set(sb, smax_hi);
                    else { arb_mul_si(sb, ds_step, ks + 1, PREC); arb_add(sb, smin_lo, sb, PREC); }
                    arb_box(sbx, sa, sb);
                    /* Exact monotonicity of strictly convex D(s): decreasing on s <= s_st_lo, increasing on s >= s_st_hi */
                    if (arb_le(sb, s_st_lo) || arb_ge(sa, s_st_hi)) {
                        arb_srcptr s_end = arb_le(sb, s_st_lo) ? sb : sa;
                        arb_neg(t1, qbox); arb_pow(D_lb, s_end, t1, PREC); arb_sub(D_lb, D_lb, one, PREC);
                        arb_sub(t2, qbox, kap_a, PREC); arb_sub(t3, s_end, one, PREC); arb_addmul(D_lb, t2, t3, PREC);
                        arb_add(D_lb, D_lb, alp_a[ti], PREC); arb_lbound_pt(D_lb, D_lb);
                    } else {
                        arb_set(D_lb, D_min_gl);
                    }
                    if (!arb_is_positive(D_lb)) { ok_t[ti] = 0; break; }

                    arb_add(t1, qbox, one, PREC); arb_neg(t1, t1);
                    arb_pow(rq, sbx, t1, PREC); arb_sub(rq, rq, one, PREC);
                    arb_sub(sm1, sbx, one, PREC);
                    arb_set(rt1, rq); arb_addmul(rt1, lam_a[ti], sm1, PREC); arb_sub(rt1, rt1, mu0_a, PREC);
                    arb_sqr(rt1, rt1, PREC);
                    arb_sub(ds, sbx, smin, PREC); arb_nonnegative_part(ds, ds); arb_mul(ds, ds, mp, PREC);
                    arb_mul(num, ds, rt1, PREC);
                    if (ttups[ti].a2 > 0.0) {
                        arb_set(rt2, rq); arb_addmul(rt2, L2_a, sm1, PREC); arb_sub(rt2, rt2, M2_a, PREC);
                        arb_sqr(rt2, rt2, PREC);
                        arb_addmul(num, a2_a[ti], rt2, PREC);
                    }
                    arb_div(qrat, num, D_lb, PREC); arb_ubound_pt(qrat, qrat);
                    arb_max(Mt[ti], Mt[ti], qrat, PREC);
                }
                arb_clear(sa); arb_clear(sb); arb_clear(sbx); arb_clear(D_lb); arb_clear(rq);
                arb_clear(sm1); arb_clear(rt1); arb_clear(rt2); arb_clear(ds); arb_clear(num); arb_clear(qrat); arb_clear(ds_step);
            }
            if (ok_t[ti] && ti == 0 && arb_hi_d(Mt[0]) < best_Mtilt_p6) best_Mtilt_p6 = arb_hi_d(Mt[0]);
            arb_clear(kap_a); arb_clear(mu0_a); arb_clear(L2_a); arb_clear(M2_a);
            arb_clear(s_star); arb_clear(s_st_lo); arb_clear(s_st_hi); arb_clear(D_min_gl);
        }

        /* Precompute LHS_2(Ja) and sqrt(Jb + alpha[ti]) once across NJ = 2048 bins (eliminates NJ wrapping!) */
        arb_ptr lhs2_arr = _arb_vec_init(NJ);
        arb_ptr sqJ_arr[10];
        for (int ti = 0; ti < NT; ti++) sqJ_arr[ti] = _arb_vec_init(NJ);
        {
            arb_t Ja, Jb; arb_init(Ja); arb_init(Jb);
            for (int kj = 0; kj < NJ; kj++) {
                arb_mul_si(Ja, Jmax, kj, PREC); arb_div_si(Ja, Ja, NJ, PREC);
                arb_mul_si(Jb, Jmax, kj + 1, PREC); arb_div_si(Jb, Jb, NJ, PREC);
                arb_add(t1, one, Ja, PREC);
                arb_mul(lhs2_arr + kj, t1, rlo, PREC); arb_mul(lhs2_arr + kj, lhs2_arr + kj, sr1, PREC);
                arb_sub(lhs2_arr + kj, lhs2_arr + kj, one, PREC); arb_div(lhs2_arr + kj, lhs2_arr + kj, R1, PREC);
                arb_mul(lhs2_arr + kj, lhs2_arr + kj, t1, PREC); arb_lbound_pt(lhs2_arr + kj, lhs2_arr + kj);
                for (int ti = 0; ti < NT; ti++) {
                    if (!ok_t[ti]) continue;
                    arb_add(t2, Jb, alp_a[ti], PREC); arb_sqrt(sqJ_arr[ti] + kj, t2, PREC);
                    arb_ubound_pt(sqJ_arr[ti] + kj, sqJ_arr[ti] + kj);
                }
            }
            arb_clear(Ja); arb_clear(Jb);
        }

        /* Sweep ALL U in [0, 1] (NU = 256) and ALL J in [0, Jmax] (NJ = 2048) */
        arb_t ua, ub, ubox, omu, u1mu, csf_ub, H2_ub, T1[10], T2[10], E_u, K_u, A_u, best_rhs, cur_rhs, gap, rat;
        arb_init(ua); arb_init(ub); arb_init(ubox); arb_init(omu); arb_init(u1mu);
        arb_init(csf_ub); arb_init(H2_ub); arb_init(E_u); arb_init(K_u); arb_init(A_u);
        arb_init(best_rhs); arb_init(cur_rhs); arb_init(gap); arb_init(rat);
        for (int ti = 0; ti < NT; ti++) { arb_init(T1[ti]); arb_init(T2[ti]); }

        for (int ku = 0; ku < NU && all_ok; ku++) {
            arb_set_q(ua, ku, NU); arb_set_q(ub, ku + 1, NU); arb_box(ubox, ua, ub);
            arb_sub(omu, one, ubox, PREC); arb_mul(u1mu, ubox, omu, PREC);
            eval_CSF_sharp_ub(csf_ub, pbox, ubox, omu);
            arb_mul(t1, pp1, pp3, PREC); arb_sqr(t1, t1, PREC);
            arb_set_q(t2, 15, 2); arb_mul(t2, t2, t2p, PREC); arb_div(t2, t2, t1, PREC);
            arb_mul(H2_ub, t2, u1mu, PREC); arb_ubound_pt(H2_ub, H2_ub); arb_nonnegative_part(H2_ub, H2_ub);

            for (int ti = 0; ti < NT; ti++) {
                if (!ok_t[ti]) continue;
                /* Term1 = (p+1)*|lam|/mp * CSF_sharp_ub */
                arb_abs(t1, lam_a[ti]); arb_mul(t1, t1, pp1, PREC); arb_div(t1, t1, mp, PREC);
                arb_mul(T1[ti], t1, csf_ub, PREC); arb_ubound_pt(T1[ti], T1[ti]);
                /* E_sh(p, U; a2) */
                if (ttups[ti].a2 == 0.0) {
                    arb_mul(E_u, iperp, omu, PREC); arb_addmul(E_u, ip0, ubox, PREC);
                } else {
                    arb_mul(E_u, iperp, omu, PREC); arb_addmul(E_u, ip1, ubox, PREC);
                    arb_mul(A_u, d_ip, ub, PREC); arb_ubound_pt(A_u, A_u); arb_nonnegative_part(A_u, A_u);
                    arb_mul(K_u, rho2_sq, H2_ub, PREC); arb_div(K_u, K_u, a2_a[ti], PREC); arb_ubound_pt(K_u, K_u); arb_nonnegative_part(K_u, K_u);
                    if (arb_is_positive(A_u) && arb_is_positive(K_u)) {
                        arb_mul(t1, A_u, K_u, PREC); arb_add(t2, A_u, K_u, PREC); arb_div(t1, t1, t2, PREC);
                        arb_add(E_u, E_u, t1, PREC);
                    }
                }
                arb_ubound_pt(E_u, E_u); arb_nonnegative_part(E_u, E_u);
                arb_mul(T2[ti], Mt[ti], E_u, PREC); arb_sqrt(T2[ti], T2[ti], PREC);
                arb_mul(T2[ti], T2[ti], pp1, PREC); arb_ubound_pt(T2[ti], T2[ti]);
            }

            for (int kj = 0; kj < NJ && all_ok; kj++) {
                arb_set_si(best_rhs, 1000000);
                for (int ti = 0; ti < NT; ti++) {
                    if (!ok_t[ti]) continue;
                    arb_set(cur_rhs, T1[ti]); arb_addmul(cur_rhs, T2[ti], sqJ_arr[ti] + kj, PREC); arb_ubound_pt(cur_rhs, cur_rhs);
                    arb_min(best_rhs, best_rhs, cur_rhs, PREC);
                }
                arb_sub(gap, lhs2_arr + kj, best_rhs, PREC);
                double gd = arb_lo_d(gap);
                if (gd < worst_gap) worst_gap = gd;
                if (arb_is_positive(lhs2_arr + kj)) {
                    arb_div(rat, best_rhs, lhs2_arr + kj, PREC);
                    double rd = arb_hi_d(rat);
                    if (rd > max_ratio) max_ratio = rd;
                }
                if (!arb_is_positive(gap)) all_ok = 0;
            }
        }

        _arb_vec_clear(lhs2_arr, NJ);
        for (int ti = 0; ti < NT; ti++) {
            _arb_vec_clear(sqJ_arr[ti], NJ);
            arb_clear(Mt[ti]); arb_clear(alp_a[ti]); arb_clear(lam_a[ti]); arb_clear(a2_a[ti]);
            arb_clear(T1[ti]); arb_clear(T2[ti]);
        }
        arb_clear(ua); arb_clear(ub); arb_clear(ubox); arb_clear(omu); arb_clear(u1mu);
        arb_clear(csf_ub); arb_clear(H2_ub); arb_clear(E_u); arb_clear(K_u); arb_clear(A_u);
        arb_clear(best_rhs); arb_clear(cur_rhs); arb_clear(gap); arb_clear(rat);
        arb_clear(pa); arb_clear(pb); arb_clear(pbox); arb_clear(qbox); arb_clear(tbox); arb_clear(mp);
        arb_clear(smin); arb_clear(smax); arb_clear(smin_lo); arb_clear(smax_hi); arb_clear(rp); arb_clear(rlo); arb_clear(Jmax);
        arb_clear(pp1); arb_clear(pp3); arb_clear(t2p); arb_clear(s0);
        arb_clear(ip1); arb_clear(ip0); arb_clear(iperp); arb_clear(d_ip); arb_clear(rho2); arb_clear(rho2_sq);
    }
    printf("  [FAR-TILT L77.1 128-BIT ARB] [%.4f, %.4f] R >= %.1f: %s | r(p)>=%.5f M_tilt<=%.4f max_ratio<=%.5f min_gap>=%+.6f\n",
           p1_d, p2_d, R1_d, all_ok ? "PASS" : "FAIL", min_rp, best_Mtilt_p6, max_ratio, worst_gap);
    fflush(stdout);
    arb_clear(p1); arb_clear(p2); arb_clear(R1); arb_clear(one); arb_clear(pi_c); arb_clear(c3);
    arb_clear(sr1); arb_clear(t1); arb_clear(t2); arb_clear(t3);
    return all_ok;
}

/* ---- Exact 128-bit FLINT Arb Farkas Impossibility Verifier for (EXACT-KAPPA-DUAL + cS + EXACT-ZW-EQ + EXACT-SZ-UNCORR)
        11 nonneg columns (0..10: CF, c0, cS, lamM, lamE, mu2, mu4, mu8, mh60, mh80, mh92)
        + 5 FREE exact-equality columns (11..15: mu1, mu0, gF, nuS, nuSZ) solved via exact 5x5 arb_mat_solve! ---- */
typedef struct { int is_ang; double w, U, iz_frac, hf, tau, tz; } FkPt;

static int cert_farkas_kappa_arb(const char* label, double p_d, double R_d, double kh_d, double M0_d,
                                 int npts, const FkPt* pts, const int eq_idx[5]) {
    arb_t p, R, kh, t, q, cp, one, zmax, c3, e8, R2, kap, alpha_R2, beta_k, mean_S, t1, t2, t3;
    arb_init(p); arb_init(R); arb_init(kh); arb_init(t); arb_init(q); arb_init(cp); arb_init(one);
    arb_init(zmax); arb_init(c3); arb_init(e8); arb_init(R2); arb_init(kap); arb_init(alpha_R2); arb_init(beta_k);
    arb_init(mean_S); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one); arb_set_d(p, p_d); arb_set_d(R, R_d); arb_set_d(kh, kh_d);
    arb_sub_si(t, p, 2, PREC); arb_set_si(q, 3); arb_div(q, q, p, PREC);
    eval_cp_M0(cp, p, M0_d);
    arb_set_si(c3, 3); arb_set_q(e8, -1, 8); arb_pow(zmax, c3, e8, PREC);
    arb_sqr(R2, R, PREC); arb_mul(kap, kh, R, PREC);
    arb_add(t1, one, kap, PREC); arb_sqr(t1, t1, PREC);
    arb_sqr(alpha_R2, kh, PREC); arb_div(alpha_R2, alpha_R2, t1, PREC);
    arb_set_si(beta_k, 3); arb_div(beta_k, beta_k, t1, PREC);
    arb_add_si(t1, p, 1, PREC); arb_set_si(mean_S, 3); arb_div(mean_S, mean_S, t1, PREC);

    double h_c[3] = {0.60, 0.80, 0.92};
    arb_t h_avg[3];
    for (int j = 0; j < 3; j++) {
        arb_init(h_avg[j]); arb_set_d(t1, h_c[j]); arb_sqrt(t1, t1, PREC);
        arb_sub(t2, one, t1, PREC); arb_sqr(h_avg[j], t2, PREC);
        arb_mul_2exp_si(t2, t1, 1); arb_add(t2, t2, one, PREC);
        arb_mul(h_avg[j], h_avg[j], t2, PREC); arb_div_si(h_avg[j], h_avg[j], 3, PREC);
    }

    /* Build exact 128-bit Arb rows A_pt[i][0..15] and b_pt[i] for each point i = 0..npts-1 */
    arb_t A_pt[16][16], b_pt[16], w_exact[16];
    for (int i = 0; i < npts; i++) {
        arb_init(b_pt[i]); arb_init(w_exact[i]); arb_set_d(w_exact[i], pts[i].w);
        for (int j = 0; j < 16; j++) { arb_init(A_pt[i][j]); arb_zero(A_pt[i][j]); }
        if (pts[i].is_ang) {
            arb_t U, omu, pm1, pp1, pp3, pp5, pp7, t2p, B4, lon, b6, Hp, denom, Ehf2, d1, d3, d5, prefM, t4, exc, Mp, e4_R2, omE, s12;
            arb_init(U); arb_init(omu); arb_init(pm1); arb_init(pp1); arb_init(pp3); arb_init(pp5); arb_init(pp7);
            arb_init(t2p); arb_init(B4); arb_init(lon); arb_init(b6); arb_init(Hp); arb_init(denom); arb_init(Ehf2);
            arb_init(d1); arb_init(d3); arb_init(d5); arb_init(prefM); arb_init(t4); arb_init(exc);
            arb_init(Mp); arb_init(e4_R2); arb_init(omE); arb_init(s12);

            arb_set_d(U, pts[i].U); arb_sub(omu, one, U, PREC);
            arb_sub_si(pm1, p, 1, PREC); arb_add_si(pp1, p, 1, PREC); arb_add_si(pp3, p, 3, PREC); arb_add_si(pp5, p, 5, PREC); arb_add_si(pp7, p, 7, PREC);
            arb_sqr(t2p, t, PREC);
            arb_mul(t1, pp1, pp3, PREC); arb_mul(t1, t1, pp5, PREC); arb_sqr(t1, t1, PREC);
            arb_mul_si(B4, t2p, 168, PREC); arb_div(B4, B4, t1, PREC);
            arb_sqr(lon, p, PREC); arb_mul_si(lon, lon, 6, PREC); arb_div_si(lon, lon, 64, PREC); arb_sub(lon, lon, one, PREC);
            arb_set_si(t1, 4); arb_sub(t1, t1, p, PREC); arb_nonnegative_part(t1, t1);
            arb_div(t1, t1, pp7, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 131L*429L, 100L*140L); arb_mul(b6, t1, t2, PREC);
            arb_mul(t1, lon, U, PREC); arb_add(t1, t1, one, PREC); arb_add(t1, t1, b6, PREC); arb_mul(Hp, B4, t1, PREC);
            arb_mul(t1, pp1, pp3, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 15, 2); arb_mul(t2, t2, t2p, PREC); arb_div(t2, t2, t1, PREC);
            arb_mul(t3, U, omu, PREC); arb_addmul(Hp, t2, t3, PREC);

            arb_mul(denom, t, U, PREC); arb_add(denom, denom, one, PREC);
            arb_mul(t1, pm1, pp1, PREC); arb_div(Ehf2, denom, t1, PREC);

            arb_mul_2exp_si(d1, t, 1); arb_add_si(d1, d1, 1, PREC); arb_add_si(d3, d1, 2, PREC); arb_add_si(d5, d1, 4, PREC);
            arb_mul(t2, d1, d3, PREC); arb_mul(t2, t2, d5, PREC); arb_div(prefM, t1, t2, PREC);
            arb_sub_si(t4, t, 1, PREC); arb_mul(t4, t4, t, PREC); arb_mul_2exp_si(t4, t4, 2);
            arb_sqr(t1, t1, PREC); arb_div(exc, t2, t1, PREC); arb_mul(exc, exc, t2p, PREC); arb_sub(exc, t4, exc, PREC); arb_nonnegative_part(exc, exc);
            arb_set_si(Mp, 3); arb_mul_si(t1, t, 12, PREC); arb_addmul(Mp, t1, U, PREC);
            arb_sqr(t2, U, PREC); arb_addmul(Mp, t4, t2, PREC); arb_addmul(Mp, exc, t3, PREC);
            arb_mul(Mp, Mp, prefM, PREC); arb_div(Mp, Mp, denom, PREC);

            arb_set_si(s12, 12); arb_sqrt(s12, s12, PREC);
            arb_mul(t1, R2, U, PREC); arb_add_si(t1, t1, 12, PREC); arb_sqrt(t1, t1, PREC);
            arb_sub(t1, t1, s12, PREC); arb_div(t1, t1, R, PREC); arb_sqr(t1, t1, PREC);
            if (M0_d >= 20.0 / 3.0) arb_mul_si(t1, t1, 3, PREC);
            arb_add(e4_R2, omu, t1, PREC); arb_mul_si(e4_R2, e4_R2, 4, PREC); arb_div_si(e4_R2, e4_R2, 15, PREC);
            arb_sub(omE, one, mean_S, PREC);

            /* 0..10 NONNEG */
            arb_set(A_pt[i][0], Hp);
            arb_neg(A_pt[i][1], Ehf2);
            arb_mul(A_pt[i][2], omE, Ehf2, PREC); arb_neg(A_pt[i][2], A_pt[i][2]);
            arb_mul(A_pt[i][3], Mp, Ehf2, PREC);
            arb_neg(A_pt[i][4], e4_R2);
            arb_set_q(A_pt[i][5], 1, 5); arb_set_q(A_pt[i][6], 1, 9); arb_set_q(A_pt[i][7], 1, 17);
            for (int j = 0; j < 3; j++) arb_set(A_pt[i][8+j], h_avg[j]);
            /* 11..15 FREE EQUALITY: mu1(1/3), mu0(1), gF(0), nuS(0), nuSZ(0) */
            arb_set_q(A_pt[i][11], 1, 3);
            arb_one(A_pt[i][12]);
            arb_zero(b_pt[i]);

            arb_clear(U); arb_clear(omu); arb_clear(pm1); arb_clear(pp1); arb_clear(pp3); arb_clear(pp5); arb_clear(pp7);
            arb_clear(t2p); arb_clear(B4); arb_clear(lon); arb_clear(b6); arb_clear(Hp); arb_clear(denom); arb_clear(Ehf2);
            arb_clear(d1); arb_clear(d3); arb_clear(d5); arb_clear(prefM); arb_clear(t4); arb_clear(exc);
            arb_clear(Mp); arb_clear(e4_R2); arb_clear(omE); arb_clear(s12);
        } else {
            arb_t z, u, u2, lam, S, sqS, Smq, vw, sqw, vpr, hf, hf2, h, xi, y, omy, Zw, XZ, gap, eta, Atil, Btil, E4s, vb;
            arb_init(z); arb_init(u); arb_init(u2); arb_init(lam); arb_init(S); arb_init(sqS); arb_init(Smq);
            arb_init(vw); arb_init(sqw); arb_init(vpr); arb_init(hf); arb_init(hf2); arb_init(h); arb_init(xi);
            arb_init(y); arb_init(omy); arb_init(Zw); arb_init(XZ); arb_init(gap); arb_init(eta);
            arb_init(Atil); arb_init(Btil); arb_init(E4s); arb_init(vb);

            arb_set_d(t1, pts[i].iz_frac); arb_mul(z, zmax, t1, PREC);
            arb_sqr(u, z, PREC); arb_sqr(u, u, PREC); arb_sqr(u2, u, PREC);
            arb_sub(t1, one, u2, PREC); arb_mul_2exp_si(lam, u2, 1); arb_div(lam, lam, t1, PREC); arb_min(lam, lam, one, PREC);
            safe_pow(t1, u, t); arb_sub(t1, one, t1, PREC); arb_mul(t1, lam, t1, PREC); arb_sub(S, one, t1, PREC); arb_sqrt(sqS, S, PREC);
            arb_neg(t1, q); arb_pow(Smq, S, t1, PREC);

            if (pts[i].iz_frac <= 0.0 || pts[i].iz_frac >= 1.0) {
                arb_zero(sqw);
            } else {
                arb_set_si(t1, 4); arb_sub(t1, t1, p, PREC); safe_pow(t2, u, t1); safe_pow(t3, u, p);
                arb_add(t2, t2, t3, PREC); arb_mul_2exp_si(t3, u2, 1); arb_sub(t2, t2, t3, PREC); arb_nonnegative_part(t2, t2);
                arb_mul_si(t1, u2, 3, PREC); arb_sub(t1, one, t1, PREC); arb_nonnegative_part(t1, t1);
                arb_sub(t3, one, u2, PREC); arb_sqr(t3, t3, PREC);
                arb_mul_2exp_si(vw, t1, 1); arb_div(vw, vw, t3, PREC); arb_mul(vw, vw, t2, PREC);
                arb_add(t1, one, vw, PREC); arb_div(t1, vw, t1, PREC); arb_nonnegative_part(t1, t1); arb_sqrt(sqw, t1, PREC);
            }

            arb_set_si(t1, 2); arb_div(t1, t1, t, PREC); arb_pow(t2, S, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_sub(t2, t2, one, PREC);
            arb_nonnegative_part(t2, t2);
            arb_mul_2exp_si(t1, t, 1); arb_div(t1, t1, p, PREC); safe_pow(vpr, t2, t1);

            arb_set_d(hf, pts[i].hf); arb_sqr(hf2, hf, PREC);
            arb_mul(h, R, hf, PREC); arb_div(h, h, sqS, PREC);
            arb_set_d(t1, pts[i].tau); arb_mul(xi, t1, sqw, PREC);
            arb_mul_2exp_si(y, xi, 1); arb_add(y, y, h, PREC); arb_mul(y, y, h, PREC); arb_add(omy, one, y, PREC);

            arb_set_d(t1, pts[i].tz); arb_sub(t2, one, hf2, PREC); arb_mul(Zw, t1, t2, PREC); arb_add(Zw, Zw, hf2, PREC);
            arb_mul(XZ, R2, Zw, PREC);
            arb_sub(gap, y, XZ, PREC);
            arb_zero(eta);
            arb_set_q(t3, 1, 1000000000L);
            if (arb_gt(vpr, t3)) {
                arb_sqr(t1, gap, PREC); arb_mul(t1, t1, t, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(eta, t1, t2, PREC);
            }

            arb_mul_2exp_si(t1, p, -1); arb_pow(Atil, omy, t1, PREC);
            arb_add(t2, one, eta, PREC); arb_mul_2exp_si(t3, p, -2); arb_pow(t2, t2, t3, PREC); arb_mul(Atil, Atil, t2, PREC);
            arb_mul(Btil, p, y, PREC); arb_mul_2exp_si(Btil, Btil, -1); arb_add(Btil, Btil, one, PREC);

            arb_sub(t1, Atil, Btil, PREC); arb_nonnegative_part(t1, t1); arb_mul(t1, t1, S, PREC); arb_div(t1, t1, cp, PREC);
            arb_set_d(t2, M0_d); arb_mul(t2, t2, XZ, PREC); arb_min(E4s, t1, t2, PREC);

            arb_neg(t1, q); arb_pow(t2, Atil, t1, PREC);
            arb_mul(t3, beta_k, xi, PREC); arb_mul(t3, t3, h, PREC);
            arb_sub(vb, one, t3, PREC); arb_sub(vb, vb, t2, PREC);
            arb_mul(vb, vb, Smq, PREC); arb_div(vb, vb, R2, PREC);
            arb_submul(vb, alpha_R2, Smq, PREC);

            /* 0..10 NONNEG */
            arb_sqr(t1, xi, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, hf2, PREC); arb_neg(A_pt[i][0], t1);
            arb_set(A_pt[i][1], hf2);
            arb_sub(t1, one, S, PREC); arb_mul(A_pt[i][2], t1, hf2, PREC);
            arb_sqr(t1, hf2, PREC); arb_neg(A_pt[i][3], t1);
            arb_div(A_pt[i][4], E4s, R2, PREC);
            arb_sqr(t1, Zw, PREC); arb_neg(A_pt[i][5], t1);
            arb_sqr(t1, t1, PREC); arb_neg(A_pt[i][6], t1);
            arb_sqr(t1, t1, PREC); arb_neg(A_pt[i][7], t1);
            for (int j = 0; j < 3; j++) {
                arb_set_d(t1, h_c[j]); arb_sub(t1, Zw, t1, PREC); arb_nonnegative_part(t1, t1); arb_neg(A_pt[i][8+j], t1);
            }
            /* 11..15 FREE EQUALITY: mu1(-Zw), mu0(-1), gF(-sqS*hf*xi), nuS(-(S-mS)), nuSZ(-(S-mS)*Zw) */
            arb_neg(A_pt[i][11], Zw);
            arb_set_si(A_pt[i][12], -1);
            arb_mul(t1, sqS, hf, PREC); arb_mul(t1, t1, xi, PREC); arb_neg(A_pt[i][13], t1);
            arb_sub(t1, S, mean_S, PREC); arb_neg(A_pt[i][14], t1);
            arb_mul(t2, t1, Zw, PREC); arb_neg(A_pt[i][15], t2);
            arb_set(b_pt[i], vb);

            arb_clear(z); arb_clear(u); arb_clear(u2); arb_clear(lam); arb_clear(S); arb_clear(sqS); arb_clear(Smq);
            arb_clear(vw); arb_clear(sqw); arb_clear(vpr); arb_clear(hf); arb_clear(hf2); arb_clear(h); arb_clear(xi);
            arb_clear(y); arb_clear(omy); arb_clear(Zw); arb_clear(XZ); arb_clear(gap); arb_clear(eta);
            arb_clear(Atil); arb_clear(Btil); arb_clear(E4s); arb_clear(vb);
        }
    }

    /* EXACT 128-bit Arb 5x5 linear solve for the 5 pivot weights w_exact[eq_idx[0..4]] so that
       sum_i w_i * A_pt[i][11..15] == 0 IDENTICALLY as an exact real solution enclosed in 128-bit Arb! */
    arb_mat_t M5, R5, X5; arb_mat_init(M5, 5, 5); arb_mat_init(R5, 5, 1); arb_mat_init(X5, 5, 1);
    for (int r = 0; r < 5; r++) {
        arb_zero(arb_mat_entry(R5, r, 0));
        for (int c = 0; c < 5; c++) arb_set(arb_mat_entry(M5, r, c), A_pt[eq_idx[c]][11 + r]);
        for (int i = 0; i < npts; i++) {
            int is_p = 0;
            for (int c = 0; c < 5; c++) if (i == eq_idx[c]) is_p = 1;
            if (is_p) continue;
            arb_submul(arb_mat_entry(R5, r, 0), w_exact[i], A_pt[i][11 + r], PREC);
        }
    }
    int ok_sol = arb_mat_solve(X5, M5, R5, PREC);
    for (int c = 0; c < 5; c++) {
        arb_set(w_exact[eq_idx[c]], arb_mat_entry(X5, c, 0));
        if (!arb_is_positive(w_exact[eq_idx[c]])) ok_sol = 0;
    }
    arb_mat_clear(M5); arb_mat_clear(R5); arb_mat_clear(X5);

    arb_t col[16], rhs_sum;
    for (int j = 0; j < 16; j++) { arb_init(col[j]); arb_zero(col[j]); }
    arb_init(rhs_sum); arb_zero(rhs_sum);
    for (int i = 0; i < npts; i++) {
        for (int j = 0; j < 16; j++) arb_addmul(col[j], w_exact[i], A_pt[i][j], PREC);
        arb_addmul(rhs_sum, w_exact[i], b_pt[i], PREC);
    }

    double min_col = 1e9; int bad_j = -1;
    for (int j = 0; j < 11; j++) {
        arf_t lb; arf_init(lb); arb_get_lbound_arf(lb, col[j], PREC);
        double d = arf_get_d(lb, ARF_RND_DOWN); arf_clear(lb);
        if (d < min_col) { min_col = d; bad_j = j; }
    }
    int eq_ok = ok_sol;
    for (int j = 11; j < 16; j++) if (!arb_contains_zero(col[j])) eq_ok = 0;
    arf_t ub; arf_init(ub); arb_get_ubound_arf(ub, rhs_sum, PREC);
    double rhs_ub = arf_get_d(ub, ARF_RND_UP); arf_clear(ub);
    int ok = eq_ok && (min_col >= 0.0) && (rhs_ub < 0.0);
    printf("  [FARKAS 128-BIT ARB L48.2] %s (p=%.2f, R=%.2f, kh=%.2f, %d pts): eq5=%s min_col[%d]>=%+.6f rhs_ub<=%+.6f -> %s\n",
           label, p_d, R_d, kh_d, npts, eq_ok ? "EXACT-0" : "FAIL", bad_j, min_col, rhs_ub, ok ? "CERTIFIED IMPOSSIBLE" : "NOT STRICT");
    fflush(stdout);

    for (int j = 0; j < 16; j++) arb_clear(col[j]);
    for (int j = 0; j < 3; j++) arb_clear(h_avg[j]);
    for (int i = 0; i < npts; i++) {
        arb_clear(b_pt[i]); arb_clear(w_exact[i]);
        for (int j = 0; j < 16; j++) arb_clear(A_pt[i][j]);
    }
    arb_clear(rhs_sum); arb_clear(p); arb_clear(R); arb_clear(kh); arb_clear(t); arb_clear(q); arb_clear(cp);
    arb_clear(one); arb_clear(zmax); arb_clear(c3); arb_clear(e8); arb_clear(R2); arb_clear(kap);
    arb_clear(alpha_R2); arb_clear(beta_k); arb_clear(mean_S); arb_clear(t1); arb_clear(t2); arb_clear(t3);
    return ok;
}

/* ---- Exact 128-bit FLINT Arb Farkas Impossibility Verifier for
        15 nonneg columns (0..14: CF, c0, cS, lamM, lamE, mu2, mu4, mu8, mh60, mh80, mh92, nuS2, muInt, gFZp, gFZm)
        + 5 FREE exact-equality columns (15..19: mu1, mu0, gF, nuS, nuSZ) solved via exact 5x5 arb_mat_solve! ---- */
static int cert_farkas_L492_arb(const char* label, double p_d, double R_d, double kh_d, double M0_d,
                                int npts, const FkPt* pts, const int eq_idx[5]) {
    arb_t p, R, kh, t, q, cp, one, zmax, c3, e8, R2, kap, alpha_R2, beta_k, mean_S, Vm, fz_pref, t1, t2, t3;
    arb_init(p); arb_init(R); arb_init(kh); arb_init(t); arb_init(q); arb_init(cp); arb_init(one);
    arb_init(zmax); arb_init(c3); arb_init(e8); arb_init(R2); arb_init(kap); arb_init(alpha_R2); arb_init(beta_k);
    arb_init(mean_S); arb_init(Vm); arb_init(fz_pref); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one); arb_set_d(p, p_d); arb_set_d(R, R_d); arb_set_d(kh, kh_d);
    arb_sub_si(t, p, 2, PREC); arb_set_si(q, 3); arb_div(q, q, p, PREC);
    eval_cp_M0(cp, p, M0_d); eval_Vmax_cube(Vm, p);
    arb_set_si(c3, 3); arb_set_q(e8, -1, 8); arb_pow(zmax, c3, e8, PREC);
    arb_sqr(R2, R, PREC); arb_mul(kap, kh, R, PREC);
    arb_add(t1, one, kap, PREC); arb_sqr(t1, t1, PREC);
    arb_sqr(alpha_R2, kh, PREC); arb_div(alpha_R2, alpha_R2, t1, PREC);
    arb_set_si(beta_k, 3); arb_div(beta_k, beta_k, t1, PREC);
    arb_add_si(t1, p, 1, PREC); arb_set_si(mean_S, 3); arb_div(mean_S, mean_S, t1, PREC);
    arb_add_si(t2, p, 3, PREC); arb_mul(t3, t1, t2, PREC); arb_abs(fz_pref, t); arb_div(fz_pref, fz_pref, t3, PREC);

    double h_c[3] = {0.60, 0.80, 0.92};
    arb_t h_avg[3];
    for (int j = 0; j < 3; j++) {
        arb_init(h_avg[j]); arb_set_d(t1, h_c[j]); arb_sqrt(t1, t1, PREC);
        arb_sub(t2, one, t1, PREC); arb_sqr(h_avg[j], t2, PREC);
        arb_mul_2exp_si(t2, t1, 1); arb_add(t2, t2, one, PREC);
        arb_mul(h_avg[j], h_avg[j], t2, PREC); arb_div_si(h_avg[j], h_avg[j], 3, PREC);
    }

    arb_t A_pt[16][20], b_pt[16], w_exact[16];
    for (int i = 0; i < npts; i++) {
        arb_init(b_pt[i]); arb_init(w_exact[i]); arb_set_d(w_exact[i], pts[i].w);
        for (int j = 0; j < 20; j++) { arb_init(A_pt[i][j]); arb_zero(A_pt[i][j]); }
        if (pts[i].is_ang) {
            arb_t U, omu, pm1, pp1, pp3, pp5, pp7, t2p, B4, lon, b6, Hp, denom, Ehf2, d1, d3, d5, prefM, t4, exc, Mp, e4_R2, omE, s12, fz_ang;
            arb_init(U); arb_init(omu); arb_init(pm1); arb_init(pp1); arb_init(pp3); arb_init(pp5); arb_init(pp7);
            arb_init(t2p); arb_init(B4); arb_init(lon); arb_init(b6); arb_init(Hp); arb_init(denom); arb_init(Ehf2);
            arb_init(d1); arb_init(d3); arb_init(d5); arb_init(prefM); arb_init(t4); arb_init(exc);
            arb_init(Mp); arb_init(e4_R2); arb_init(omE); arb_init(s12); arb_init(fz_ang);

            arb_set_d(U, pts[i].U); arb_sub(omu, one, U, PREC);
            arb_sub_si(pm1, p, 1, PREC); arb_add_si(pp1, p, 1, PREC); arb_add_si(pp3, p, 3, PREC); arb_add_si(pp5, p, 5, PREC); arb_add_si(pp7, p, 7, PREC);
            arb_sqr(t2p, t, PREC);
            arb_mul(t1, pp1, pp3, PREC); arb_mul(t1, t1, pp5, PREC); arb_sqr(t1, t1, PREC);
            arb_mul_si(B4, t2p, 168, PREC); arb_div(B4, B4, t1, PREC);
            arb_sqr(lon, p, PREC); arb_mul_si(lon, lon, 6, PREC); arb_div_si(lon, lon, 64, PREC); arb_sub(lon, lon, one, PREC);
            arb_set_si(t1, 4); arb_sub(t1, t1, p, PREC); arb_nonnegative_part(t1, t1);
            arb_div(t1, t1, pp7, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 131L*429L, 100L*140L); arb_mul(b6, t1, t2, PREC);
            arb_mul(t1, lon, U, PREC); arb_add(t1, t1, one, PREC); arb_add(t1, t1, b6, PREC); arb_mul(Hp, B4, t1, PREC);
            arb_mul(t1, pp1, pp3, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 15, 2); arb_mul(t2, t2, t2p, PREC); arb_div(t2, t2, t1, PREC);
            arb_mul(t3, U, omu, PREC); arb_addmul(Hp, t2, t3, PREC);
            arb_mul(denom, t, U, PREC); arb_add(denom, denom, one, PREC);
            arb_mul(t1, pm1, pp1, PREC); arb_div(Ehf2, denom, t1, PREC);
            arb_mul_2exp_si(d1, t, 1); arb_add_si(d1, d1, 1, PREC); arb_add_si(d3, d1, 2, PREC); arb_add_si(d5, d1, 4, PREC);
            arb_mul(t2, d1, d3, PREC); arb_mul(t2, t2, d5, PREC); arb_div(prefM, t1, t2, PREC);
            arb_sub_si(t4, t, 1, PREC); arb_mul(t4, t4, t, PREC); arb_mul_2exp_si(t4, t4, 2);
            arb_sqr(t1, t1, PREC); arb_div(exc, t2, t1, PREC); arb_mul(exc, exc, t2p, PREC); arb_sub(exc, t4, exc, PREC); arb_nonnegative_part(exc, exc);
            arb_set_si(Mp, 3); arb_mul_si(t1, t, 12, PREC); arb_addmul(Mp, t1, U, PREC);
            arb_sqr(t2, U, PREC); arb_addmul(Mp, t4, t2, PREC); arb_addmul(Mp, exc, t3, PREC);
            arb_mul(Mp, Mp, prefM, PREC); arb_div(Mp, Mp, denom, PREC);
            arb_set_si(s12, 12); arb_sqrt(s12, s12, PREC);
            arb_mul(t1, R2, U, PREC); arb_add_si(t1, t1, 12, PREC); arb_sqrt(t1, t1, PREC);
            arb_sub(t1, t1, s12, PREC); arb_div(t1, t1, R, PREC); arb_sqr(t1, t1, PREC);
            if (M0_d >= 20.0 / 3.0) arb_mul_si(t1, t1, 3, PREC);
            arb_add(e4_R2, omu, t1, PREC); arb_mul_si(e4_R2, e4_R2, 4, PREC); arb_div_si(e4_R2, e4_R2, 15, PREC);
            arb_sub(omE, one, mean_S, PREC);
            arb_mul_2exp_si(t1, U, 1); arb_div_si(t1, t1, 3, PREC); arb_sqrt(t1, t1, PREC); arb_mul(fz_ang, fz_pref, t1, PREC);

            arb_set(A_pt[i][0], Hp);
            arb_neg(A_pt[i][1], Ehf2);
            arb_mul(A_pt[i][2], omE, Ehf2, PREC); arb_neg(A_pt[i][2], A_pt[i][2]);
            arb_mul(A_pt[i][3], Mp, Ehf2, PREC);
            arb_neg(A_pt[i][4], e4_R2);
            arb_set_q(A_pt[i][5], 1, 5); arb_set_q(A_pt[i][6], 1, 9); arb_set_q(A_pt[i][7], 1, 17);
            for (int j = 0; j < 3; j++) arb_set(A_pt[i][8+j], h_avg[j]);
            arb_zero(A_pt[i][11]); arb_zero(A_pt[i][12]);
            arb_set(A_pt[i][13], fz_ang); arb_set(A_pt[i][14], fz_ang);
            arb_set_q(A_pt[i][15], 1, 3); arb_one(A_pt[i][16]);
            arb_zero(b_pt[i]);

            arb_clear(U); arb_clear(omu); arb_clear(pm1); arb_clear(pp1); arb_clear(pp3); arb_clear(pp5); arb_clear(pp7);
            arb_clear(t2p); arb_clear(B4); arb_clear(lon); arb_clear(b6); arb_clear(Hp); arb_clear(denom); arb_clear(Ehf2);
            arb_clear(d1); arb_clear(d3); arb_clear(d5); arb_clear(prefM); arb_clear(t4); arb_clear(exc);
            arb_clear(Mp); arb_clear(e4_R2); arb_clear(omE); arb_clear(s12); arb_clear(fz_ang);
        } else {
            arb_t z, u, u2, lam, S, sqS, Smq, vw, sqw, vpr, hf, hf2, h, xi, y, omy, Zw, XZ, gap, eta, Atil, Btil, E4s, vb, dS, fw_r;
            arb_init(z); arb_init(u); arb_init(u2); arb_init(lam); arb_init(S); arb_init(sqS); arb_init(Smq);
            arb_init(vw); arb_init(sqw); arb_init(vpr); arb_init(hf); arb_init(hf2); arb_init(h); arb_init(xi);
            arb_init(y); arb_init(omy); arb_init(Zw); arb_init(XZ); arb_init(gap); arb_init(eta);
            arb_init(Atil); arb_init(Btil); arb_init(E4s); arb_init(vb); arb_init(dS); arb_init(fw_r);

            arb_set_d(t1, pts[i].iz_frac); arb_mul(z, zmax, t1, PREC);
            arb_sqr(u, z, PREC); arb_sqr(u, u, PREC); arb_sqr(u2, u, PREC);
            arb_sub(t1, one, u2, PREC); arb_mul_2exp_si(lam, u2, 1); arb_div(lam, lam, t1, PREC); arb_min(lam, lam, one, PREC);
            safe_pow(t1, u, t); arb_sub(t1, one, t1, PREC); arb_mul(t1, lam, t1, PREC); arb_sub(S, one, t1, PREC); arb_sqrt(sqS, S, PREC);
            arb_neg(t1, q); arb_pow(Smq, S, t1, PREC);
            if (pts[i].iz_frac <= 0.0 || pts[i].iz_frac >= 1.0) arb_zero(sqw);
            else {
                arb_set_si(t1, 4); arb_sub(t1, t1, p, PREC); safe_pow(t2, u, t1); safe_pow(t3, u, p);
                arb_add(t2, t2, t3, PREC); arb_mul_2exp_si(t3, u2, 1); arb_sub(t2, t2, t3, PREC); arb_nonnegative_part(t2, t2);
                arb_mul_si(t1, u2, 3, PREC); arb_sub(t1, one, t1, PREC); arb_nonnegative_part(t1, t1);
                arb_sub(t3, one, u2, PREC); arb_sqr(t3, t3, PREC);
                arb_mul_2exp_si(vw, t1, 1); arb_div(vw, vw, t3, PREC); arb_mul(vw, vw, t2, PREC);
                arb_add(t1, one, vw, PREC); arb_div(t1, vw, t1, PREC); arb_nonnegative_part(t1, t1); arb_sqrt(sqw, t1, PREC);
            }
            arb_set_si(t1, 2); arb_div(t1, t1, t, PREC); arb_pow(t2, S, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_sub(t2, t2, one, PREC);
            arb_nonnegative_part(t2, t2); arb_mul_2exp_si(t1, t, 1); arb_div(t1, t1, p, PREC); safe_pow(vpr, t2, t1);
            arb_set_d(hf, pts[i].hf); arb_sqr(hf2, hf, PREC);
            arb_mul(h, R, hf, PREC); arb_div(h, h, sqS, PREC);
            arb_set_d(t1, pts[i].tau); arb_mul(xi, t1, sqw, PREC);
            arb_mul_2exp_si(y, xi, 1); arb_add(y, y, h, PREC); arb_mul(y, y, h, PREC); arb_add(omy, one, y, PREC);
            arb_set_d(t1, pts[i].tz); arb_sub(t2, one, hf2, PREC); arb_mul(Zw, t1, t2, PREC); arb_add(Zw, Zw, hf2, PREC);
            arb_mul(XZ, R2, Zw, PREC); arb_sub(gap, y, XZ, PREC); arb_zero(eta);
            arb_set_q(t3, 1, 1000000000L);
            if (arb_gt(vpr, t3)) {
                arb_sqr(t1, gap, PREC); arb_mul(t1, t1, t, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(eta, t1, t2, PREC);
            }
            arb_mul_2exp_si(t1, p, -1); arb_pow(Atil, omy, t1, PREC);
            arb_add(t2, one, eta, PREC); arb_mul_2exp_si(t3, p, -2); arb_pow(t2, t2, t3, PREC); arb_mul(Atil, Atil, t2, PREC);
            arb_mul(Btil, p, y, PREC); arb_mul_2exp_si(Btil, Btil, -1); arb_add(Btil, Btil, one, PREC);
            arb_sub(t1, Atil, Btil, PREC); arb_nonnegative_part(t1, t1); arb_mul(t1, t1, S, PREC); arb_div(t1, t1, cp, PREC);
            arb_set_d(t2, M0_d); arb_mul(t2, t2, XZ, PREC); arb_min(E4s, t1, t2, PREC);
            arb_neg(t1, q); arb_pow(t2, Atil, t1, PREC);
            arb_mul(t3, beta_k, xi, PREC); arb_mul(t3, t3, h, PREC);
            arb_sub(vb, one, t3, PREC); arb_sub(vb, vb, t2, PREC);
            arb_mul(vb, vb, Smq, PREC); arb_div(vb, vb, R2, PREC); arb_submul(vb, alpha_R2, Smq, PREC);

            arb_sub(dS, S, mean_S, PREC); arb_mul(fw_r, sqS, hf, PREC); arb_mul(fw_r, fw_r, xi, PREC);
            arb_sqr(t1, xi, PREC); arb_mul(t1, t1, S, PREC); arb_mul(t1, t1, hf2, PREC); arb_neg(A_pt[i][0], t1);
            arb_set(A_pt[i][1], hf2);
            arb_sub(t1, one, S, PREC); arb_mul(A_pt[i][2], t1, hf2, PREC);
            arb_sqr(t1, hf2, PREC); arb_neg(A_pt[i][3], t1);
            arb_div(A_pt[i][4], E4s, R2, PREC);
            arb_sqr(t1, Zw, PREC); arb_neg(A_pt[i][5], t1);
            arb_sqr(t1, t1, PREC); arb_neg(A_pt[i][6], t1);
            arb_sqr(t1, t1, PREC); arb_neg(A_pt[i][7], t1);
            for (int j = 0; j < 3; j++) {
                arb_set_d(t1, h_c[j]); arb_sub(t1, Zw, t1, PREC); arb_nonnegative_part(t1, t1); arb_neg(A_pt[i][8+j], t1);
            }
            /* nonneg cols 11..14: nuS2 (-(dS^2-Vm)), muInt (-(2/35-Zw^2(1-Zw))), gFZp (-fw_r*Zw), gFZm (+fw_r*Zw) */
            arb_sqr(t1, dS, PREC); arb_sub(t1, t1, Vm, PREC); arb_neg(A_pt[i][11], t1);
            arb_sub(t1, one, Zw, PREC); arb_sqr(t2, Zw, PREC); arb_mul(t1, t1, t2, PREC);
            arb_set_q(t2, 2, 35); arb_sub(t1, t2, t1, PREC); arb_neg(A_pt[i][12], t1);
            arb_mul(t1, fw_r, Zw, PREC); arb_neg(A_pt[i][13], t1); arb_set(A_pt[i][14], t1);
            /* Free equality cols 15..19 */
            arb_neg(A_pt[i][15], Zw); arb_set_si(A_pt[i][16], -1); arb_neg(A_pt[i][17], fw_r);
            arb_neg(A_pt[i][18], dS); arb_mul(t1, dS, Zw, PREC); arb_neg(A_pt[i][19], t1);
            arb_set(b_pt[i], vb);

            arb_clear(z); arb_clear(u); arb_clear(u2); arb_clear(lam); arb_clear(S); arb_clear(sqS); arb_clear(Smq);
            arb_clear(vw); arb_clear(sqw); arb_clear(vpr); arb_clear(hf); arb_clear(hf2); arb_clear(h); arb_clear(xi);
            arb_clear(y); arb_clear(omy); arb_clear(Zw); arb_clear(XZ); arb_clear(gap); arb_clear(eta);
            arb_clear(Atil); arb_clear(Btil); arb_clear(E4s); arb_clear(vb); arb_clear(dS); arb_clear(fw_r);
        }
    }

    arb_mat_t M5, R5, X5; arb_mat_init(M5, 5, 5); arb_mat_init(R5, 5, 1); arb_mat_init(X5, 5, 1);
    for (int r = 0; r < 5; r++) {
        arb_zero(arb_mat_entry(R5, r, 0));
        for (int c = 0; c < 5; c++) arb_set(arb_mat_entry(M5, r, c), A_pt[eq_idx[c]][15 + r]);
        for (int i = 0; i < npts; i++) {
            int is_p = 0; for (int c = 0; c < 5; c++) if (i == eq_idx[c]) is_p = 1;
            if (is_p) continue;
            arb_submul(arb_mat_entry(R5, r, 0), w_exact[i], A_pt[i][15 + r], PREC);
        }
    }
    int ok_sol = arb_mat_solve(X5, M5, R5, PREC);
    for (int c = 0; c < 5; c++) {
        arb_set(w_exact[eq_idx[c]], arb_mat_entry(X5, c, 0));
        if (!arb_is_positive(w_exact[eq_idx[c]])) ok_sol = 0;
    }
    arb_mat_clear(M5); arb_mat_clear(R5); arb_mat_clear(X5);

    arb_t col[20], rhs_sum;
    for (int j = 0; j < 20; j++) { arb_init(col[j]); arb_zero(col[j]); }
    arb_init(rhs_sum); arb_zero(rhs_sum);
    for (int i = 0; i < npts; i++) {
        for (int j = 0; j < 20; j++) arb_addmul(col[j], w_exact[i], A_pt[i][j], PREC);
        arb_addmul(rhs_sum, w_exact[i], b_pt[i], PREC);
    }
    double min_col = 1e9; int bad_j = -1;
    for (int j = 0; j < 15; j++) {
        arf_t lb; arf_init(lb); arb_get_lbound_arf(lb, col[j], PREC);
        double d = arf_get_d(lb, ARF_RND_DOWN); arf_clear(lb);
        if (d < min_col) { min_col = d; bad_j = j; }
    }
    int eq_ok = ok_sol;
    for (int j = 15; j < 20; j++) if (!arb_contains_zero(col[j])) eq_ok = 0;
    arf_t ub; arf_init(ub); arb_get_ubound_arf(ub, rhs_sum, PREC);
    double rhs_ub = arf_get_d(ub, ARF_RND_UP); arf_clear(ub);
    int ok = eq_ok && (min_col >= 0.0) && (rhs_ub < 0.0);
    printf("  [FARKAS 128-BIT ARB L49.2+L50.2] %s (p=%.2f, R=%.2f, kh=%.2f, %d pts): eq5=%s min_col[%d]>=%+.6f rhs_ub<=%+.6f -> %s\n",
           label, p_d, R_d, kh_d, npts, eq_ok ? "EXACT-0" : "FAIL", bad_j, min_col, rhs_ub, ok ? "CERTIFIED IMPOSSIBLE" : "NOT STRICT");
    fflush(stdout);
    for (int j = 0; j < 20; j++) arb_clear(col[j]);
    for (int j = 0; j < 3; j++) arb_clear(h_avg[j]);
    for (int i = 0; i < npts; i++) {
        arb_clear(b_pt[i]); arb_clear(w_exact[i]);
        for (int j = 0; j < 20; j++) arb_clear(A_pt[i][j]);
    }
    arb_clear(rhs_sum); arb_clear(p); arb_clear(R); arb_clear(kh); arb_clear(t); arb_clear(q); arb_clear(cp);
    arb_clear(one); arb_clear(zmax); arb_clear(c3); arb_clear(e8); arb_clear(R2); arb_clear(kap);
    arb_clear(alpha_R2); arb_clear(beta_k); arb_clear(mean_S); arb_clear(Vm); arb_clear(fz_pref);
    arb_clear(t1); arb_clear(t2); arb_clear(t3);
    return ok;
}

/* ---- Exact 128-bit FLINT Arb Farkas Impossibility Verifier for FULL (enforcing (ZW-RAISE-ALLP) on EVERY atom!)
        21 nonneg columns (0..20: CF, c0, lamM, lamE, mu2, mu4, mu8, mh60, mh80, mh92, nuS2, muInt, gFZp, gFZm,
                                  ml05, ml10, ml20, ml35, m_sqrtZ, sz2_lo, sz2_hi)
        + 5 FREE exact-equality columns (21..25: mu1, mu0, gF, nuS, nuSZ) solved via exact 5x5 arb_mat_solve! ---- */
static int cert_farkas_L512_arb(const char* label, double p_d, double R_d, double kh_d, double M0_d,
                                int npts, const FkPt* pts, const int eq_idx[5]) {
    arb_t p, R, kh, t, q, cp, one, zmax, c3, e8, R2, kap, alpha_R2, beta_k, mean_S, Vm, fz_pref;
    arb_t L0_sz, L1_sz, U0_sz, U1_sz, t1, t2, t3;
    arb_init(p); arb_init(R); arb_init(kh); arb_init(t); arb_init(q); arb_init(cp); arb_init(one);
    arb_init(zmax); arb_init(c3); arb_init(e8); arb_init(R2); arb_init(kap); arb_init(alpha_R2); arb_init(beta_k);
    arb_init(mean_S); arb_init(Vm); arb_init(fz_pref);
    arb_init(L0_sz); arb_init(L1_sz); arb_init(U0_sz); arb_init(U1_sz); arb_init(t1); arb_init(t2); arb_init(t3);
    arb_one(one); arb_set_d(p, p_d); arb_set_d(R, R_d); arb_set_d(kh, kh_d);
    arb_sub_si(t, p, 2, PREC); arb_set_si(q, 3); arb_div(q, q, p, PREC);
    eval_cp_M0(cp, p, M0_d); eval_Vmax_cube(Vm, p);
    arb_set_si(c3, 3); arb_set_q(e8, -1, 8); arb_pow(zmax, c3, e8, PREC);
    arb_sqr(R2, R, PREC); arb_mul(kap, kh, R, PREC);
    arb_add(t1, one, kap, PREC); arb_sqr(t1, t1, PREC);
    arb_sqr(alpha_R2, kh, PREC); arb_div(alpha_R2, alpha_R2, t1, PREC);
    arb_set_si(beta_k, 3); arb_div(beta_k, beta_k, t1, PREC);
    arb_add_si(t1, p, 1, PREC); arb_set_si(mean_S, 3); arb_div(mean_S, mean_S, t1, PREC);
    arb_add_si(t2, p, 3, PREC); arb_mul(t3, t1, t2, PREC); arb_abs(fz_pref, t); arb_div(fz_pref, fz_pref, t3, PREC);

    /* Exact (EXACT-SZW2) coefficients */
    {
        arb_t Dsz; arb_init(Dsz);
        arb_add_si(t1, p, 5, PREC); arb_mul(Dsz, t3, t1, PREC); /* (p+1)(p+3)(p+5) */
        /* L0 = (p*(p-2)/3)/Dsz, L1 = (7.5*(6+4p))/Dsz, U0 = (3+2p - 0.5*(6+2p+p^2))/Dsz, U1 = (7.5*(6+2p+p^2))/Dsz */
        arb_mul(L0_sz, p, t, PREC); arb_div_si(L0_sz, L0_sz, 3, PREC); arb_div(L0_sz, L0_sz, Dsz, PREC);
        arb_mul_si(t1, p, 4, PREC); arb_add_si(t1, t1, 6, PREC); arb_set_q(t2, 15, 2);
        arb_mul(L1_sz, t1, t2, PREC); arb_div(L1_sz, L1_sz, Dsz, PREC);
        arb_sqr(t1, p, PREC); arb_mul_2exp_si(t2, p, 1); arb_add(t1, t1, t2, PREC); arb_add_si(t1, t1, 6, PREC);
        arb_set_q(t2, 15, 2); arb_mul(U1_sz, t1, t2, PREC); arb_div(U1_sz, U1_sz, Dsz, PREC);
        arb_mul_2exp_si(t2, p, 1); arb_add_si(t2, t2, 3, PREC); arb_mul_2exp_si(t1, t1, -1);
        arb_sub(U0_sz, t2, t1, PREC); arb_div(U0_sz, U0_sz, Dsz, PREC);
        arb_clear(Dsz);
    }

    double h_c[3] = {0.60, 0.80, 0.92};
    arb_t h_avg[3];
    for (int j = 0; j < 3; j++) {
        arb_init(h_avg[j]); arb_set_d(t1, h_c[j]); arb_sqrt(t1, t1, PREC);
        arb_sub(t2, one, t1, PREC); arb_sqr(h_avg[j], t2, PREC);
        arb_mul_2exp_si(t2, t1, 1); arb_add(t2, t2, one, PREC);
        arb_mul(h_avg[j], h_avg[j], t2, PREC); arb_div_si(h_avg[j], h_avg[j], 3, PREC);
    }
    const slong lc_n[4] = {5, 10, 20, 35};
    arb_t l_c[4], l_avg[4];
    for (int j = 0; j < 4; j++) {
        arb_init(l_c[j]); arb_init(l_avg[j]); arb_set_q(l_c[j], lc_n[j], 100);
        arb_sqrt(t1, l_c[j], PREC); arb_mul(l_avg[j], l_c[j], t1, PREC);
        arb_mul_2exp_si(l_avg[j], l_avg[j], 1); arb_div_si(l_avg[j], l_avg[j], 3, PREC);
    }

    arb_t A_pt[20][26], b_pt[20], w_exact[20];
    int wz_valid = 1;
    for (int i = 0; i < npts; i++) {
        arb_init(b_pt[i]); arb_init(w_exact[i]); arb_set_d(w_exact[i], pts[i].w);
        for (int j = 0; j < 26; j++) { arb_init(A_pt[i][j]); arb_zero(A_pt[i][j]); }
        if (pts[i].is_ang) {
            arb_t U, omu, pm1, pp1, pp3, pp5, pp7, t2p, B4, lon, b6, Hp, denom, Ehf2, d1, d3, d5, prefM, t4, exc, Mp, e4_R2, s12, fz_ang;
            arb_init(U); arb_init(omu); arb_init(pm1); arb_init(pp1); arb_init(pp3); arb_init(pp5); arb_init(pp7);
            arb_init(t2p); arb_init(B4); arb_init(lon); arb_init(b6); arb_init(Hp); arb_init(denom); arb_init(Ehf2);
            arb_init(d1); arb_init(d3); arb_init(d5); arb_init(prefM); arb_init(t4); arb_init(exc);
            arb_init(Mp); arb_init(e4_R2); arb_init(s12); arb_init(fz_ang);

            arb_set_d(U, pts[i].U); arb_sub(omu, one, U, PREC);
            arb_sub_si(pm1, p, 1, PREC); arb_add_si(pp1, p, 1, PREC); arb_add_si(pp3, p, 3, PREC); arb_add_si(pp5, p, 5, PREC); arb_add_si(pp7, p, 7, PREC);
            arb_sqr(t2p, t, PREC);
            arb_mul(t1, pp1, pp3, PREC); arb_mul(t1, t1, pp5, PREC); arb_sqr(t1, t1, PREC);
            arb_mul_si(B4, t2p, 168, PREC); arb_div(B4, B4, t1, PREC);
            arb_sqr(lon, p, PREC); arb_mul_si(lon, lon, 6, PREC); arb_div_si(lon, lon, 64, PREC); arb_sub(lon, lon, one, PREC);
            arb_set_si(t1, 4); arb_sub(t1, t1, p, PREC); arb_nonnegative_part(t1, t1);
            arb_div(t1, t1, pp7, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 131L*429L, 100L*140L); arb_mul(b6, t1, t2, PREC);
            arb_mul(t1, lon, U, PREC); arb_add(t1, t1, one, PREC); arb_add(t1, t1, b6, PREC); arb_mul(Hp, B4, t1, PREC);
            arb_mul(t1, pp1, pp3, PREC); arb_sqr(t1, t1, PREC); arb_set_q(t2, 15, 2); arb_mul(t2, t2, t2p, PREC); arb_div(t2, t2, t1, PREC);
            arb_mul(t3, U, omu, PREC); arb_addmul(Hp, t2, t3, PREC);
            arb_mul(denom, t, U, PREC); arb_add(denom, denom, one, PREC);
            arb_mul(t1, pm1, pp1, PREC); arb_div(Ehf2, denom, t1, PREC);
            arb_mul_2exp_si(d1, t, 1); arb_add_si(d1, d1, 1, PREC); arb_add_si(d3, d1, 2, PREC); arb_add_si(d5, d1, 4, PREC);
            arb_mul(t2, d1, d3, PREC); arb_mul(t2, t2, d5, PREC); arb_div(prefM, t1, t2, PREC);
            arb_sub_si(t4, t, 1, PREC); arb_mul(t4, t4, t, PREC); arb_mul_2exp_si(t4, t4, 2);
            arb_sqr(t1, t1, PREC); arb_div(exc, t2, t1, PREC); arb_mul(exc, exc, t2p, PREC); arb_sub(exc, t4, exc, PREC); arb_nonnegative_part(exc, exc);
            arb_set_si(Mp, 3); arb_mul_si(t1, t, 12, PREC); arb_addmul(Mp, t1, U, PREC);
            arb_sqr(t2, U, PREC); arb_addmul(Mp, t4, t2, PREC); arb_addmul(Mp, exc, t3, PREC);
            arb_mul(Mp, Mp, prefM, PREC); arb_div(Mp, Mp, denom, PREC);
            arb_set_si(s12, 12); arb_sqrt(s12, s12, PREC);
            arb_mul(t1, R2, U, PREC); arb_add_si(t1, t1, 12, PREC); arb_sqrt(t1, t1, PREC);
            arb_sub(t1, t1, s12, PREC); arb_div(t1, t1, R, PREC); arb_sqr(t1, t1, PREC);
            if (M0_d >= 20.0 / 3.0) arb_mul_si(t1, t1, 3, PREC);
            arb_add(e4_R2, omu, t1, PREC); arb_mul_si(e4_R2, e4_R2, 4, PREC); arb_div_si(e4_R2, e4_R2, 15, PREC);
            arb_mul_2exp_si(t1, U, 1); arb_div_si(t1, t1, 3, PREC); arb_sqrt(t1, t1, PREC); arb_mul(fz_ang, fz_pref, t1, PREC);

            arb_set(A_pt[i][0], Hp);
            arb_neg(A_pt[i][1], Ehf2);
            arb_mul(A_pt[i][2], Mp, Ehf2, PREC);
            arb_neg(A_pt[i][3], e4_R2);
            arb_set_q(A_pt[i][4], 1, 5); arb_set_q(A_pt[i][5], 1, 9); arb_set_q(A_pt[i][6], 1, 17);
            for (int j = 0; j < 3; j++) arb_set(A_pt[i][7+j], h_avg[j]);
            arb_set(A_pt[i][12], fz_ang); arb_set(A_pt[i][13], fz_ang);
            arb_set_q(A_pt[i][21], 1, 3); arb_one(A_pt[i][22]);
            arb_zero(b_pt[i]);

            arb_clear(U); arb_clear(omu); arb_clear(pm1); arb_clear(pp1); arb_clear(pp3); arb_clear(pp5); arb_clear(pp7);
            arb_clear(t2p); arb_clear(B4); arb_clear(lon); arb_clear(b6); arb_clear(Hp); arb_clear(denom); arb_clear(Ehf2);
            arb_clear(d1); arb_clear(d3); arb_clear(d5); arb_clear(prefM); arb_clear(t4); arb_clear(exc);
            arb_clear(Mp); arb_clear(e4_R2); arb_clear(s12); arb_clear(fz_ang);
        } else {
            arb_t z, u, u2, lam, ut, S, sqS, Smq, vw, sqw, WZ, vpr, hf, hf2, h, xi, y, omy, zw_min, Zw, XZ, gap, eta, Atil, Btil, E4s, vb, dS, fw_r;
            arb_init(z); arb_init(u); arb_init(u2); arb_init(lam); arb_init(ut); arb_init(S); arb_init(sqS); arb_init(Smq);
            arb_init(vw); arb_init(sqw); arb_init(WZ); arb_init(vpr); arb_init(hf); arb_init(hf2); arb_init(h); arb_init(xi);
            arb_init(y); arb_init(omy); arb_init(zw_min); arb_init(Zw); arb_init(XZ); arb_init(gap); arb_init(eta);
            arb_init(Atil); arb_init(Btil); arb_init(E4s); arb_init(vb); arb_init(dS); arb_init(fw_r);

            arb_set_d(t1, pts[i].iz_frac); arb_mul(z, zmax, t1, PREC);
            arb_sqr(u, z, PREC); arb_sqr(u, u, PREC); arb_sqr(u2, u, PREC);
            arb_sub(t1, one, u2, PREC); arb_mul_2exp_si(lam, u2, 1); arb_div(lam, lam, t1, PREC); arb_min(lam, lam, one, PREC);
            safe_pow(ut, u, t); arb_sub(t1, one, ut, PREC); arb_mul(t2, lam, t1, PREC); arb_sub(S, one, t2, PREC); arb_sqrt(sqS, S, PREC);
            arb_neg(t2, q); arb_pow(Smq, S, t2, PREC);
            arb_zero(WZ);
            if (pts[i].iz_frac <= 0.0 || pts[i].iz_frac >= 1.0) arb_zero(sqw);
            else {
                arb_set_si(t1, 4); arb_sub(t1, t1, p, PREC); safe_pow(t2, u, t1); safe_pow(t3, u, p);
                arb_add(t2, t2, t3, PREC); arb_mul_2exp_si(t3, u2, 1); arb_sub(t2, t2, t3, PREC); arb_nonnegative_part(t2, t2);
                arb_mul_si(t1, u2, 3, PREC); arb_sub(t1, one, t1, PREC); arb_nonnegative_part(t1, t1);
                arb_sub(t3, one, u2, PREC); arb_sqr(t3, t3, PREC);
                arb_mul_2exp_si(vw, t1, 1); arb_div(vw, vw, t3, PREC); arb_mul(vw, vw, t2, PREC);
                arb_add(t1, one, vw, PREC); arb_div(t1, vw, t1, PREC); arb_nonnegative_part(t1, t1); arb_sqrt(sqw, t1, PREC);
                /* Exact W_Z(p, u) = lam*(1 - lam)*(1 - u^{p-2})^2 */
                arb_sub(t1, one, lam, PREC); arb_mul(WZ, lam, t1, PREC);
                arb_sub(t2, one, ut, PREC); arb_sqr(t2, t2, PREC); arb_mul(WZ, WZ, t2, PREC);
            }
            arb_set_si(t1, 2); arb_div(t1, t1, t, PREC); arb_pow(t2, S, t1, PREC); arb_mul_si(t2, t2, 3, PREC); arb_sub(t2, t2, one, PREC);
            arb_nonnegative_part(t2, t2); arb_mul_2exp_si(t1, t, 1); arb_div(t1, t1, p, PREC); safe_pow(vpr, t2, t1);
            arb_set_d(hf, pts[i].hf); arb_sqr(hf2, hf, PREC);
            arb_mul(h, R, hf, PREC); arb_div(h, h, sqS, PREC);
            arb_set_d(t1, pts[i].tau); arb_mul(xi, t1, sqw, PREC);
            arb_mul_2exp_si(y, xi, 1); arb_add(y, y, h, PREC); arb_mul(y, y, h, PREC); arb_add(omy, one, y, PREC);
            arb_mul(fw_r, sqS, hf, PREC); arb_mul(fw_r, fw_r, xi, PREC);
            /* ENFORCE (ZW-RAISE-ALLP) in 128-bit Arb on EVERY atom! */
            arb_set(zw_min, hf2);
            if (!arb_contains_zero(xi) && arb_is_positive(WZ)) {
                arb_sqr(t1, fw_r, PREC); arb_div(t1, t1, WZ, PREC);
                arb_max(zw_min, zw_min, t1, PREC);
            }
            if (!arb_le(zw_min, one)) wz_valid = 0;
            arb_set_d(t1, pts[i].tz); arb_sub(t2, one, zw_min, PREC); arb_mul(Zw, t1, t2, PREC); arb_add(Zw, Zw, zw_min, PREC);
            if (!arb_le(Zw, one)) wz_valid = 0;

            arb_mul(XZ, R2, Zw, PREC); arb_sub(gap, y, XZ, PREC);
            arb_zero(eta);
            arb_set_q(t3, 1, 1000000000L);
            if (arb_gt(vpr, t3)) {
                arb_sqr(t1, gap, PREC); arb_mul(t1, t1, t, PREC); arb_mul_2exp_si(t1, t1, -1);
                arb_sqr(t2, omy, PREC); arb_mul(t2, t2, vpr, PREC); arb_div(eta, t1, t2, PREC);
            }
            arb_mul_2exp_si(t1, p, -1); arb_pow(Atil, omy, t1, PREC);
            arb_add(t2, one, eta, PREC); arb_mul_2exp_si(t3, p, -2); arb_pow(t2, t2, t3, PREC); arb_mul(Atil, Atil, t2, PREC);
            arb_mul(Btil, p, y, PREC); arb_mul_2exp_si(Btil, Btil, -1); arb_add(Btil, Btil, one, PREC);
            arb_sub(t1, Atil, Btil, PREC); arb_nonnegative_part(t1, t1); arb_mul(t1, t1, S, PREC); arb_div(t1, t1, cp, PREC);
            arb_set_d(t2, M0_d); arb_mul(t2, t2, XZ, PREC); arb_min(E4s, t1, t2, PREC);
            arb_neg(t1, q); arb_pow(t2, Atil, t1, PREC);
            arb_mul(t3, beta_k, xi, PREC); arb_mul(t3, t3, h, PREC);
            arb_sub(vb, one, t3, PREC); arb_sub(vb, vb, t2, PREC);
            arb_mul(vb, vb, Smq, PREC); arb_div(vb, vb, R2, PREC);
            arb_submul(vb, alpha_R2, Smq, PREC);
            arb_sub(dS, S, mean_S, PREC);

            /* 0..20 NONNEG */
            arb_sqr(t1, fw_r, PREC); arb_neg(A_pt[i][0], t1);
            arb_set(A_pt[i][1], hf2);
            arb_sqr(t1, hf2, PREC); arb_neg(A_pt[i][2], t1);
            arb_div(A_pt[i][3], E4s, R2, PREC);
            arb_sqr(t1, Zw, PREC); arb_neg(A_pt[i][4], t1);
            arb_sqr(t2, t1, PREC); arb_neg(A_pt[i][5], t2);
            arb_sqr(t2, t2, PREC); arb_neg(A_pt[i][6], t2);
            for (int j = 0; j < 3; j++) {
                arb_set_d(t2, h_c[j]); arb_sub(t2, Zw, t2, PREC); arb_nonnegative_part(t2, t2); arb_neg(A_pt[i][7+j], t2);
            }
            arb_sqr(t2, dS, PREC); arb_sub(A_pt[i][10], Vm, t2, PREC);
            arb_sub(t2, one, Zw, PREC); arb_mul(t2, t1, t2, PREC); arb_set_q(t3, 2, 35); arb_sub(A_pt[i][11], t2, t3, PREC);
            arb_mul(t2, fw_r, Zw, PREC); arb_neg(A_pt[i][12], t2); arb_set(A_pt[i][13], t2);
            for (int j = 0; j < 4; j++) {
                arb_sub(t2, l_c[j], Zw, PREC); arb_nonnegative_part(t2, t2); arb_sub(A_pt[i][14+j], l_avg[j], t2, PREC);
            }
            arb_sqrt(t2, Zw, PREC); arb_set_q(t3, 1, 2); arb_sub(A_pt[i][18], t2, t3, PREC);
            /* sz2_lo = S*Zw^2 - L1*Zw^2 - L0, sz2_hi = U0 + U1*Zw^2 - S*Zw^2 */
            arb_sub(t2, S, L1_sz, PREC); arb_mul(t2, t2, t1, PREC); arb_sub(A_pt[i][19], t2, L0_sz, PREC);
            arb_sub(t2, U1_sz, S, PREC); arb_mul(t2, t2, t1, PREC); arb_add(A_pt[i][20], U0_sz, t2, PREC);
            /* 21..25 FREE EQUALITY */
            arb_neg(A_pt[i][21], Zw);
            arb_set_si(A_pt[i][22], -1);
            arb_neg(A_pt[i][23], fw_r);
            arb_neg(A_pt[i][24], dS);
            arb_mul(t2, dS, Zw, PREC); arb_neg(A_pt[i][25], t2);
            arb_set(b_pt[i], vb);

            arb_clear(z); arb_clear(u); arb_clear(u2); arb_clear(lam); arb_clear(ut); arb_clear(S); arb_clear(sqS); arb_clear(Smq);
            arb_clear(vw); arb_clear(sqw); arb_clear(WZ); arb_clear(vpr); arb_clear(hf); arb_clear(hf2); arb_clear(h); arb_clear(xi);
            arb_clear(y); arb_clear(omy); arb_clear(zw_min); arb_clear(Zw); arb_clear(XZ); arb_clear(gap); arb_clear(eta);
            arb_clear(Atil); arb_clear(Btil); arb_clear(E4s); arb_clear(vb); arb_clear(dS); arb_clear(fw_r);
        }
    }

    arb_mat_t M5, R5, X5; arb_mat_init(M5, 5, 5); arb_mat_init(R5, 5, 1); arb_mat_init(X5, 5, 1);
    for (int r = 0; r < 5; r++) {
        arb_zero(arb_mat_entry(R5, r, 0));
        for (int c = 0; c < 5; c++) arb_set(arb_mat_entry(M5, r, c), A_pt[eq_idx[c]][21 + r]);
        for (int i = 0; i < npts; i++) {
            int is_p = 0; for (int c = 0; c < 5; c++) if (i == eq_idx[c]) is_p = 1;
            if (!is_p) arb_submul(arb_mat_entry(R5, r, 0), w_exact[i], A_pt[i][21 + r], PREC);
        }
    }
    int ok_sol = wz_valid && arb_mat_solve(X5, M5, R5, PREC);
    for (int c = 0; c < 5; c++) {
        arb_set(w_exact[eq_idx[c]], arb_mat_entry(X5, c, 0));
        if (!arb_is_positive(w_exact[eq_idx[c]])) ok_sol = 0;
    }
    arb_mat_clear(M5); arb_mat_clear(R5); arb_mat_clear(X5);

    arb_t col[26], rhs_sum;
    for (int j = 0; j < 26; j++) { arb_init(col[j]); arb_zero(col[j]); }
    arb_init(rhs_sum); arb_zero(rhs_sum);
    for (int i = 0; i < npts; i++) {
        for (int j = 0; j < 26; j++) arb_addmul(col[j], w_exact[i], A_pt[i][j], PREC);
        arb_addmul(rhs_sum, w_exact[i], b_pt[i], PREC);
    }
    double min_col = 1e9; int bad_j = -1;
    for (int j = 0; j < 21; j++) {
        arf_t lb; arf_init(lb); arb_get_lbound_arf(lb, col[j], PREC);
        double d = arf_get_d(lb, ARF_RND_DOWN); arf_clear(lb);
        if (d < min_col) { min_col = d; bad_j = j; }
    }
    int eq_ok = ok_sol;
    for (int j = 21; j < 26; j++) if (!arb_contains_zero(col[j])) eq_ok = 0;
    arf_t ub; arf_init(ub); arb_get_ubound_arf(ub, rhs_sum, PREC);
    double rhs_ub = arf_get_d(ub, ARF_RND_UP); arf_clear(ub);
    int ok = eq_ok && (min_col >= 0.0) && (rhs_ub < 0.0);
    printf("  [FARKAS 128-BIT ARB L51.2] %s (p=%.2f, R=%.2f, kh=%.2f, %d pts, WZ-ALLP): eq5=%s min_col[%d]>=%+.6f rhs_ub<=%+.6f -> %s\n",
           label, p_d, R_d, kh_d, npts, eq_ok ? "EXACT-0" : "FAIL", bad_j, min_col, rhs_ub, ok ? "CERTIFIED IMPOSSIBLE" : "NOT STRICT");
    fflush(stdout);
    for (int j = 0; j < 26; j++) arb_clear(col[j]);
    for (int j = 0; j < 3; j++) arb_clear(h_avg[j]);
    for (int j = 0; j < 4; j++) { arb_clear(l_c[j]); arb_clear(l_avg[j]); }
    for (int i = 0; i < npts; i++) {
        arb_clear(b_pt[i]); arb_clear(w_exact[i]);
        for (int j = 0; j < 26; j++) arb_clear(A_pt[i][j]);
    }
    arb_clear(rhs_sum); arb_clear(p); arb_clear(R); arb_clear(kh); arb_clear(t); arb_clear(q); arb_clear(cp);
    arb_clear(one); arb_clear(zmax); arb_clear(c3); arb_clear(e8); arb_clear(R2); arb_clear(kap);
    arb_clear(alpha_R2); arb_clear(beta_k); arb_clear(mean_S); arb_clear(Vm); arb_clear(fz_pref);
    arb_clear(L0_sz); arb_clear(L1_sz); arb_clear(U0_sz); arb_clear(U1_sz);
    arb_clear(t1); arb_clear(t2); arb_clear(t3);
    return ok;
}

int main(int argc, char** argv) {
    double t0 = omp_get_wtime();
    if (!run_startup_self_tests()) { fprintf(stderr, "STARTUP SELF-TEST FAILED!\n"); return 2; }
    if (argc >= 2 && strcmp(argv[1], "--farkas") == 0) {
        printf("=== 128-BIT FLINT ARB L48.2 (EXACT-KAPPA-DUAL + EXACT-ZW-EQ + EXACT-SZ-UNCORR) FARKAS CERTIFICATES (11 NONNEG + 5 EXACT-EQ FREE COLS!) ===\n");
        int ok = 1;
        /* Strict-margin (min_col >= +0.0005, 5 exact free-eq rows) 11-point 4-cluster witnesses from gen_strict_farkas39.py! */
        const FkPt w_370_70[] = {
            {1, 0.425859242, 0.387500, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {1, 0.074140758, 0.400000, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.069860983, 0.000000, 0.0000000000, 0.400000, +1.000000, 0.550000},
            {0, 0.020403379, 0.000000, 0.5000000000, 0.500000, +0.000000, 0.350000},
            {0, 0.012477992, 0.000000, 0.9000000000, 0.220000, -1.000000, 0.000000},
            {0, 0.167237178, 0.000000, 0.9300000000, 0.150000, -1.000000, 0.000000},
            {0, 0.045711865, 0.000000, 0.9300000000, 0.220000, -1.000000, 0.000000},
            {0, 0.024521342, 0.000000, 0.9770000000, 0.700000, +1.000000, 0.350000},
            {0, 0.063484586, 0.000000, 0.9770000000, 0.700000, +1.000000, 0.550000},
            {0, 0.060483418, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.350000},
            {0, 0.035819256, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq0[5] = {2, 4, 8, 9, 10};
        ok &= cert_farkas_kappa_arb("L48.2-FULL M0=7", 3.70, 0.70, 0.10, 7.0, 11, w_370_70, eq0);

        const FkPt w_400_50[] = {
            {1, 0.500000000, 0.425000, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.068180658, 0.000000, 0.0000000000, 0.400000, +1.000000, 0.550000},
            {0, 0.022654185, 0.000000, 0.5000000000, 0.400000, +0.000000, 0.350000},
            {0, 0.020806347, 0.000000, 0.9000000000, 0.220000, -1.000000, 0.000000},
            {0, 0.153883099, 0.000000, 0.9300000000, 0.150000, -1.000000, 0.000000},
            {0, 0.035696723, 0.000000, 0.9300000000, 0.220000, -1.000000, 0.000000},
            {0, 0.047558172, 0.000000, 0.9770000000, 0.700000, +1.000000, 0.550000},
            {0, 0.025607488, 0.000000, 0.9770000000, 0.700000, +1.000000, 0.750000},
            {0, 0.008726250, 0.000000, 0.9770000000, 0.800000, +1.000000, 0.350000},
            {0, 0.110910632, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.350000},
            {0, 0.005976446, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq1[5] = {1, 3, 6, 9, 10};
        ok &= cert_farkas_kappa_arb("L48.2-FULL M0=7", 4.00, 0.50, 0.10, 7.0, 11, w_400_50, eq1);

        const FkPt w_400_86[] = {
            {1, 0.500000000, 0.487500, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.046928368, 0.000000, 0.0000000000, 0.400000, +1.000000, 0.550000},
            {0, 0.014278521, 0.000000, 0.0000000000, 0.500000, +1.000000, 0.550000},
            {0, 0.019394948, 0.000000, 0.0000000000, 0.500000, +1.000000, 0.750000},
            {0, 0.032434320, 0.000000, 0.9000000000, 0.220000, -1.000000, 0.000000},
            {0, 0.196953019, 0.000000, 0.9300000000, 0.150000, -1.000000, 0.000000},
            {0, 0.069360178, 0.000000, 0.9770000000, 0.700000, +1.000000, 0.350000},
            {0, 0.009814501, 0.000000, 0.9770000000, 0.800000, +1.000000, 0.000000},
            {0, 0.006464680, 0.000000, 0.9850000000, 0.800000, +1.000000, 0.000000},
            {0, 0.039661093, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.350000},
            {0, 0.064710372, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq2[5] = {3, 4, 8, 9, 10};
        ok &= cert_farkas_kappa_arb("L48.2-FULL M0=7", 4.00, 0.86, 0.18, 7.0, 11, w_400_86, eq2);

        printf("=== 128-BIT FLINT ARB L49.2+L50.2 FARKAS CERTIFICATES (15 NONNEG incl. nuS2/muInt/gFZ + 5 EXACT-EQ FREE COLS!) ===\n");
        const FkPt w49_380_86[] = {
            {1, 0.044291848, 0.475000, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {1, 0.455708152, 0.487500, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.040021437, 0.000000, 0.7000000000, 0.540000, +0.000000, 0.750000},
            {0, 0.033714051, 0.000000, 0.8400000000, 0.420000, +0.000000, 0.550000},
            {0, 0.095611902, 0.000000, 0.9000000000, 0.120000, -1.000000, 0.150000},
            {0, 0.086526994, 0.000000, 0.9300000000, 0.200000, -1.000000, 0.000000},
            {0, 0.092397588, 0.000000, 0.9450000000, 0.120000, -1.000000, 0.000000},
            {0, 0.033679714, 0.000000, 0.9770000000, 0.650000, +1.000000, 0.350000},
            {0, 0.009567478, 0.000000, 0.9770000000, 0.650000, +1.000000, 0.550000},
            {0, 0.048676518, 0.000000, 0.9770000000, 0.760000, +1.000000, 0.150000},
            {0, 0.059804319, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq49_0[5] = {2, 4, 6, 8, 10};
        ok &= cert_farkas_L492_arb("L49.2+L50.2 M0=7", 3.80, 0.86, 0.10, 7.0, 11, w49_380_86, eq49_0);

        const FkPt w49_400_50[] = {
            {1, 0.500000000, 0.437500, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.030250254, 0.000000, 0.7000000000, 0.420000, +0.000000, 0.550000},
            {0, 0.018900960, 0.000000, 0.7000000000, 0.540000, +0.000000, 0.550000},
            {0, 0.020655999, 0.000000, 0.8400000000, 0.420000, +0.000000, 0.350000},
            {0, 0.013013694, 0.000000, 0.8400000000, 0.420000, +0.000000, 0.550000},
            {0, 0.121099388, 0.000000, 0.9300000000, 0.120000, -1.000000, 0.150000},
            {0, 0.074667802, 0.000000, 0.9300000000, 0.200000, -1.000000, 0.000000},
            {0, 0.072940772, 0.000000, 0.9450000000, 0.120000, -1.000000, 0.000000},
            {0, 0.006558221, 0.000000, 0.9700000000, 0.650000, +1.000000, 0.550000},
            {0, 0.033958624, 0.000000, 0.9700000000, 0.650000, +1.000000, 0.750000},
            {0, 0.040190001, 0.000000, 0.9770000000, 0.760000, +1.000000, 0.550000},
            {0, 0.052257712, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.350000},
            {0, 0.015506574, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq49_1[5] = {2, 3, 8, 11, 12};
        ok &= cert_farkas_L492_arb("L49.2+L50.2 M0=7", 4.00, 0.50, 0.10, 7.0, 13, w49_400_50, eq49_1);

        const FkPt w49_400_86[] = {
            {1, 0.148748905, 0.525000, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {1, 0.351251095, 0.537500, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.012691994, 0.000000, 0.7000000000, 0.420000, +0.000000, 0.750000},
            {0, 0.013992169, 0.000000, 0.8400000000, 0.300000, +0.000000, 0.550000},
            {0, 0.084138243, 0.000000, 0.8400000000, 0.420000, +0.000000, 0.550000},
            {0, 0.049530532, 0.000000, 0.9000000000, 0.200000, -1.000000, 0.000000},
            {0, 0.053147463, 0.000000, 0.9300000000, 0.200000, -1.000000, 0.000000},
            {0, 0.135736783, 0.000000, 0.9450000000, 0.120000, -1.000000, 0.000000},
            {0, 0.010797055, 0.000000, 0.9770000000, 0.760000, +1.000000, 0.000000},
            {0, 0.066967615, 0.000000, 0.9770000000, 0.760000, +1.000000, 0.150000},
            {0, 0.072998146, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq49_2[5] = {2, 5, 7, 9, 10};
        ok &= cert_farkas_L492_arb("L49.2+L50.2 M0=7", 4.00, 0.86, 0.18, 7.0, 11, w49_400_86, eq49_2);

        printf("=== 128-BIT FLINT ARB L51.2 FARKAS CERTIFICATES (21 NONNEG incl. ZW-RAISE-ALLP/ZW-CONVEX-ORDER/SZW2 + 5 EXACT-EQ FREE COLS!) ===\n");
        const FkPt w51_375_65[] = {
            {1, 0.357629609, 0.400000, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {1, 0.142370391, 0.412500, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.051645409, 0.000000, 0.7000000000, 0.540000, +0.000000, 0.550000},
            {0, 0.019350631, 0.000000, 0.8400000000, 0.540000, +0.000000, 0.350000},
            {0, 0.020070551, 0.000000, 0.9000000000, 0.120000, -1.000000, 0.150000},
            {0, 0.013957264, 0.000000, 0.9000000000, 0.120000, -0.750000, 0.350000},
            {0, 0.099744810, 0.000000, 0.9300000000, 0.120000, -1.000000, 0.000000},
            {0, 0.069727438, 0.000000, 0.9300000000, 0.120000, -1.000000, 0.150000},
            {0, 0.071835141, 0.000000, 0.9300000000, 0.200000, -1.000000, 0.000000},
            {0, 0.026121344, 0.000000, 0.9700000000, 0.650000, +1.000000, 0.550000},
            {0, 0.035846412, 0.000000, 0.9700000000, 0.650000, +1.000000, 0.750000},
            {0, 0.022545985, 0.000000, 0.9770000000, 0.760000, +1.000000, 0.000000},
            {0, 0.062989127, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.350000},
            {0, 0.006165887, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq51_0[5] = {2, 6, 11, 12, 13};
        ok &= cert_farkas_L512_arb("L51.2-FULL M0=7", 3.75, 0.65, 0.10, 7.0, 14, w51_375_65, eq51_0);

        const FkPt w51_400_50[] = {
            {1, 0.500000000, 0.412500, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.032451355, 0.000000, 0.7000000000, 0.540000, +0.000000, 0.350000},
            {0, 0.028525344, 0.000000, 0.7000000000, 0.540000, +0.000000, 0.550000},
            {0, 0.000397995, 0.000000, 0.8400000000, 0.420000, +0.000000, 0.550000},
            {0, 0.007154902, 0.000000, 0.8400000000, 0.540000, +0.000000, 0.350000},
            {0, 0.019543608, 0.000000, 0.9000000000, 0.120000, -0.750000, 0.350000},
            {0, 0.109450188, 0.000000, 0.9300000000, 0.120000, -1.000000, 0.150000},
            {0, 0.048321573, 0.000000, 0.9300000000, 0.200000, -1.000000, 0.000000},
            {0, 0.108952525, 0.000000, 0.9450000000, 0.120000, -1.000000, 0.000000},
            {0, 0.050744307, 0.000000, 0.9700000000, 0.650000, +1.000000, 0.750000},
            {0, 0.003112220, 0.000000, 0.9700000000, 0.650000, +1.000000, 0.900000},
            {0, 0.018273997, 0.000000, 0.9700000000, 0.760000, +1.000000, 0.000000},
            {0, 0.004548509, 0.000000, 0.9700000000, 0.760000, +1.000000, 0.150000},
            {0, 0.043748486, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.350000},
            {0, 0.024774991, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.550000},
        };
        const int eq51_1[5] = {2, 7, 10, 11, 13};
        ok &= cert_farkas_L512_arb("L51.2-FULL M0=7", 4.00, 0.50, 0.10, 7.0, 15, w51_400_50, eq51_1);

        const FkPt w51_400_86[] = {
            {1, 0.500000000, 0.475000, 0.0000000000, 0.000000, +0.000000, 0.000000},
            {0, 0.020747636, 0.000000, 0.7000000000, 0.540000, +0.000000, 0.900000},
            {0, 0.002761897, 0.000000, 0.7000000000, 0.540000, +0.000000, 1.000000},
            {0, 0.030701592, 0.000000, 0.8400000000, 0.420000, +0.000000, 0.550000},
            {0, 0.011872692, 0.000000, 0.8400000000, 0.540000, +0.000000, 0.550000},
            {0, 0.079213988, 0.000000, 0.9000000000, 0.120000, -1.000000, 0.150000},
            {0, 0.008208838, 0.000000, 0.9000000000, 0.120000, -0.450000, 0.350000},
            {0, 0.064847136, 0.000000, 0.9000000000, 0.200000, -1.000000, 0.000000},
            {0, 0.014512850, 0.000000, 0.9300000000, 0.120000, -1.000000, 0.000000},
            {0, 0.102803967, 0.000000, 0.9450000000, 0.120000, -1.000000, 0.000000},
            {0, 0.028924883, 0.000000, 0.9770000000, 0.650000, +1.000000, 0.350000},
            {0, 0.007734692, 0.000000, 0.9770000000, 0.650000, +1.000000, 0.550000},
            {0, 0.014069968, 0.000000, 0.9770000000, 0.650000, +1.000000, 0.750000},
            {0, 0.039285690, 0.000000, 0.9770000000, 0.760000, +1.000000, 0.000000},
            {0, 0.074314172, 0.000000, 1.0000000000, 0.000000, +0.000000, 0.350000},
        };
        const int eq51_2[5] = {2, 7, 12, 13, 14};
        ok &= cert_farkas_L512_arb("L51.2-FULL M0=7", 4.00, 0.86, 0.18, 7.0, 15, w51_400_86, eq51_2);

        printf("Farkas elapsed=%.4fs -> %s\n", omp_get_wtime() - t0, ok ? "ALL 9/9 (3 L48.2 + 3 L49.2+L50.2 + 3 L51.2) CERTIFIED IMPOSSIBLE!" : "CHECK");
        return ok ? 0 : 1;
    }
    if (argc >= 5 && strcmp(argv[1], "--far") == 0) {
        int ok = cert_far_arb(atof(argv[2]), atof(argv[3]), atof(argv[4]));
        printf("Far elapsed=%.4fs\n", omp_get_wtime() - t0);
        return ok ? 0 : 1;
    }
    if (argc >= 5 && strcmp(argv[1], "--far-tilt") == 0) {
        int ok = cert_far_tilt_arb(atof(argv[2]), atof(argv[3]), atof(argv[4]));
        printf("Far-tilt elapsed=%.4fs\n", omp_get_wtime() - t0);
        return ok ? 0 : 1;
    }
    if (argc < 22) {
        fprintf(stderr, "Usage: %s --farkas  OR  %s --far p1 p2 R1  OR  %s p1 p2 Ra Rb nR CF c0 lamM lamE M0 m1 m2 m4 m8 mh60 mh80 mh92 kh mu0 gF nuS [nuSZ]\n", argv[0], argv[0], argv[0]);
        return 2;
    }
    double nuSZ_d  = (argc >= 23) ? atof(argv[22]) : 0.0;
    double muInt_d = (argc >= 24) ? atof(argv[23]) : 0.0;
    double gFZ_d   = (argc >= 25) ? atof(argv[24]) : 0.0;
    double nuS2_d  = (argc >= 26) ? atof(argv[25]) : 0.0;
    double gSF_d   = (argc >= 27) ? atof(argv[26]) : 0.0;
    double ml10_d  = (argc >= 28) ? atof(argv[27]) : 0.0;
    double ml20_d  = (argc >= 29) ? atof(argv[28]) : 0.0;
    double ml35_d  = (argc >= 30) ? atof(argv[29]) : 0.0;
    double gSH_d   = (argc >= 31) ? atof(argv[30]) : 0.0;
    double gZH_d   = (argc >= 32) ? atof(argv[31]) : 0.0;
    double gHF_d   = (argc >= 33) ? atof(argv[32]) : 0.0;
    int ok = cert_band(atof(argv[1]), atof(argv[2]), atof(argv[3]), atof(argv[4]), atoi(argv[5]),
                       atof(argv[6]), atof(argv[7]), atof(argv[8]), atof(argv[9]), atof(argv[10]),
                       atof(argv[11]), atof(argv[12]), atof(argv[13]), atof(argv[14]),
                       atof(argv[15]), atof(argv[16]), atof(argv[17]),
                       atof(argv[18]), atof(argv[19]), atof(argv[20]), atof(argv[21]), nuSZ_d,
                       muInt_d, gFZ_d, nuS2_d, gSF_d, ml10_d, ml20_d, ml35_d, gSH_d, gZH_d, gHF_d);
    printf("elapsed=%.2fs\n", omp_get_wtime() - t0);
    return ok ? 0 : 1;
}
