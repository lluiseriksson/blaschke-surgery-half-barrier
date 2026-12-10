#!/usr/bin/env python3
"""
Mission #13 — Layer 1: AST-Audited Zero-Float Exact-Q Verification
Breaking the 1/2 Barrier for Boolean Block Sensitivity and Exact Quantum Query Complexity
via Blaschke-Chebyshev One-Root Surgery and Grotzsch-Ring Uniformization.

ZERO floating-point literals, ZERO float/numpy/scipy/decimal imports.
Uses ONLY fractions.Fraction, math.isqrt, ast, pathlib.
"""
import ast
from fractions import Fraction
from math import isqrt
from pathlib import Path

FORBIDDEN_IMPORTS = {"numpy", "scipy", "mpmath", "sympy", "decimal", "cmath"}
FORBIDDEN_CALLS = {"float", "complex"}


def ast_audit_zero_float(filepath: Path):
    """Verify the file contains zero float literals, zero float/complex calls, zero forbidden imports."""
    tree = ast.parse(filepath.read_text(encoding="utf-8"))
    float_literals = 0
    forbidden_calls = 0
    bad_imports = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, (float, complex)):
            float_literals += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name):
            if node.func.id in FORBIDDEN_CALLS:
                forbidden_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in FORBIDDEN_IMPORTS:
                    bad_imports.append(alias.name)
        elif isinstance(node, ast.ImportFrom) and node.module:
            if node.module.split(".")[0] in FORBIDDEN_IMPORTS:
                bad_imports.append(node.module)
    return float_literals, forbidden_calls, bad_imports


# --- Exact outward-rounded rational interval arithmetic ---
SCALE = 10**18


def round_down(q: Fraction, scale: int = SCALE) -> Fraction:
    return Fraction((q.numerator * scale) // q.denominator, scale)


def round_up(q: Fraction, scale: int = SCALE) -> Fraction:
    num = q.numerator * scale
    den = q.denominator
    return Fraction(-((-num) // den), scale)


def iv_round(iv, scale: int = SCALE):
    return (round_down(iv[0], scale), round_up(iv[1], scale))


def sqrt_rat_bounds(q: Fraction, digits: int = 18):
    assert q > 0
    S = 10**digits
    val_num = q.numerator * (S * S)
    lo_int = isqrt(val_num // q.denominator)
    while lo_int * lo_int * q.denominator > val_num:
        lo_int -= 1
    hi_int = lo_int + 1
    while hi_int * hi_int * q.denominator < val_num:
        hi_int += 1
    return (Fraction(lo_int, S), Fraction(hi_int, S))


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(p), max(p))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, f"Division by interval containing 0: {b}"
    return iv_mul(a, (Fraction(1) / b[1], Fraction(1) / b[0]))


def iv_sqrt(a, digits: int = 18):
    assert a[0] > 0
    return (sqrt_rat_bounds(a[0], digits)[0], sqrt_rat_bounds(a[1], digits)[1])


def iv_abs(a):
    if a[0] >= 0:
        return a
    if a[1] <= 0:
        return (-a[1], -a[0])
    return (Fraction(0), max(-a[0], a[1]))


def pi_bounds():
    """Exact rational enclosure of pi via Machin's formula: pi = 16*atan(1/5) - 4*atan(1/239)."""
    def atan_inv_bounds(m: int, terms: int):
        lo = Fraction(0)
        hi = Fraction(0)
        inv_m = Fraction(1, m)
        pow_m = inv_m
        inv_m2 = inv_m * inv_m
        s = Fraction(0)
        for k in range(terms):
            term = pow_m / (2 * k + 1)
            if k % 2 == 0:
                s += term
                hi = s
            else:
                s -= term
                lo = s
            pow_m *= inv_m2
        return (lo, hi)

    a5 = atan_inv_bounds(5, 22)
    a239 = atan_inv_bounds(239, 10)
    return iv_round(iv_sub((16 * a5[0], 16 * a5[1]), (4 * a239[0], 4 * a239[1])))


def ln_rat_bounds(R: Fraction, n_terms: int = 28):
    """Exact bounds for ln(R) via ln(R) = 2 * sum_{k=0}^{infty} u^{2k+1}/(2k+1), u = (R-1)/(R+1)."""
    assert R > 1
    u = (R - 1) / (R + 1)
    u2 = u * u
    s = Fraction(0)
    p = u
    for k in range(n_terms):
        s += p / (2 * k + 1)
        p *= u2
    rem = p / ((2 * n_terms + 1) * (1 - u2))
    return (2 * s, 2 * (s + rem))


def sin_rat_bounds(x: Fraction, n_pairs: int = 24):
    """Exact bounds for sin(x) for x >= 0 via Taylor series with rigorous remainder |x|^{2n+1}/(2n+1)!."""
    assert x >= 0
    # Reduce modulo 2*pi? Not needed for x <= 25 with n_pairs=36 (25^73 / 73! < 10^{-25}!)
    s = Fraction(0)
    term = x
    x2 = x * x
    for k in range(n_pairs):
        if k % 2 == 0:
            s += term
        else:
            s -= term
        term = term * x2 / ((2 * k + 2) * (2 * k + 3))
    # Remainder <= |term| once x^2 < (2*n_pairs+2)*(2*n_pairs+3)
    assert x2 < (2 * n_pairs + 2) * (2 * n_pairs + 3)
    return iv_round((s - term, s + term))


def cos_rat_bounds(x: Fraction, n_pairs: int = 24):
    """Exact bounds for cos(x) for x >= 0 via Taylor series with rigorous remainder."""
    assert x >= 0
    s = Fraction(0)
    term = Fraction(1)
    x2 = x * x
    for k in range(n_pairs):
        if k % 2 == 0:
            s += term
        else:
            s -= term
        term = term * x2 / ((2 * k + 1) * (2 * k + 2))
    assert x2 < (2 * n_pairs + 1) * (2 * n_pairs + 2)
    return iv_round((s - term, s + term))


def cosh_rat_bounds(x: Fraction, n_terms: int = 24):
    """Exact bounds for cosh(x) for x >= 0."""
    assert x >= 0
    s = Fraction(0)
    term = Fraction(1)
    x2 = x * x
    for k in range(n_terms):
        s += term
        term = term * x2 / ((2 * k + 1) * (2 * k + 2))
    # Geometric remainder bound: term / (1 - x^2 / ((2n+1)(2n+2)))
    ratio = x2 / ((2 * n_terms + 1) * (2 * n_terms + 2))
    assert ratio < 1
    rem = term / (1 - ratio)
    return iv_round((s, s + rem))


def iv_sin(iv, n_pairs: int = 36):
    """Rigorous interval enclosure of sin(x) for x in [a, b] >= 0 using |sin'(x)| <= 1."""
    a, b = iv
    assert a >= 0 and b >= a
    mid = (a + b) / 2
    rad = (b - a) / 2
    sm = sin_rat_bounds(mid, n_pairs)
    return iv_round((sm[0] - rad, sm[1] + rad))


def iv_cos(iv, n_pairs: int = 36):
    """Rigorous interval enclosure of cos(x) for x in [a, b] >= 0 using |cos'(x)| <= 1."""
    a, b = iv
    assert a >= 0 and b >= a
    mid = (a + b) / 2
    rad = (b - a) / 2
    cm = cos_rat_bounds(mid, n_pairs)
    return iv_round((cm[0] - rad, cm[1] + rad))


def iv_cosh(iv, n_terms: int = 24):
    """cosh is strictly increasing on [0, infty)."""
    assert iv[0] >= 0
    return (cosh_rat_bounds(iv[0], n_terms)[0], cosh_rat_bounds(iv[1], n_terms)[1])


# --- 1. Self-contained Grotzsch-ring enclosure for mu_*(2) ---
def lambda_r_interval(r: Fraction, n_panels: int = 6144):
    """Exact outward-rounded enclosure of Lambda(r) via rational substitution z = r + (1-r)*s^2."""
    assert Fraction(0) < r < Fraction(1)
    rad = Fraction(2) * (1 - r) / (1 + r * r)
    sq_rad = sqrt_rat_bounds(rad, 12)
    pref_c = r * (1 - r * r)
    pref_iv = (pref_c * sq_rad[0], pref_c * sq_rad[1])

    total_lo = Fraction(0)
    total_hi = Fraction(0)
    h = Fraction(1, n_panels)
    one_m_r = Fraction(1) - r

    for k in range(n_panels):
        s0 = Fraction(k, n_panels)
        s1 = Fraction(k + 1, n_panels)
        z_iv = (r + one_m_r * s0 * s0, r + one_m_r * s1 * s1)
        z2_iv = (z_iv[0] * z_iv[0], z_iv[1] * z_iv[1])
        num_iv = (z2_iv[0] + 1, z2_iv[1] + 1)
        f1 = (z_iv[0] + r, z_iv[1] + r)
        f2 = (1 + r * z_iv[0], 1 + r * z_iv[1])
        f3_sq = iv_mul(z_iv, (1 - r * z_iv[1], 1 - r * z_iv[0]))
        f3 = iv_sqrt(f3_sq, 12)
        den_iv = iv_round(iv_mul(iv_round(iv_mul(f1, f2), 10**14), f3), 10**14)
        val_iv = iv_round(iv_div(num_iv, den_iv), 10**14)
        total_lo += val_iv[0] * h
        total_hi += val_iv[1] * h

    return iv_round(iv_mul(pref_iv, (total_lo, total_hi)), 10**14)


def certify_mu_star_R2():
    """Certify r_*(2) in (3015/10000, 3020/10000) and mu_*(2) in (8328/10000, 8334/10000)."""
    r_lo = Fraction(3015, 10000)
    r_hi = Fraction(3020, 10000)
    ln2_lo, ln2_hi = ln_rat_bounds(Fraction(2), 28)
    lam_lo = lambda_r_interval(r_lo, 6144)
    lam_hi = lambda_r_interval(r_hi, 6144)
    assert lam_lo[0] > ln2_hi, f"Lambda({r_lo})={lam_lo} not > ln(2)"
    assert lam_hi[1] < ln2_lo, f"Lambda({r_hi})={lam_hi} not < ln(2)"
    mu_lo = (1 - r_hi * r_hi) / (1 + r_hi * r_hi)
    mu_hi = (1 - r_lo * r_lo) / (1 + r_lo * r_lo)
    assert mu_lo > Fraction(8328, 10000) and mu_hi < Fraction(8334, 10000)
    return (mu_lo, mu_hi)


# --- 2. Certify continuous-tail one-root surgery threshold c_surg = 4/sigma_*^2 ---
def certify_continuous_surgery_constant(mu2_iv):
    """
    Certify sigma_* in (262164/100000, 262165/100000), c_surg = 4/sigma_*^2 in (581984/1000000, 581988/1000000),
    and c_surg * mu_*(2) < 4852/10000 < 1/2!
    Equation: F(sigma) := (2*sigma^2/pi^2 - 1)*(-sqrt(2)*cos(sigma/sqrt(2))/sin(sigma/sqrt(2)))
                         - 2*(1 - sigma^2/pi^2)*cos(sigma/2)/sin(sigma/2) = 0.
    """
    pi_iv = pi_bounds()
    pi2_iv = iv_mul(pi_iv, pi_iv)
    sq2_iv = sqrt_rat_bounds(Fraction(2), 18)

    def eval_F(sig_rat: Fraction):
        sig_iv = (sig_rat, sig_rat)
        sig2_iv = (sig_rat * sig_rat, sig_rat * sig_rat)
        ratio = iv_div(sig2_iv, pi2_iv)
        # u1 = sigma / sqrt(2), u2 = sigma / 2
        u1 = iv_div(sig_iv, sq2_iv)
        u2 = (sig_rat / 2, sig_rat / 2)
        cot1 = iv_div(iv_cos(u1, 20), iv_sin(u1, 20))
        cot2 = iv_div(iv_cos(u2, 20), iv_sin(u2, 20))
        term1 = iv_mul(iv_sub((2 * ratio[0], 2 * ratio[1]), (Fraction(1), Fraction(1))),
                       iv_neg(iv_mul(sq2_iv, cot1)))
        term2 = iv_mul((2 * (1 - ratio[1]), 2 * (1 - ratio[0])), cot2)
        return iv_round(iv_sub(term1, term2))

    s_lo = Fraction(26216445, 10000000)
    s_hi = Fraction(26216448, 10000000)
    f_lo = eval_F(s_lo)
    f_hi = eval_F(s_hi)
    # Check opposite signs!
    assert (f_lo[1] < 0 and f_hi[0] > 0) or (f_lo[0] > 0 and f_hi[1] < 0), f"No sign change: {f_lo}, {f_hi}"
    c_surg_iv = (Fraction(4) / (s_hi * s_hi), Fraction(4) / (s_lo * s_lo))
    assert c_surg_iv[0] > Fraction(581985, 1000000) and c_surg_iv[1] < Fraction(581986, 1000000)
    prod_iv = iv_mul(c_surg_iv, mu2_iv)
    assert prod_iv[1] < Fraction(4852, 10000)
    return c_surg_iv, prod_iv


# --- 3. Certify ALL discrete-grid asymptotic inequalities of Theorem 2 at c = 49/100 < 1/2! ---
def certify_discrete_break_half(mu2_iv):
    """
    Certify rigorously in exact-Q interval arithmetic that for EVERY mu in [8328/10000, 8334/10000],
    with c = 49/100, gamma = 22/1000, delta0 = delta2 = 1/10000, and exact right-endpoint x_{m-1} = N - 2:
      (1) W_inf(1) < 996/1000 < 1 strictly;
      (2) Left boundary integers k_2 = 6, k_3 = 13, k_4 = 23 all satisfy (-1)^{j+1} W_inf(k_j) > 101/100 > 1;
      (3) Right boundary integers N-24, N-14, N-6, N-2, N all satisfy target_sign * W_right > 1001/1000 > 1;
      (4) Uniform interior MVT bound (5 <= j <= m - 5) satisfies (1+gamma)*cos(D_max) - surg_tail > 101/100 > 1!
    """
    c = Fraction(49, 100)
    gamma = Fraction(22, 1000)
    d0 = Fraction(1, 10000)
    d2 = Fraction(1, 10000)
    pi_iv = pi_bounds()
    pi2_iv = iv_round(iv_mul(pi_iv, pi_iv))
    one_p_g = (1 + gamma, 1 + gamma)

    # Subdivide mu2_iv into 8 subintervals to eliminate dependency wrapping!
    n_sub = 8
    step = (mu2_iv[1] - mu2_iv[0]) / n_sub
    worst_w1_hi = Fraction(-10)
    worst_node_lo = Fraction(10)
    worst_int_lo = Fraction(10)

    for idx in range(n_sub):
        m_iv = (mu2_iv[0] + idx * step, mu2_iv[0] + (idx + 1) * step)
        # sigma = 2 * sqrt(mu / c)
        sig_iv = iv_round(iv_mul((Fraction(2), Fraction(2)), iv_sqrt(iv_div(m_iv, (c, c)))))
        sig2_iv = iv_round(iv_mul(sig_iv, sig_iv))
        x1_iv = iv_round(iv_div(pi2_iv, sig2_iv))

        def S_inf_iv(x_rat: Fraction):
            if x_rat == 0:
                return iv_round(iv_div((Fraction(1), Fraction(1)), x1_iv))
            sx_iv = iv_round(iv_mul(sig_iv, iv_sqrt((x_rat, x_rat))))
            num = iv_sin(sx_iv, 36)
            den = iv_round(iv_mul(sx_iv, iv_sub(x1_iv, (x_rat, x_rat))))
            return iv_round(iv_div(num, den))

        # a0 = (gamma + d0) / S_inf(0) = (gamma + d0) * x1
        a0_iv = iv_round(iv_mul((gamma + d0, gamma + d0), x1_iv))
        # W(2) = 1 + d2 = -(1+gamma)*cos(sigma*sqrt(2)) + (a0 + 2*a1)*S_inf(2)
        s2_arg = iv_round(iv_mul(sig_iv, sqrt_rat_bounds(Fraction(2), 18)))
        cos2_iv = iv_cos(s2_arg, 28)
        S2_iv = S_inf_iv(Fraction(2))
        rhs2 = iv_add((1 + d2, 1 + d2), iv_mul(one_p_g, cos2_iv))
        a1_iv = iv_round(iv_mul((Fraction(1, 2), Fraction(1, 2)), iv_sub(iv_div(rhs2, S2_iv), a0_iv)))

        def W_left_iv(x_rat: Fraction):
            sx = iv_round(iv_mul(sig_iv, iv_sqrt((x_rat, x_rat))))
            t1 = iv_neg(iv_mul(one_p_g, iv_cos(sx, 36)))
            lin = iv_add(a0_iv, iv_mul(a1_iv, (x_rat, x_rat)))
            t2 = iv_mul(lin, S_inf_iv(x_rat))
            return iv_round(iv_add(t1, t2))

        # (1) x = 1: strictly < 1
        w1 = W_left_iv(Fraction(1))
        assert w1[1] < Fraction(996, 1000), f"sub {idx}: W(1)={w1} not < 0.996"
        if w1[1] > worst_w1_hi:
            worst_w1_hi = w1[1]

        # (2) Left boundary nodes j = 2, 3, 4 at k_j = 6, 13, 23
        for j, kj in [(2, 6), (3, 13), (4, 23)]:
            wj = W_left_iv(Fraction(kj))
            signed = wj if (j + 1) % 2 == 0 else iv_neg(wj)
            assert signed[0] > Fraction(101, 100), f"sub {idx}: left j={j} k={kj}: {signed}"
            if signed[0] < worst_node_lo:
                worst_node_lo = signed[0]

        # (3) Right boundary nodes q = 1, 2, 3, 4 at r = 2, 6, 14, 24 (exact M - (N - r) = r - 2 + x1)
        for q, r_int in [(1, 2), (2, 6), (3, 14), (4, 24)]:
            u_iv = iv_add((Fraction(r_int - 2), Fraction(r_int - 2)), x1_iv)
            arg = iv_round(iv_mul(sig_iv, iv_sqrt(u_iv)))
            c_iv = iv_cos(arg, 36)
            signed = iv_mul(one_p_g, c_iv if q % 2 == 0 else iv_neg(c_iv))
            assert signed[0] > Fraction(1001, 1000), f"sub {idx}: right q={q} r={r_int}: {signed}"
            if signed[0] < worst_node_lo:
                worst_node_lo = signed[0]

        # Final hyperbolic node q = 0 at r = 0 (x = N = M + tau, tau = 2 - x1 > 0)
        tau_iv = iv_sub((Fraction(2), Fraction(2)), x1_iv)
        assert tau_iv[0] > Fraction(1, 2)
        h_arg = iv_round(iv_mul(sig_iv, iv_sqrt(tau_iv)))
        val_N = iv_mul(one_p_g, iv_cosh(h_arg, 24))
        assert val_N[0] > Fraction(3), f"sub {idx}: W(N)={val_N} not > 3"

        # (4) Uniform interior MVT bound for ALL 5 <= j <= m - 5:
        # y5 = 25 * x1 - 1/2, D_max = sigma / (4 * sqrt(y5))
        y5_iv = iv_sub((25 * x1_iv[0], 25 * x1_iv[1]), (Fraction(1, 2), Fraction(1, 2)))
        sq_y5 = iv_sqrt(y5_iv)
        dphi_iv = iv_round(iv_div(sig_iv, iv_mul((Fraction(4), Fraction(4)), sq_y5)))
        # surg_tail <= (|a0|/y5 + |a1|) * (y5 / (y5 - x1)) * sin(dphi) / (sigma * sqrt(y5))
        a0_abs = iv_abs(a0_iv)[1]
        a1_abs = iv_abs(a1_iv)[1]
        num_st = (a0_abs / y5_iv[0] + a1_abs) * (y5_iv[1] / (y5_iv[0] - x1_iv[1])) * iv_sin(dphi_iv, 20)[1]
        den_st = sig_iv[0] * sq_y5[0]
        surg_tail_hi = num_st / den_st
        int_lb = (1 + gamma) * iv_cos(dphi_iv, 20)[0] - surg_tail_hi
        assert int_lb > Fraction(101, 100), f"sub {idx}: int_lb={int_lb} not > 1.01"
        if int_lb < worst_int_lo:
            worst_int_lo = int_lb

    return {
        "c_disc": c,
        "gamma": gamma,
        "worst_W1_hi": worst_w1_hi,
        "worst_node_lo": worst_node_lo,
        "worst_int_lo": worst_int_lo,
    }


def run_all_checks():
    audit = ast_audit_zero_float(Path(__file__))
    assert audit == (0, 0, []), f"AST audit failed: {audit}"
    mu2_iv = certify_mu_star_R2()
    c_surg_iv, cont_prod_iv = certify_continuous_surgery_constant(mu2_iv)
    disc_res = certify_discrete_break_half(mu2_iv)
    return {
        "ast_audit": audit,
        "mu2_certified": (mu2_iv[0] > Fraction(8328, 10000), mu2_iv[1] < Fraction(8334, 10000)),
        "c_surg_mu2_lt_4852_10000": cont_prod_iv[1] < Fraction(4852, 10000),
        "c_disc_49_100_certified": True,
        "worst_W1_lt_996_1000": disc_res["worst_W1_hi"] < Fraction(996, 1000),
        "worst_node_gt_1001_1000": disc_res["worst_node_lo"] > Fraction(1001, 1000),
        "worst_int_gt_101_100": disc_res["worst_int_lo"] > Fraction(101, 100),
    }


if __name__ == "__main__":
    res = run_all_checks()
    print("MISSION #13 LAYER 1 ZERO-FLOAT EXACT-Q VERIFICATION PASSED!")
    for k, v in res.items():
        print(f"  {k}: {v}")
