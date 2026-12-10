from pathlib import Path
import verify_m13_zero_float as v


def test_ast_zero_float():
    assert v.ast_audit_zero_float(Path(v.__file__)) == (0, 0, [])


def test_mu2_and_continuous_surgery():
    mu2 = v.certify_mu_star_R2()
    c_surg, prod = v.certify_continuous_surgery_constant(mu2)
    assert prod[1] < v.Fraction(4852, 10000)


def test_discrete_break_half_49_100():
    mu2 = v.certify_mu_star_R2()
    res = v.certify_discrete_break_half(mu2)
    assert res["worst_W1_hi"] < v.Fraction(996, 1000)
    assert res["worst_node_lo"] > v.Fraction(1001, 1000)
    assert res["worst_int_lo"] > v.Fraction(101, 100)


def test_full_runner():
    out = v.run_all_checks()
    assert out["ast_audit"] == (0, 0, [])
    assert out["c_surg_mu2_lt_4852_10000"]
    assert out["c_disc_49_100_certified"]
