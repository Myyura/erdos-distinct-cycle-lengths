"""Exact finite checks of the conservative parameter/error budget.

Universal parameter bounds are proved in Lean. This program evaluates five
explicit source sizes and some standalone rational coefficient inequalities.
"""
from fractions import Fraction
import json


def run():
    assert 2*83*220**3 < 2**31
    assert 2*105*106 < 2**15
    assert 2**290+2*2**307+2**182 < 2**310
    assert Fraction(9, 2)+Fraction(8, 514)+Fraction(10, 1024) < 5
    assert Fraction(8, 514)+Fraction(8, 1024)+Fraction(1, 2) < 1
    rows = []
    for n in [1, 2, 5, 10, 100]:
        q = 16*(n+1)
        S = n*q
        d = S+1
        H = 2**4200*d**14
        W, B = H**4, H**5
        o = 514*S*W
        delta = q*q*W**4
        algebraic = 2**310*d**14*H**15
        unary = 10*B*S*W**2
        local = 2*S*W**4
        error_bound = algebraic + unary + local
        F = 2**4270*(n+1)**28
        assert W >= 2 and o >= 1000 and B >= 2*o and B % 8 == 0
        assert 1024*B <= o**2
        assert H >= 2**4200*d**4 and H >= 2**350*d**14 and H >= 2**44
        assert 2**85*d**4*2**4096 <= H
        assert 2**40*algebraic < delta and 2**40*unary < delta
        assert 8*local < delta and 4*error_bound < delta
        assert d <= 2**5*(n+1)**2 and H <= F
        assert 3*H**5 <= 3*F**5 and 2**17*H**10 <= 2**17*F**10
        rows.append({"n": n, "H_bits": H.bit_length(),
                     "geometry_catalog_and_freezing_conditions": True,
                     "algebraic_and_unary_each_less_than_Delta_over_2pow40": True,
                     "local_error_less_than_Delta_over_8": True,
                     "conservative_error_less_than_Delta_over_4": True,
                     "source_polynomial_envelope": True})
    return {"cases": rows, "rational_coefficient_checks": 5,
            "scope": "Five source sizes; all-n statements are Lean theorems."}


if __name__ == "__main__":
    print(json.dumps(run(), indent=2))
