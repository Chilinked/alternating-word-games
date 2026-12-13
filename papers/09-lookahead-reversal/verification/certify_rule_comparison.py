#!/usr/bin/env python3
"""Certify B_2(-sqrt(3/52)) < 19/128 by rational midpoint quadrature.

The asserted bound uses exact fractions. The displayed decimal is obtained
only after proving a strict rational upper bound of 1473/10000.
"""

from fractions import Fraction as F
from math import factorial, isqrt

SCALE = 10**8
UNIT = F(1, SCALE)
PI_GRID = 314159265 * UNIT
A_GRID = 48038446 * UNIT        # Approximation to sqrt(3/13) = -2t.
NORMAL_GRID = 39894228 * UNIT   # Approximation to 1/sqrt(2*pi).
PANELS = 512


def arctan_bounds(reciprocal):
    x = F(1, reciprocal)
    lower = sum((-1)**i * x**(2*i + 1) / (2*i + 1) for i in range(8))
    return lower, lower + x**17 / 17


def check_constants():
    a_lo, a_hi = arctan_bounds(5)
    b_lo, b_hi = arctan_bounds(239)
    # Machin's identity: pi = 16 arctan(1/5) - 4 arctan(1/239).
    pi_lo, pi_hi = 16*a_lo - 4*b_hi, 16*a_hi - 4*b_lo
    assert PI_GRID < pi_lo < pi_hi < PI_GRID + UNIT < 4
    assert A_GRID**2 < F(3, 13) < (A_GRID + UNIT)**2 < F(1, 4)
    assert 0 < NORMAL_GRID - UNIT < NORMAL_GRID + UNIT < 1
    assert 2*pi_hi*(NORMAL_GRID - UNIT)**2 < 1
    assert 2*pi_lo*(NORMAL_GRID + UNIT)**2 > 1
    # Remainders at |u| <= 1 for sine and cosine, |x| <= 1/2
    # for the integrated Gaussian density, and 0 <= z <= 1/8 for exp(-z).
    assert F(1, factorial(11)) < 3*UNIT
    assert F(1, factorial(10)) < 28*UNIT
    assert UNIT/2 + F(1, 2**19 * factorial(6) * 13) < UNIT
    assert F(1, 8**6 * factorial(6)) < UNIT
    assert F(3, 26) < F(1, 8)
    assert 5 < F(9, 4)**2


def grid_floor(value):
    return (value.numerator * SCALE) // value.denominator


def sin_cos_grid(angle):
    sine = sum((-1)**i * angle**(2*i + 1) / factorial(2*i + 1) for i in range(5))
    cosine = sum((-1)**i * angle**(2*i) / factorial(2*i) for i in range(5))
    return grid_floor(sine), grid_floor(cosine)


def normal_polynomial(x):
    integral = sum((-1)**i * x**(2*i + 1) / (2**i * factorial(i) * (2*i + 1))
                   for i in range(6))
    return F(1, 2) + NORMAL_GRID * integral


NORMAL_AT_A = normal_polynomial(A_GRID)


def rayleigh_cdf_grid(slope):
    """Grid approximation to H(v)=E[Phi(vR+a)] at v=slope/SCALE."""
    # floor(SCALE * abs(v)/sqrt(1+v*v)) without floating point.
    squared = slope * slope
    magnitude = isqrt((SCALE*SCALE*squared) // (SCALE*SCALE + squared))
    k = (-magnitude if slope < 0 else magnitude) * UNIT
    z = F(3, 26) * (1 - k*k)
    exponential = sum((-z)**i / factorial(i) for i in range(6))
    return grid_floor(NORMAL_AT_A + k * exponential * normal_polynomial(-A_GRID * k))


def midpoint_average():
    numerator = 0
    for panel in range(PANELS):
        angle = PI_GRID * F(2*panel + 1, 8*PANELS)
        sine, cosine = sin_cos_grid(angle)
        first = (2*sine - cosine, sine, -sine, -cosine)
        last = (2*cosine - sine, cosine, cosine + 2*sine, sine + 2*cosine)
        numerator += sum(map(rayleigh_cdf_grid, first)) + 3*sum(map(rayleigh_cdf_grid, last))
    return F(numerator, 16 * PANELS * SCALE)


def main():
    check_constants()
    midpoint_score = midpoint_average()
    # H is 1/2-Lipschitz in v. The slope's angular derivative is at
    # most sqrt(5), so the normalized midpoint error is at most
    # (9/8)*(pi/(4*PANELS))/4 < 9/(32*PANELS).
    quadrature_error = F(9, 32*PANELS)
    # Angle error, Taylor errors and grid rounding move each sine and
    # cosine by at most 30*UNIT, hence H(v) by at most 45*UNIT.
    # Squareroot-grid, Gaussian and exponential errors contribute at
    # most 11*UNIT more, and final rounding adds at most UNIT.
    evaluation_error = 100 * UNIT
    estimate = 1 - midpoint_score
    upper = estimate + quadrature_error + evaluation_error
    assert upper < F(1473, 10000) < F(19, 128)
    print(f"Exact rational midpoint estimate of B_2: {estimate}")
    print(f"Certified rational upper bound: {upper}")
    print("B_2(-sqrt(3/52)) < 1473/10000 < 19/128.")


if __name__ == "__main__":
    main()
