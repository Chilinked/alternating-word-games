#!/usr/bin/env python3
"""Verify the length-three Gaussian law and the one-word cycles for larger lengths."""

from math import atan, cos, erfc, exp, fsum, hypot, pi, sin, sqrt

SQRT_TWO = sqrt(2)


def normal_cdf(x):
    return erfc(-x / SQRT_TWO) / 2


def rayleigh_cdf_average(slope, t):
    """E[Phi((slope*R-t)/sigma)] for Rayleigh R of scale sigma=1/2."""
    scaled_t = 2 * t
    norm = hypot(1, slope)
    return (
        normal_cdf(-scaled_t)
        + slope / norm * exp(-0.5 * (scaled_t / norm) ** 2)
        * normal_cdf(slope * scaled_t / norm)
    )


def simpson(integrand, left, right, panels):
    if panels < 2 or panels % 2:
        raise ValueError("Simpson's rule requires a positive even panel count")
    step = (right - left) / panels
    odd = fsum(integrand(left + i * step) for i in range(1, panels, 2))
    even = fsum(integrand(left + i * step) for i in range(2, panels, 2))
    return step * (integrand(left) + 4 * odd + 2 * even + integrand(right)) / 3


def gaussian_regions(t, panels):
    """Return depth-one A sole, suppressed-switch mass, and favored-switch mass."""

    def average(cosine_coefficient, sine_coefficient, theta):
        slope = cosine_coefficient * cos(theta) + sine_coefficient * sin(theta)
        return rayleigh_cdf_average(slope, t)

    def integrate(left, right, upper, lower=None):
        def integrand(theta):
            hi = average(*upper, theta)
            return hi if lower is None else hi - average(*lower, theta)

        return simpson(integrand, left, right, panels) / pi

    # X>=0 by symmetry. On the first arc X+E<0, so
    # X-|X+E|=2X+E. On the second arc it is -E.
    independent = (
        integrate(-pi / 2, -pi / 4, (2, 1))
        + integrate(-pi / 4, pi / 2, (0, -1))
    )
    # Suppressed exit: -E < t+T < min(X,X-E), requiring X+E>0.
    suppressed = (
        integrate(-pi / 4, 0, (1, 0), (0, -1))
        + integrate(0, pi / 2, (1, -1), (0, -1))
    )
    # Favored exit: X-E < t+T < X+2E when E>0,
    # or 2X+E < t+T < -X-2E when X+E<0.
    favored = (
        integrate(0, pi / 2, (1, 2), (1, -1))
        + integrate(-pi / 2, -pi / 4, (-1, -2), (2, 1))
    )
    return independent, suppressed, favored


def probabilities(t, panels):
    independent, suppressed, favored = gaussian_regions(t, panels)
    a_sole = independent + suppressed / 4 + 3 * favored / 4
    draw = suppressed / 2
    b_sole = 1 - a_sole - draw
    half_score = a_sole + draw / 2
    return independent, a_sole, b_sole, draw, half_score


def bisect(function, left=-1.0, right=2.0, tolerance=1e-13):
    left_value = function(left)
    if left_value * function(right) >= 0:
        raise ValueError("Bisection requires strictly opposite endpoint signs")
    while right - left > tolerance:
        middle = (left + right) / 2
        middle_value = function(middle)
        if middle_value == 0:
            return middle
        if left_value * middle_value > 0:
            left, left_value = middle, middle_value
        else:
            right = middle
    return (left + right) / 2


def objective_roots(panels):
    def sole_difference(t):
        first, _, b_sole, _, _ = probabilities(t, panels)
        return first - b_sole

    def gap_difference(t):
        first, _, _, _, half_score = probabilities(t, panels)
        return first + half_score - 1

    def half_score_difference(t):
        return probabilities(t, panels)[-1] - 0.5

    def depth_one_difference(t):
        return probabilities(t, panels)[0] - 0.5

    return (
        bisect(sole_difference),
        bisect(gap_difference),
        bisect(half_score_difference),
        bisect(depth_one_difference),
    )


def is_bordered(word):
    return any(word[:size] == word[-size:] for size in range(1, len(word)))


def verify_cycles(max_length=64):
    for length in range(4, max_length + 1):
        target = "0" * (length - 2) + "11"
        start = target[:-1]
        suffix = start
        edges = []
        operations = ["1"] + [None] * (length - 2) + ["0"] + [None] * (length - 2)
        for operation in operations:
            bit = suffix[0] if operation is None else operation
            edge = suffix + bit
            edges.append(edge)
            suffix = edge[1:]
        assert suffix == start
        assert len(edges) == 2 * length - 2
        assert [edge for edge in edges if not is_bordered(edge)] == [target]
    print(f"Single-unbordered-edge cycles verified for lengths 4–{max_length}.")


def main():
    exact_zero = (1 / 4 + atan(SQRT_TWO) / (2 * pi), 1 / 6, 1 / 3)
    previous = None
    for panels in (256, 1024):
        at_zero = gaussian_regions(0, panels)
        assert max(abs(observed - exact) for observed, exact in zip(at_zero, exact_zero)) < 1e-10
        roots = objective_roots(panels)
        reference_roots = (0.183388087621, 0.140152314577, 0.568366537055, -0.156194915911)
        assert all(abs(root - reference) < 1e-9 for root, reference in zip(roots, reference_roots))
        if previous is not None:
            assert max(abs(fine - coarse) for fine, coarse in zip(roots, previous)) < 1e-9
        previous = roots
        print(f"Simpson panels per arc: {panels}")
        print("  p0(0), C(0), F(0):", " ".join(f"{value:.12f}" for value in at_zero))
        q_root, g_root, score_root, d1_root = roots
        p0, _, b_sole, _, _ = probabilities(q_root, panels)
        assert abs(min(p0, b_sole) - 0.294115591975) < 1e-9
        print(f"  max worst sole-win probability Q: t={q_root:.12f}, k={sqrt(8)*q_root:.12f}, Q={min(p0, b_sole):.12f}")
        p0, _, _, _, half_score = probabilities(g_root, panels)
        gap = max(abs(p0 - 0.5), abs(half_score - 0.5))
        assert abs(gap - 0.181557319241) < 1e-9
        print(f"  min worst half-score gap G:       t={g_root:.12f}, k={sqrt(8)*g_root:.12f}, G={gap:.12f}")
        _, a_sole, b_sole, draw, _ = probabilities(score_root, panels)
        assert abs(a_sole - b_sole) < 1e-9 and abs(draw - 0.065167252305) < 1e-9
        print(
            f"  equal depth-two half-scores:      t={score_root:.12f}, k={sqrt(8)*score_root:.12f}, "
            f"A={a_sole:.12f}, B={b_sole:.12f}, draw={draw:.12f}"
        )
        p0_d1 = probabilities(d1_root, panels)[0]
        k_d1 = sqrt(8) * d1_root
        assert abs(p0_d1 - 0.5) < 1e-9 and abs(k_d1 - (-0.441785936909)) < 1e-9
        print(f"  equal depth-one half-scores:      t={d1_root:.12f}, k={k_d1:.12f}, p0={p0_d1:.12f}")
    verify_cycles()


if __name__ == "__main__":
    main()
