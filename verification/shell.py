"""Dimensionless static initial data on 1 <= r <= 2."""
from math import exp, isclose, isfinite, pi, sin, sinh, sqrt

from scipy.integrate import quad, solve_ivp


def shell(epsilon):
    if not isfinite(epsilon) or not 0 < epsilon <= 1:
        raise ValueError("Outside the positive amplitude range of this benchmark")

    def energy(r):
        return (epsilon * pi * sin(2 * pi * (r - 1)))**2 / 2

    def stored(r):
        psi = epsilon * sin(pi * (r - 1))**2
        return 2 * sinh(psi / 2)**2

    def integral(f, lower=1):
        value, error = quad(f, lower, 2, epsabs=2e-13, epsrel=2e-13)
        if not isfinite(value) or not error < 1e-11:
            raise ArithmeticError("Quadrature failed")
        return value

    def weight(r):
        return exp(-2 * integral(lambda q: q * energy(q), r))

    def rhs(r, y):
        return [2 * r * (r * (stored(r) + energy(r)) - energy(r) * y[0])]

    def boundary(r, y):
        return r - y[0]

    boundary.terminal = True
    sol = solve_ivp(rhs, (1, 2), [0.], events=boundary, method="DOP853",
                    rtol=1e-12, atol=1e-14, max_step=0.02)
    if sol.status != 0 or sol.t[-1] != 2:
        raise ArithmeticError("Integration failed or reached the radial boundary")
    w = weight(1)
    mu = 2 * integral(lambda r: weight(r) * r**2 * (stored(r) + energy(r)))
    if not (0 < mu < 2 and 0 < w <= 1
            and isclose(w, exp(-3 * pi**2 * epsilon**2 / 4), abs_tol=1e-12, rel_tol=0)
            and isclose(mu, sol.y[0, -1], abs_tol=1e-11, rel_tol=0)):
        raise ArithmeticError("Shell consistency failure")
    return [epsilon, w, mu, w / sqrt(1 - mu / 2)]


def shells():
    return [shell(e) for e in (0.05, 0.10)]


if __name__ == "__main__":
    for row in shells():
        print("[Calculated]", "%.2f %.8f %.8f %.8f" % tuple(row))
