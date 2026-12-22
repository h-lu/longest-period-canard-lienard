"""Exact identities for the bias, time, fold and peak comparisons.

Use Python 3 and SymPy with assertions enabled. The computations check
normalizations and finite expressions. The proofs of convergence, uniform
bounds and selection are in the article.
"""
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without Python's -O option to enable the checks.")

Q = sp.Rational
x, y, a = sp.symbols("x y a", real=True)
eps, nu = sp.symbols("eps nu", positive=True)
h = Q(1, 6)


def F(x):
    return x**2 / 2 + x**3 / 3


def zero(expr):
    assert sp.simplify(expr) == 0, expr


def bias_and_time():
    # The derivative of the affine involution is minus the identity.
    dx, dy = y - F(x), eps * (a - x)
    zero(h - y - F(-1 - x) + dx)
    zero(eps * ((-1 - a) - (-1 - x)) + dy)
    zero((-1 - a + Q(1, 2)) + (a + Q(1, 2)))

    # In Brizard and Carrico (8)-(9) the new time is t/(4 nu).
    u, Y, c = 2 * x + 1, 8 * y - Q(2, 3), 2 * a + 1
    local_eps = 1 / (16 * nu**2)
    zero(4 * nu * u.diff(x) * dx - nu * (Y + u - u**3 / 3))
    zero(4 * nu * Y.diff(y) * dy.subs(eps, local_eps) - (c - u) / nu)
    T = sp.Symbol("T", positive=True)
    zero(T / (4 * nu) / nu - 4 * local_eps * T)

    # Matzinger (E), with alpha = c. Here p_x denotes dp/dx.
    p, p_x = sp.symbols("p p_x")
    v, v_u = -p / 2, -p_x / 4
    residual = eps * p * p_x - F(x).diff(x) * p - a + x
    zero(16 * eps * v * v_u - ((1 - u**2) * v + c - u) - 2 * residual)
    # The two displayed terms in Brons (9) and Brizard and Carrico (68).
    E = 16 * eps
    c2 = 1 - E / 8 - 3 * E**2 / 32
    zero((c2 - 1) / 2 - (-eps - 12 * eps**2))

    g_dy = sp.cancel(F(x).diff(x) / (-x))
    outer_left = sp.integrate(g_dy, (x, -Q(3, 2), -1))
    ascent = sp.integrate(g_dy, (x, 0, -1))
    descent = sp.integrate(g_dy, (x, Q(1, 2), 0))
    assert (outer_left, ascent, descent) == (Q(1, 8), Q(1, 2), Q(5, 8))
    s = sp.Symbol("s", positive=True)  # 1-c^2 in the leading term of (53)
    outer = sp.limit(3 - s * sp.log((3 + s) / s), s, 0, dir="+")
    assert outer == 4 * (outer_left + descent) == 3
    assert 4 * (ascent + descent) == Q(9, 2)
    print("Reflection, bias recursion, time scales and slow times verified")


def upper_fold():
    # Equation (3.4) of De Maesschalck and Desroches, on the lower chart.
    u, chi, E = sp.symbols("u chi E")
    q = 1 + a - u * chi
    du = -u**2 * E * q / 2
    dchi = (h - u**2 - F(-1 + u * chi) - chi * du) / u
    zero(dchi / u - (-1 + chi**2 / 2 - u * chi**3 / 3 + chi * E * q / 2))
    X, v, delta = sp.symbols("X v delta")
    numerator = (h + delta**2 * v - F(-1 + delta * X)) / delta**2
    zero(numerator - (v + X**2 / 2 - delta * X**3 / 3))
    k = 2 ** Q(1, 3)
    # In Krupa and Szmolyan (2.16) use x2 = X/k^2 and y2 = -v/k.
    x2, y2 = X / k**2, -v / k
    zero(x2.diff(X) * (v + X**2 / 2) / y2.diff(v) - (y2 - x2**2))
    # For a solution of p'' = xi p, r = p'/p has r' = xi - r^2.
    r = sp.Symbol("r")
    zero(k**2 * y2.diff(v) * (y2 - r**2) - v - (k**2 * r)**2 / 2)
    theta = sp.Symbol("theta", real=True)
    Y = -sp.sqrt(2) * sp.tanh(theta / sp.sqrt(2))
    zero(Y.diff(theta) + 1 - Y**2 / 2)
    M, L = sp.symbols("M L", negative=True)
    zero((-1 / M + 1 / L) / (M - L) - 1 / (M * L))
    g = -1 / x
    assert g.subs(x, -1) - g.subs(x, Q(1, 2)) == 3
    # At the root M, H_u = -F'(M)/q > 0. Check the signed tube coefficient.
    slope, speed = sp.symbols("slope speed", positive=True)
    Fprime = -slope
    H_u = -Fprime / speed
    displacement = (-1 / Fprime) / (-H_u)
    zero(displacement - 1 / (Fprime * H_u))
    assert displacement.is_negative and (-Fprime * displacement).is_negative
    print("Fold charts, Airy substitution, moving crossing, slope and sign verified")


def height_difference():
    d, b, v = sp.symbols("d b v", positive=True)
    w = 2 * sp.sqrt(2) * d ** Q(3, 2) / (3 * eps)
    zero(eps * w.diff(d) - sp.sqrt(2 * d))
    # At d = sqrt(eps) v the elementary factors in (7.2) give eps^(11/4).
    zero(sp.sqrt(sp.sqrt(eps) * v) * eps**2 * sp.sqrt(eps)
         - eps ** Q(11, 4) * sp.sqrt(v))
    area = sp.integrate(sp.sqrt(v) * (v**2 - 1) * (v**2 - b),
                        (v, 0, sp.sqrt(b)))
    S = 16 * sp.sqrt(2) / 231 * b ** Q(7, 4) * (3 * b - 11)
    zero(-2 * sp.sqrt(2) * area - S)
    b0 = Q(11, 3)
    assert S.subs(b, 3) < 0 and S.subs(b, b0) == 0 and S.subs(b, 4) > 0
    assert S.diff(b).subs(b, b0).is_positive
    # Shallow endpoint in Lemma 17 with p = 1 and gamma = b.
    term = 2 * sp.sqrt(2) * b * eps**2 * sp.integrate(sp.sqrt(v), (v, 0, d))
    zero(term - 2 * b * eps**3 * w)
    assert term.subs(b, b0).is_positive
    print("Scaling, S(b), sign change and positive endpoint coefficient verified")


if __name__ == "__main__":
    bias_and_time()
    upper_fold()
    height_difference()
