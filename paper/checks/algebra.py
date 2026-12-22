"""Optional cross-checks of finite identities in the article.

Use Python 3 and SymPy, with assertions enabled. All arithmetic is exact.
No ordinary differential equation is integrated by this script.
"""
from math import comb
import sympy as sp

if not __debug__:
    raise RuntimeError("Run without Python's -O option to enable the checks.")

x, y, e, a = sp.symbols("x y epsilon a")
F = x**2 / 2 + x**3 / 3
h = sp.Rational(1, 6)


def zero(expression):
    assert sp.cancel(expression) == 0, expression


def check_cubic():
    """The two coordinate conventions, divergence and lower-fold recursion."""
    u, v = 2 * x + 1, 8 * y - sp.Rational(2, 3)
    c = 1 + 2 * a
    zero(8 * (y - F) - (v - u**3 / 3 + u))
    zero(32 * e * (a - x) - 16 * e * (c - u))
    zero(F.subs(x, -1 - x) - (h - F))
    zero(-F.diff(x) - F.diff(x, 2).subs(x, a) * (a - x)
         + F.diff(x).subs(x, a) + (x - a)**2)
    p0 = sp.cancel(x / F.diff(x))
    p1 = (x**2 + 3 * x + 3) / (1 + x)**4
    p = p0 + e * p1
    residual = F.diff(x) * p - e - 12 * e**2 - x - e * p * p.diff(x)
    for i in (0, 1):
        zero(residual.expand().coeff(e, i))
    zero(residual.expand().coeff(e, 2).subs(x, 0))
    limits = (x, -1, sp.Rational(1, 2))
    zero(sp.integrate(1 / p0, limits) - sp.Rational(9, 8))
    zero(sp.integrate(F.diff(x) / p0, limits) - sp.Rational(9, 64))
    zero(3 * 2 * (F.diff(x, 3) / 3 - 1) - 1 + 3)
    print("Cubic change of variables, bias coefficients, periods, divergence passed")


def check_split():
    """Differentiate the divided difference and test the bias dependence."""
    A, C, t, D, H, slope = sp.symbols("A C t D H slope")
    g = A + t * C
    den = (1 + a * A)**2 - a**2 * t**2 * C**2
    zero(g / (1 + a * g)
         - (A / (1 + a * A) - a * t**2 * C**2 / ((1 + a * A) * den)
            + t * C / den))
    affine = (1 + slope * D) / (1 + a * (1 + slope * D))
    zero(affine.diff(D, 2) + 2 * a * slope**2 / (1 + a * (1 + slope * D))**3)
    # Check the coefficient used in the example directly by integration.
    secant = sp.cancel((H**4 - D**4) / (H - D))
    c4 = sp.integrate(secant.diff(D).subs(H, D * t**2), (t, -1, 1)) / 2
    zero(c4 - sp.Rational(58, 15) * D**2)
    print("Signed decomposition, affine bias term and c4 passed")


def positive_bernstein(expr, w):
    """Certify positivity for 5/3 <= w <= 2, including sqrt(3) <= w <= 2."""
    z = sp.Symbol("z")
    poly = sp.Poly(expr.subs(w, (5 + z) / 3), z)
    degree = poly.degree()
    for i in range(degree + 1):
        coeff = sum(poly.nth(k) * sp.Rational(comb(i, k), comb(degree, k))
                    for k in range(i + 1))
        assert coeff > 0, (expr, i, coeff)


def check_polynomial():
    """Polynomial forcing, local jets and integral deciding the ordering."""
    t, D = sp.symbols("t D")
    w = sp.Symbol("w", positive=True)
    b = w**2
    c = (1 + b) * sp.Rational(15, 58)
    phi = -1 + w * D - b * D**2 + b * w * D**3 - (b**2 + c) * D**4
    C0 = -phi.subs(D, h) - sp.Rational(1, 16)
    C1 = 11 * C0 - sp.Rational(7, 16)
    C2 = 66 * C0 - sp.Rational(113, 16) + phi.diff(D).subs(D, h) / 2
    W = t**9 / 16 + t**11 * (C0 + C1 * (1 - t) + C2 * (1 - t)**2)
    psi = sp.Poly(phi.subs(D, h - F) + W.subs(t, x + 1), x)
    assert psi.degree() == 13
    assert [psi.nth(i) for i in range(3)] == [0, 1, 0]
    for i in range(3, 14):
        positive_bernstein(psi.nth(i) - (100 if i == 3 else 0), w)
    for pol in (C0, C1, C2, 11 * C0 - C1, 66 * C0 - C2):
        positive_bernstein(pol, w)
    W3 = sp.Poly(W.subs(t, x + 1), x).nth(3)
    zero(W3 - (286 * C0 - sp.Rational(387, 8) + 11 * phi.diff(D).subs(D, h) / 2))
    positive_bernstein(W3 - 116, w)
    # H is quadratic at t=0, so zeta*H^4 agrees with t*H^4 through order 9.
    H = (h - F.subs(x, t - 1)).expand()
    zero(H - t**2 / 2 + t**3 / 3)
    gjet = 1 + w * H - c * H**4 + t * H**4
    jet_error = sp.Poly(psi.as_expr().subs(x, t - 1) * gjet + 1, t)
    for i in range(10):
        zero(jet_error.nth(i))
    d, u = sp.symbols("d u", positive=True)
    Pi = d**4 - sp.Rational(58, 15) * c * e * d**2 + w**2 * e**2
    zero(Pi.subs(d, sp.sqrt(e) * u) - e**2 * (u**2 - 1) * (u**2 - b))
    primitive = sp.integrate(sp.sqrt(u) * (u**2 - 1) * (u**2 - b), (u, 0, w))
    zero(primitive - 8 * w**sp.Rational(7, 2) * (11 - 3 * b) / 231)
    assert primitive.subs(w, sp.sqrt(sp.Rational(11, 3))) == 0
    print("Degree-13 forcing, coefficient signs, fold jets and height integral passed")


if __name__ == "__main__":
    check_cubic()
    check_split()
    check_polynomial()
