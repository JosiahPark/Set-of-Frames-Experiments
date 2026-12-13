"""Reproduce the two Section 7 brackets with integer interval arithmetic.

Run with Python 3.9+ and no dependencies. Each pair (a,b) encloses a real
number in [a/S,b/S]. All endpoint rounding is outward, including for negatives.
This checks the pencil calculation, assuming the manuscript's parity reduction.
"""
from functools import lru_cache

DIGITS = 260
S = 10**DIGITS
ONE = (S, S)


def add(x, y):
    return x[0] + y[0], x[1] + y[1]


def scale(x, a, b=1):
    if b <= 0:
        raise ValueError("expected a positive denominator")
    lo, hi = sorted((x[0]*a, x[1]*a))
    return lo//b, -(-hi//b)


def sub(x, y):
    return add(x, scale(y, -1))


def mul(x, y):
    ends = [a*b for a in x for b in y]
    return min(ends)//S, -(-max(ends)//S)


def sign(x):
    if x[0] > 0:
        return 1
    if x[1] < 0:
        return -1
    raise ArithmeticError("interval includes zero")


def atan_inv(n):
    # Consecutive partial sums bracket atan(1/n) by alternating remainders.
    total = (0, 0)
    for j in range(DIGITS + 1):
        term = scale(ONE, (-1)**j, (2*j+1)*n**(2*j+1))
        nxt = add(total, term)
        if max(map(abs, term)) <= 1:
            return min(total[0], nxt[0]), max(total[1], nxt[1])
        total = nxt
    raise ArithmeticError("arctangent did not converge")


# Machin's formula
PI = sub(scale(atan_inv(5), 16), scale(atan_inv(239), 4))
BETA = scale(PI, 5, 3)


def exp_neg(x):
    # Reduce to 0 <= x/4096 <= 1, bracket by consecutive Taylor sums,
    # then restore the argument by twelve interval squarings.
    if not 0 <= x[0] <= x[1] <= 4096*S:
        raise ValueError("argument outside reduction range")
    t = scale(x, -1, 4096)
    total = term = ONE
    for j in range(1, DIGITS+1):
        term = scale(mul(term, t), 1, j)
        nxt = add(total, term)
        if max(map(abs, term)) <= 1:
            result = min(total[0], nxt[0]), max(total[1], nxt[1])
            for _ in range(12):
                result = mul(result, result)
            return result
        total = nxt
    raise ArithmeticError("exponential did not converge")


@lru_cache(None)
def weight(v, beta):
    return exp_neg(scale(beta, v*v, 100))


def entry(u, d, beta):
    # u represents tenths. For |ell|=j>=9 and beta>=1 use the majorant
    # (3j+1.7)^2 exp(-(3j-1.7)^2). Its ratio is <= 2 exp(-160) < 1/2.
    # Two tails cost at most four first majorants.
    total = (0, 0)
    for ell in range(-8, 9):
        v = u - 30*ell
        total = add(total, scale(weight(abs(v), beta), (-1 if ell%2 else 1)*v**d, 10**d))
    return add(total, (-TAIL, TAIL))


def matrix(d, beta=BETA):
    return (entry(3, d, beta), sub(entry(-7, d, beta), entry(-17, d, beta)),
            entry(9, d, beta), sub(entry(-1, d, beta), entry(-11, d, beta)))


def det(m):
    a, b, c, d = m
    return sub(mul(a, d), mul(b, c))


def pencil(lam):
    return det([sub(b, mul(scale(lam, 3, 5), a)) for a, b in zip(B0, B2)])


def bracket(left, expected):
    # Refine the published decimal cell by testing all ten subcells.
    # Each step keeps an opposite-sign pair of exact decimal endpoints.
    unit = S//10**15
    lo = left*unit
    hi = lo + unit

    def at(x):
        return sign(pencil((x, x)))

    if (at(lo), at(hi)) != (expected, -expected):
        raise ArithmeticError("published endpoints failed")
    while unit > S//10**60:
        unit //= 10
        hi = next(x for x in range(lo+unit, hi+1, unit) if at(x) == -expected)
        lo = hi - unit
    if (at(lo), at(hi)) != (expected, -expected):
        raise ArithmeticError("refined endpoints failed")

    def decimal(x):
        return ("-" if x < 0 else "") + "0." + str(abs(x)//unit).zfill(60)

    return decimal(lo), decimal(hi)


def cover(lo, hi):
    """Certify both determinant signs throughout [lo/S, hi/S]."""
    beta = (lo, hi)
    if det(matrix(0, beta))[0] > 0 and det(matrix(2, beta))[1] < 0:
        return 1
    if hi-lo <= S//10**6:
        raise ArithmeticError(f"unresolved beta interval {beta}")
    mid = (lo+hi)//2
    return cover(lo, mid) + cover(mid, hi)


if __name__ == "__main__":
    if BETA[0] <= S or 2*exp_neg(scale(ONE, 160))[1] >= S//2:
        raise ArithmeticError("tail ratio bound failed")
    TAIL = scale(exp_neg(scale(ONE, 253**2, 100)), 4*287**2, 100)[1]
    if 2*TAIL >= S//10**220:
        raise ArithmeticError("matrix tail bound failed")
    B0, B2 = matrix(0), matrix(2)
    if sign(det(B0)) != 1:
        raise ArithmeticError("expected positive determinant")
    print("Entry tails < 10^-220 and det(B0) > 0")
    for name, left, expected in [("lambda_minus", -859194838060, 1),
                                 ("lambda_plus", 160014137929954, -1)]:
        lower, upper = bracket(left, expected)
        print(lower, "<", name, "<", upper)
    cells = cover(S, 527*S//100)
    print(f"det(B0) > 0 > det(B2) on [1, 5.27] ({cells} intervals)")
