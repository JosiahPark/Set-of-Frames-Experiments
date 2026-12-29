"""Draw the result figures as SVG. No dependencies: python3 figures/make_figures.py"""
import json
import math
import os
from html import escape

OUT = os.path.dirname(os.path.abspath(__file__))
INK, MUTED, GRID, AXIS = "#1c1c1a", "#5f5e58", "#e6e5e0", "#8a897f"
BLUE, ORANGE, VIOLET = "#2a78d6", "#eb6834", "#4a3aa7"


def _load_tex():
    with open(os.path.join(OUT, "tex_cache.json")) as f:
        return json.load(f)


TEX = _load_tex()


class Svg:
    def __init__(self, w, h, title, desc):
        self.w, self.h = w, h
        self.o = [f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {w} {h}" width="{w}" height="{h}" '
                  'role="img" font-family="system-ui, -apple-system, Segoe UI, Helvetica, Arial, sans-serif">',
                  f"<title>{escape(title)}</title><desc>{escape(desc)}</desc>",
                  f'<rect width="{w}" height="{h}" fill="#ffffff"/>']
        self.text(24, 32, title, 17, INK, weight=600)

    def text(self, x, y, s, size=12, fill=MUTED, anchor="start", weight=400):
        self.o.append(f'<text x="{x:.1f}" y="{y:.1f}" font-size="{size}" fill="{fill}" '
                      f'text-anchor="{anchor}" font-weight="{weight}">{escape(s)}</text>')

    def line(self, x1, y1, x2, y2, stroke=GRID, width=1, extra=""):
        self.o.append(f'<line x1="{x1:.1f}" y1="{y1:.1f}" x2="{x2:.1f}" y2="{y2:.1f}" '
                      f'stroke="{stroke}" stroke-width="{width}" {extra}/>')

    def dot(self, x, y, r, fill, stroke="#ffffff", width=1, tip=""):
        t = f"<title>{escape(tip)}</title>" if tip else ""
        self.o.append(f'<circle cx="{x:.1f}" cy="{y:.1f}" r="{r}" fill="{fill}" stroke="{stroke}" '
                      f'stroke-width="{width}">{t}</circle>')

    def path(self, pts, stroke, width=2):
        d = "M" + " L".join(f"{x:.2f},{y:.2f}" for x, y in pts)
        self.o.append(f'<path d="{d}" fill="none" stroke="{stroke}" stroke-width="{width}" '
                      'stroke-linejoin="round"/>')

    def tex(self, key, x, y, size=16, fill=INK, anchor="start"):
        """Place a LaTeX snippet (typeset by render_tex.js) with its baseline at y."""
        t = TEX[key]
        vx, vy, vw, vh = t["viewBox"]
        w, h, k = vw * size / 1000, vh * size / 1000, size / 1000
        x -= {"start": 0, "middle": w / 2, "end": w}[anchor]
        self.o.append(f'<svg x="{x:.1f}" y="{y + vy * k:.1f}" width="{w:.1f}" height="{h:.1f}" '
                      f'viewBox="{vx} {vy} {vw} {vh}" color="{fill}" overflow="visible">{t["inner"]}</svg>')

    def save(self, name):
        with open(os.path.join(OUT, name), "w") as f:
            f.write("\n".join(self.o + ["</svg>"]) + "\n")


def theorem_a_c():
    s = Svg(900, 440, "Theorems A and C: which window degrees are safe at area δ",
            "For each rational area p/q below 1 a dot at height q-p, the lowest degree at which some "
            "polynomial-Gaussian window fails to be a frame. At irrational areas none fails.")
    s.text(24, 52, "Each dot: at δ = p/q (lowest terms), the lowest degree n = q − p at which some "
                   "window P(t)·exp(−ct²) with deg P = n is not a frame.")
    s.text(24, 69, "Every nonzero window of smaller degree gives a frame. "
                   "At irrational δ, every nonzero window of every degree does.")
    x0, x1, y0, y1, N = 70, 870, 380, 100, 8
    X = lambda d: x0 + d * (x1 - x0)
    Y = lambda n: y0 - (n - 0.4) * (y0 - y1) / N
    for n in range(1, N + 1):
        s.line(x0, Y(n), x1, Y(n))
        s.text(x0 - 12, Y(n) + 4, str(n), anchor="end")
    s.line(x0, y0, x1, y0, AXIS)
    for k, lab in enumerate(["0", "0.2", "0.4", "0.6", "0.8", "1"]):
        s.line(X(k / 5), y0, X(k / 5), y0 + 5, AXIS)
        s.text(X(k / 5), y0 + 20, lab, anchor="middle")
    s.text((x0 + x1) / 2, y0 + 42, "lattice area δ", anchor="middle")
    s.text(24, Y(N) - 14, "degree n")
    for n in range(1, N + 1):
        for p in range(1, 41):
            if math.gcd(p, n) == 1:
                d = p / (p + n)
                s.dot(X(d), Y(n), 3.5, BLUE, "none", 0, tip=f"δ = {p}/{p + n}: degree {n}")
    for p in (1, 2, 3, 4):
        s.text(X(p / (p + 1)), Y(1) + 19, f"{p}/{p + 1}", 11, anchor="middle")
    for p in (1, 3, 5):
        s.text(X(p / (p + 2)), Y(2) - 9, f"{p}/{p + 2}", 11, anchor="middle")
    s.text(x1, y0 + 42, "dots continue toward δ = 1 (numerators up to 40 shown)", 11, anchor="end")
    s.save("theorem-a-c.svg")


def theorem_e():
    s = Svg(900, 410, "Theorem E: frame sets of {h₀, …, hᵣ₋₂, hᵣ}",
            "For r = 1 to 4 the windows form a frame exactly for areas below r, except the areas r - 1/q.")
    s.text(24, 52, "Blue: frame.  Orange ring: not a frame.  "
                   "The exceptions are δ = r − 1/q (q = 1, 2, 3, …), piling up at the critical area δ = r.")
    x0, x1 = 190, 870
    X = lambda d: x0 + d * (x1 - x0) / 4.2
    rows = [("r = 1:  {h₁}", 1), ("r = 2:  {h₀, h₂}", 2), ("r = 3:  {h₀, h₁, h₃}", 3),
            ("r = 4:  {h₀, h₁, h₂, h₄}", 4)]
    for d in range(5):
        s.line(X(d), 80, X(d), 340)
        s.text(X(d), 358, str(d), anchor="middle")
    s.text((x0 + x1) / 2, 384, "lattice area δ", anchor="middle")
    for i, (lab, r) in enumerate(rows):
        y = 112 + i * 64
        s.text(24, y + 4, lab, 13, INK)
        s.line(X(0), y, X(r), y, BLUE, 5)
        s.line(X(r), y, X(4.2), y, AXIS, 1, 'stroke-dasharray="2 4"')
        for q in range(1, 13):
            h = r - 1 / q
            if h > 0:
                s.dot(X(h), y, 5, "#ffffff", ORANGE, 2, tip=f"δ = {r} − 1/{q}")
        s.dot(X(r), y, 6, ORANGE, "#ffffff", 2, tip=f"δ = {r}: critical area, not a frame")
        for q in (2, 3):
            h = r - 1 / q
            frac = f"{r * q - 1}/{q}"
            s.text(X(h), y - 12, frac, 10, anchor="middle")
    s.text(24, 403, "r = 1 is the frame set of the first Hermite function h₁ (Faulhuber–Petersen). "
                    "Ringed points shown for q ≤ 12.", 11)
    s.save("theorem-e.svg")


def section7():
    lm, lp = -0.0008591948380595, 0.1600141379299545
    g = lambda lam, t: (t * t - lam) * math.exp(-math.pi * t * t)
    s = Svg(900, 600, "§7: two windows that are not frames at area 3/5",
            "g(t) = (t^2 - lambda) exp(-pi t^2) for lambda- (strictly positive) and lambda+ (changes sign).")
    s.o.append('<rect x="190" y="50" width="520" height="62" rx="8" fill="#f5f4f0"/>')
    s.tex("g_def", 450, 91, 28, anchor="middle")
    s.tex("lam_minus", 300, 143, 18, anchor="middle")
    s.tex("lam_plus", 600, 143, 18, anchor="middle")
    s.line(204, 137, 220, 137, BLUE, 4)
    s.line(512, 137, 528, 137, ORANGE, 4)
    s.tex("lattice", 450, 176, 15, MUTED, "middle")

    def panel(x0, x1, tmax, ymin, ymax, yticks, xticks, curves):
        yb, yt = 540, 236
        X = lambda t: x0 + (t + tmax) / (2 * tmax) * (x1 - x0)
        Y = lambda v: yb - (v - ymin) / (ymax - ymin) * (yb - yt)
        for v in yticks:
            s.line(x0, Y(v), x1, Y(v), AXIS if v == 0 else GRID)
            s.text(x0 - 8, Y(v) + 4, f"{v:g}", 13, anchor="end")
        for t in xticks:
            s.text(X(t), yb + 22, f"{t:g}", 13, anchor="middle")
        s.tex("t", (x0 + x1) / 2, yb + 44, 17, MUTED, "middle")
        for lam, col in curves:
            s.path([(X(t), Y(g(lam, t))) for t in [-tmax + 2 * tmax * i / 400 for i in range(401)]], col, 2.5)
        return X, Y

    X, Y = panel(70, 500, 2.0, -0.18, 0.16, [-0.15, -0.1, -0.05, 0, 0.05, 0.1, 0.15],
                 [-2, -1, 0, 1, 2], [(lm, BLUE), (lp, ORANGE)])
    s.tex("gm", X(-1.72), Y(0.142), 16)
    s.line(X(-1.72) - 20, Y(0.142) - 5, X(-1.72) - 6, Y(0.142) - 5, BLUE, 4)
    s.tex("gp", X(0.38), Y(-0.14), 16)
    s.line(X(0.38) - 20, Y(-0.14) - 5, X(0.38) - 6, Y(-0.14) - 5, ORANGE, 4)
    X, Y = panel(585, 870, 0.105, 0.0, 0.012, [0, 0.003, 0.006, 0.009, 0.012],
                 [-0.1, 0, 0.1], [(lm, BLUE)])
    s.tex("zoom", (585 + 870) / 2, 214, 15, anchor="middle")
    s.dot(X(0), Y(g(lm, 0)), 5, BLUE, tip="g₋(0) = −λ₋ ≈ 0.000859")
    s.tex("gm_zero", X(0), Y(0.0088), 15, anchor="middle")
    s.line(X(0), Y(0.0088) + 10, X(0), Y(g(lm, 0)) - 9, AXIS)
    s.save("section7.svg")


def assumptions():
    s = Svg(900, 470, "What each Lean result assumes",
            "Which of the three unproved analytic inputs each Lean result depends on.")
    s.text(24, 52, "A filled dot means the Lean proof takes that input as a hypothesis. "
                   "The three inputs are not proved in Lean.")
    cols = [("Lemma 2.1", "kernel criterion", BLUE), ("Metaplectic", "covariance", VIOLET),
            ("Density", "theorem", ORANGE)]
    xs = [470, 620, 760]
    for x, (a, b, c) in zip(xs, cols):
        s.text(x, 86, a, 13, INK, "middle", 600)
        s.text(x, 103, b, 12, anchor="middle")
    rows = [
        ("Theorem A, frames for every window", (1, 1, 0)), ("Theorem A, the converse", (1, 1, 1)),
        ("Theorem C, failure in exact degree q − p", (1, 1, 0)), ("Theorem D, degree-profile criterion", (1, 1, 0)),
        ("Theorem E, exact frame set", (1, 1, 1)), ("§7, neither window is a frame", (1, 0, 0)),
        ("§7, root brackets and positivity", (0, 0, 0)), ("Lemmas 3.1, 3.2, 5.1", (0, 0, 0)),
        ("Key inequality m_N ≤ Nδ", (0, 0, 0)), ("Theorem B", None)]
    for i, (lab, need) in enumerate(rows):
        y = 134 + i * 31
        if i % 2 == 0:
            s.o.append(f'<rect x="16" y="{y - 16}" width="868" height="31" fill="#f5f4f0"/>')
        s.text(24, y + 4, lab, 13, INK)
        if need is None:
            s.text(620, y + 4, "not formalized", 12, anchor="middle")
        elif not any(need):
            s.text(620, y + 4, "none: proved outright", 12, anchor="middle")
        else:
            for x, n, (_, _, c) in zip(xs, need, cols):
                if n:
                    s.dot(x, y, 7, c)
                else:
                    s.dot(x, y, 3, GRID, AXIS)
    s.save("assumptions.svg")


if __name__ == "__main__":
    theorem_a_c()
    theorem_e()
    section7()
    assumptions()
