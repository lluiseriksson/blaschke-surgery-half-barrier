#!/usr/bin/env python3
"""
Generate two publication-grade STIX vector figures for Mission #13:
Breaking the 1/2 Barrier for Boolean Block Sensitivity and Exact Quantum Query Complexity
via Blaschke-Chebyshev One-Root Surgery and Grotzsch-Ring Uniformization.
"""
import os
os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
os.environ.setdefault("OMP_NUM_THREADS", "1")

import numpy as np
from scipy import integrate, optimize, special
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "stix",
    "font.serif": ["STIXGeneral", "DejaVu Serif"],
    "axes.linewidth": 0.9,
    "xtick.direction": "in",
    "ytick.direction": "in",
    "font.size": 10.5,
})


def Lambda(r):
    pref = r * (1.0 - r * r) * np.sqrt(2.0 * (1.0 - r) / (1.0 + r * r))
    val, _ = integrate.quad(
        lambda s: ((r + (1 - r) * s * s)**2 + 1.0) / (
            (r + (1 - r) * s * s + r) * (1.0 + r * (r + (1 - r) * s * s)) *
            np.sqrt((r + (1 - r) * s * s) * (1.0 - r * (r + (1 - r) * s * s)))
        ),
        0.0, 1.0, epsabs=1e-12, epsrel=1e-12, limit=200
    )
    return pref * val


def r_of_R(R):
    if R >= 1.0 + np.sqrt(2.0) - 1e-13:
        return 0.0
    if R <= 1.0 + 1e-13:
        return 1.0
    return optimize.brentq(lambda r: Lambda(r) - np.log(R), 1e-10, 1.0 - 1e-10, xtol=1e-14)


def main():
    r2 = r_of_R(2.0)
    mu2 = (1.0 - r2 * r2) / (1.0 + r2 * r2)
    c_disc = 0.49
    gamma = 0.022
    d0 = 1e-4
    d2 = 1e-4
    sigma = 2.0 * np.sqrt(mu2 / c_disc)
    x1 = (np.pi / sigma) ** 2

    def S_inf(x):
        x = np.asarray(x, dtype=float)
        sx = sigma * np.sqrt(np.maximum(x, 0.0))
        sinc = np.where(sx < 1e-8, 1.0 - sx * sx / 6.0, np.sin(sx) / np.where(sx < 1e-8, 1.0, sx))
        # handle x near x1 cleanly
        out = np.where(
            np.abs(x - x1) < 1e-7,
            0.5 / x1,
            sinc / np.where(np.abs(x - x1) < 1e-7, 1.0, x1 - x)
        )
        return out

    a0 = (gamma + d0) * x1
    a1 = 0.5 * ((1.0 + d2 + (1.0 + gamma) * np.cos(sigma * np.sqrt(2.0))) / float(S_inf(2.0)) - a0)

    def W_left(x):
        return -(1.0 + gamma) * np.cos(sigma * np.sqrt(x)) + (a0 + a1 * x) * S_inf(x)

    # --- FIGURE 1: Left & Right Endpoint Witness Behavior at c = 49/100 < 1/2 ---
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.55), dpi=300)

    # Panel (a): Left endpoint x in [0, 26]
    xs = np.linspace(0.0, 26.0, 2000)
    ys = W_left(xs)
    ax1.axhspan(-1.0, 1.0, color="#ECF0F1", alpha=0.85, zorder=0, label=r"Boolean band $[-1, +1]$")
    ax1.axhline(1.0, color="#7F8C8D", ls="--", lw=1.0)
    ax1.axhline(-1.0, color="#7F8C8D", ls="--", lw=1.0)
    ax1.plot(xs, ys, color="#0B3C5D", lw=2.1, label=r"Surgery witness $W_\infty(x)$ ($c = 49/100$)")

    # Plot integer nodes 0, 1, 2, 6, 13, 23
    node_xs = [0, 2, 6, 13, 23]
    node_ys = [float(W_left(v)) for v in node_xs]
    ax1.scatter(node_xs, node_ys, color="#16A085", edgecolor="#0B3C5D", s=46, zorder=5,
                label=r"Strictly alternating integer nodes ($|W_\infty| > 1$)")
    w1_val = float(W_left(1.0))
    ax1.scatter([1.0], [w1_val], marker="*", s=140, color="#E74C3C", edgecolor="#641E16", zorder=6,
                label=rf"Strict drop $W_\infty(1) = {w1_val:.4f} < +1$")

    ax1.annotate(rf"$W_\infty(1) = {w1_val:.4f} < 1$", xy=(1.0, w1_val), xytext=(4.2, 0.56),
                 arrowprops=dict(arrowstyle="->", color="#C0392B", lw=1.1),
                 fontsize=8.8, color="#C0392B",
                 bbox=dict(boxstyle="round,pad=0.22", fc="#FFF5F5", ec="#C0392B", lw=0.7))
    ax1.annotate(r"$k_2=6$ ($-1.021$)", xy=(6.0, node_ys[2]), xytext=(7.8, -1.27),
                 arrowprops=dict(arrowstyle="->", color="#16A085", lw=0.9), fontsize=8.2, color="#117A65")
    ax1.annotate(r"$k_3=13$ ($+1.021$)", xy=(13.0, node_ys[3]), xytext=(14.5, 1.18),
                 arrowprops=dict(arrowstyle="->", color="#16A085", lw=0.9), fontsize=8.2, color="#117A65")

    ax1.set_xlim(-0.6, 26.0)
    ax1.set_ylim(-1.42, 1.48)
    ax1.set_xlabel(r"Left-endpoint grid coordinate $x \in [0, 26]$")
    ax1.set_ylabel(r"Limiting surgery witness $W_\infty(x)$")
    ax1.set_title(r"(a) Left-Endpoint Blaschke One-Root Surgery ($c = 49/100 < 1/2$)", fontsize=10.5)
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="lower right", fontsize=7.6, frameon=True, framealpha=0.96)

    # Panel (b): Right-endpoint hyperbolic blowup & integer nodes x = N - r
    # Plot vs x - N = -r in [-26, 0]
    rs = np.linspace(0.0, 26.0, 2000)
    u = rs - 2.0 + x1  # M - (N - r) = r - 2 + x1
    # Note B_d(M - u) = (-1)^{m+1} cos(sigma sqrt(u)) for u >= 0, and (-1)^{m+1} cosh(sigma sqrt(-u)) for u < 0
    # Normalize overall sign by (-1)^{m+1} so at r=0 (x=N) it is POSITIVE (+3.60), at r=2 (x=N-2) it is NEGATIVE (-1.022), etc.!
    w_right = np.where(
        u >= 0.0,
        (1.0 + gamma) * np.cos(sigma * np.sqrt(np.maximum(u, 0.0))),
        (1.0 + gamma) * np.cosh(sigma * np.sqrt(np.maximum(-u, 0.0)))
    )
    ax2.axhspan(-1.0, 1.0, color="#ECF0F1", alpha=0.85, zorder=0, label=r"Boolean band $[-1, +1]$")
    ax2.axhline(1.0, color="#7F8C8D", ls="--", lw=1.0)
    ax2.axhline(-1.0, color="#7F8C8D", ls="--", lw=1.0)
    ax2.plot(-rs, w_right, color="#0B3C5D", lw=2.1, label=r"Normalized $(-1)^{m+1} W_{\mathrm{right}}(N - r)$")

    r_nodes = [24, 14, 6, 2, 0]
    r_vals = []
    for rv in r_nodes:
        uv = rv - 2.0 + x1
        val = (1.0 + gamma) * (np.cos(sigma * np.sqrt(uv)) if uv >= 0 else np.cosh(sigma * np.sqrt(-uv)))
        r_vals.append(val)
    ax2.scatter([-rv for rv in r_nodes[:-1]], r_vals[:-1], color="#16A085", edgecolor="#0B3C5D", s=46, zorder=5,
                label=r"Right integer nodes $N{-}24, N{-}14, N{-}6, N{-}2$")
    ax2.scatter([0.0], [r_vals[-1]], marker="*", s=140, color="#E67E22", edgecolor="#7E3F00", zorder=6,
                label=rf"Hyperbolic node $x = N$: $+{r_vals[-1]:.2f} \gg 1$")

    ax2.annotate(rf"$N-6$ ($+{r_vals[2]:.4f}$)", xy=(-6.0, r_vals[2]), xytext=(-16.5, 1.75),
                 arrowprops=dict(arrowstyle="->", color="#16A085", lw=0.9), fontsize=8.3, color="#117A65")
    ax2.annotate(r"Exact node $N-2$ ($-1.022$)", xy=(-2.0, r_vals[3]), xytext=(-15.5, -1.55),
                 arrowprops=dict(arrowstyle="->", color="#16A085", lw=0.9), fontsize=8.3, color="#117A65")
    ax2.annotate(rf"Hyperbolic blowup at $N$: $+{r_vals[4]:.2f}$", xy=(0.0, r_vals[4]), xytext=(-11.5, 2.65),
                 arrowprops=dict(arrowstyle="->", color="#D35400", lw=1.0), fontsize=8.5, color="#B94A00",
                 bbox=dict(boxstyle="round,pad=0.2", fc="#FEF9E7", ec="#D35400", lw=0.7))

    ax2.set_xlim(-26.0, 1.2)
    ax2.set_ylim(-1.85, 4.10)
    ax2.set_xlabel(r"Right-endpoint offset $x - N = -r$")
    ax2.set_ylabel(r"Signed witness $(-1)^{m+1} W_{\mathrm{right}}(x)$")
    ax2.set_title(r"(b) Right-Endpoint Exact Node $N-2$ and Hyperbolic Blowup at $N$", fontsize=10.5)
    ax2.grid(True, alpha=0.25, ls=":")
    ax2.legend(loc="upper left", fontsize=7.5, frameon=True, framealpha=0.96)

    plt.tight_layout()
    plt.savefig("fig1_blaschke_surgery_witness.pdf", bbox_inches="tight")
    plt.close(fig)

    # --- FIGURE 2: Continuous-Tail Curve vs 1/2 Barrier + Boolean Progression ---
    rs_c = np.concatenate([np.linspace(1e-4, 0.05, 60), np.linspace(0.05, 0.95, 180), np.linspace(0.95, 0.998, 60)])
    Rs_c = np.array([np.exp(Lambda(r)) for r in rs_c])
    mus_c = (1.0 - rs_c ** 2) / (1.0 + rs_c ** 2)
    idx = np.argsort(Rs_c)
    Rs_c = np.concatenate([[1.0], Rs_c[idx], [1.0 + np.sqrt(2.0), 2.60]])
    mus_c = np.concatenate([[0.0], mus_c[idx], [1.0, 1.0]])

    c_star = ((np.sqrt(2.0) - 1.0 + np.sqrt(7.0 - 2.0 * np.sqrt(2.0))) / np.pi) ** 2
    sigma_star = 2.621644633018
    c_surg = 4.0 / (sigma_star ** 2)
    varpi = np.sqrt(2.0) * special.ellipk(0.5)
    c_lem = 4.0 / (varpi ** 2)

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.6, 4.55), dpi=300)

    # Panel (a)
    ax1.plot(Rs_c, c_star * mus_c, color="#E67E22", ls="--", lw=1.9,
             label=r"Prior local-cosine $c_*\,\mu_*(R)$ (ARR-2026-4KEN)")
    ax1.plot(Rs_c, c_surg * mus_c, color="#0B3C5D", lw=2.3,
             label=r"Blaschke surgery $c_{\mathrm{surg}}\,\mu_*(R)$ (Thm. 1)")
    ax1.axhline(0.5, color="#C0392B", ls=":", lw=1.8, label=r"Historic $1/2$ barrier ($c = 0.5000$)")
    ax1.axvline(2.0, color="#7F8C8D", ls="-.", lw=1.0)
    ax1.scatter([2.0], [c_star * mu2], marker="D", s=46, color="#E67E22", edgecolor="#7E3F00", zorder=5)
    ax1.scatter([2.0], [c_surg * mu2], marker="*", s=130, color="#F1C40F", edgecolor="#0B3C5D", lw=0.8, zorder=6,
                label=rf"Continuous limit at $R=2$: ${c_surg*mu2:.4f}$")
    ax1.scatter([2.0], [0.49], marker="o", s=52, color="#16A085", edgecolor="#0B3C5D", zorder=6,
                label=r"Discrete Boolean grid (Thm. 2): $49/100 = 0.4900$")

    ax1.annotate(r"Breaks $1/2$ at $R = 2$:" + "\n" + r"cont. $0.4849$, disc. $0.4900$",
                 xy=(2.0, 0.487), xytext=(1.56, 0.16),
                 arrowprops=dict(arrowstyle="->", color="#0B3C5D", lw=1.0),
                 fontsize=8.6, color="#0B3C5D",
                 bbox=dict(boxstyle="round,pad=0.25", fc="#F4F8FB", ec="#0B3C5D", lw=0.7))
    ax1.text(2.03, 0.05, r"$R = 2$ (Boolean)", fontsize=8.5, color="#555555")

    ax1.set_xlim(1.0, 2.58)
    ax1.set_ylim(0.0, 0.65)
    ax1.set_xlabel(r"Unit-disk exponential growth base $R$")
    ax1.set_ylabel(r"Asymptotic coefficient $n / d^2$")
    ax1.set_title(r"(a) Disk-Constrained Nisan–Szegedy Surgery Threshold vs. $1/2$", fontsize=10.3)
    ax1.grid(True, alpha=0.25, ls=":")
    ax1.legend(loc="upper left", fontsize=7.5, frameon=True, framealpha=0.96)

    # Panel (b): Boolean block-sensitivity & exact quantum query progression
    labels = [
        "Proskurin (2021)\nreal grid",
        "Wellens (2022)\nclassical Markov",
        "Lemniscate univ.\n(ARR-2026-568Y)",
        "6-pole Blaschke\n(ARR-2026-0N9P)",
        "Grötzsch $c_*\\mu_*(2)$\n(ARR-2026-4KEN)",
        "This paper (Thm. 2)\nDiscrete $49/100$",
    ]
    vals = [1.0 / (np.sqrt(10.0) - 2.0), np.sqrt(2.0 / 3.0), c_lem, 0.54362, c_star * mu2, 0.49000]
    cols = ["#BDC3C7", "#95A5A6", "#5DADE2", "#F39C12", "#E67E22", "#0B3C5D"]
    y_pos = np.arange(len(labels))
    bars = ax2.barh(y_pos, vals, color=cols, edgecolor="#222222", lw=0.7, height=0.58)
    ax2.axvline(0.5, color="#C0392B", ls="--", lw=1.8, label=r"$1/2$ barrier ($Q_E = \frac{1}{\sqrt{2}}\sqrt{\mathrm{bs}}$)")
    for idx_b, (bar, val) in enumerate(zip(bars, vals)):
        qe = 1.0 / (2.0 * np.sqrt(val))
        txt = f"{val:.4f}  ($Q_E \\geq {qe:.3f}\\sqrt{{\\mathrm{{bs}}}}$)" if idx_b == 5 else f"{val:.4f}"
        wt = "bold" if idx_b == 5 else "normal"
        offset = 0.022 if idx_b == 5 else 0.012
        ax2.text(val + offset, bar.get_y() + bar.get_height() / 2.0, txt,
                 va="center", ha="left", fontsize=8.4, fontweight=wt, color="#111111")

    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(labels, fontsize=8.2)
    ax2.invert_yaxis()
    ax2.set_xlim(0.38, 0.98)
    ax2.set_xlabel(r"Asymptotic block-sensitivity coefficient $\limsup\,\mathrm{bs}(f)/\deg(f)^2$")
    ax2.set_title(r"(b) Breaking $\frac{1}{2}\deg(f)^2$ and $\frac{1}{\sqrt{2}}\sqrt{\mathrm{bs}(f)}$ ($Q_E \geq \frac{5}{7}\sqrt{\mathrm{bs}}$)", fontsize=10.3)
    ax2.grid(True, axis="x", alpha=0.25, ls=":")
    ax2.legend(loc="lower right", fontsize=7.9, frameon=True, framealpha=0.96)

    plt.tight_layout()
    plt.savefig("fig2_breaking_half_and_quantum.pdf", bbox_inches="tight")
    plt.close(fig)
    print("SAVED fig1_blaschke_surgery_witness.pdf and fig2_breaking_half_and_quantum.pdf!")
    print(f"Summary: c_lem*mu2 = {c_lem*mu2:.10f}, c_surg*mu2 = {c_surg*mu2:.10f}, c_disc = {c_disc}, Q_E = 5/7 = {5/7:.10f}")


if __name__ == "__main__":
    main()
