#!/usr/bin/env python3
"""
Generate publication-grade 3-panel Computer Modern figure for Cycle 54 (ARR-2026-5WVW1BC9AM9QRTZS).
Outputs: figures/fig_f4_spectral_c54.pdf and figures/fig_f4_spectral_c54.png (300 DPI).
"""
import pathlib
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

plt.rcParams.update({
    "font.family": "serif",
    "mathtext.fontset": "cm",
    "font.size": 9.5,
    "axes.titlesize": 10.0,
    "axes.labelsize": 9.4,
    "xtick.labelsize": 8.4,
    "ytick.labelsize": 8.4,
    "legend.fontsize": 7.6,
    "axes.linewidth": 0.8,
})

OUT = pathlib.Path("figures")
OUT.mkdir(exist_ok=True)

fig, axes = plt.subplots(1, 3, figsize=(13.6, 4.45), dpi=300)
fig.subplots_adjust(left=0.055, right=0.985, top=0.85, bottom=0.17, wspace=0.28)

# ----------------------------------------------------------------------------
# Panel (a): F_4^n Stability Beyond 2/9 Ceiling (eta_0 = 249/1000, C_4_bar = 8/9)
# ----------------------------------------------------------------------------
ax = axes[0]
c4_lb = 0.6885
eta4 = 0.249
rp4 = 0.6693
rm4 = 0.3307
sig4 = ((1.0 - eta4) ** 2 - rm4) / (1.0 - rm4)

mu_vals = np.linspace(rp4 / 0.410, 2.90, 250)
var_vals = np.maximum(0.0, mu_vals - sig4 * mu_vals ** 2)
cant_vals = var_vals / (var_vals + (mu_vals - 1.0) ** 2)
nt_vals = np.minimum(1.0, rm4 * mu_vals)
comb_cd = np.maximum(cant_vals, c4_lb * cant_vals + (1.0 - c4_lb) * nt_vals)

M_vals = np.linspace(2.40, 2.90, 150)
match_cd1 = M_vals / 4.0 - (5.0 / 84.0) * (sig4 * M_vals ** 2 - 1.0)
nt_cd1 = rm4 * M_vals / 4.0

ax.axhline(c4_lb, color="#b22222", linestyle="--", linewidth=1.35, label=r"$c_4^{\mathrm{lb}} = 0.6885$")
ax.plot(mu_vals, comb_cd, color="#1f4e79", linewidth=1.9, label=r"$c=d$: Cantelli + $H(v^*)$")
ax.plot(M_vals, match_cd1, color="#d95f02", linewidth=1.9, label=r"$c=d+1$: 1-line Matching")
ax.plot(M_vals, nt_cd1, color="#2e8b57", linestyle=":", linewidth=1.6, label=r"$c=d+1$: non-trans $H(v^*)$")
ax.fill_between(mu_vals, comb_cd, c4_lb, where=(comb_cd < c4_lb), color="#1f4e79", alpha=0.07)

ax.set_xlim(1.60, 2.95)
ax.set_ylim(0.14, 0.78)
ax.set_xlabel(r"Coset mass ratio $\mu = |A|/|W|$ or $M = |A|/|W|$")
ax.set_ylabel(r"Upper bound on $\Pr[|F \cap A| = 1]$")
ax.set_title(r"(a) $\mathbb{F}_4^n$ stability at $\eta_0 = 249/1000$ ($\bar{C}_4 = 8/9$)")
ax.grid(True, linestyle=":", alpha=0.45)
ax.legend(loc="lower left", frameon=True, framealpha=0.94, edgecolor="#cccccc")

# ----------------------------------------------------------------------------
# Panel (b): Cycle 53 -> Cycle 54 Frontier Surges (q=4 overtakes q=3!)
# ----------------------------------------------------------------------------
ax = axes[1]
labels = [r"$q=4$" + "\n" + r"$d=2$", r"$q=4$" + "\n" + r"$d \geq 3$", r"$q=5$" + "\n" + r"$d \geq 3$"]
c53_vals = [1 / 6, 19 / 80, 2 / 3]
c54_vals = [2 / 9, 7 / 24, 17 / 25]
exact_caps = [3 / 4, 237 / 256, 596 / 625]

x = np.arange(len(labels))
w = 0.34
ax.bar(x - w / 2, c53_vals, width=w, color="#8fa8bf", edgecolor="#2b3a4a", linewidth=0.7, label="Cycle 53 (prior)")
ax.bar(x + w / 2, c54_vals, width=w, color="#1f4e79", edgecolor="#1a1a1a", linewidth=0.8, label="Cycle 54 (new)")

for idx, cap in enumerate(exact_caps):
    ax.plot([idx - 0.38, idx + 0.38], [cap, cap], color="#444444", linestyle="--", linewidth=1.0,
            label=r"$c_q(d_0, 0)$ exact gap" if idx == 0 else None)

# Mark q=3 ternary cap 219/1250 = 0.1752 and 1/5, 1/4 barriers
ax.axhline(219 / 1250, color="#b22222", linestyle=":", linewidth=1.15, label=r"$q=3$ cap ($219/1250$)")

top_tags = [r"$\mathbf{2/9}$" + "\n(+33.3%)", r"$\mathbf{7/24}$" + "\n(+22.8%)", r"$\mathbf{17/25}$" + "\n(+2.0%)"]
for idx, (val, tag) in enumerate(zip(c54_vals, top_tags)):
    ax.text(idx + w / 2, val + 0.02, tag, ha="center", va="bottom", fontsize=7.6, color="#1a1a1a")

ax.set_xticks(x)
ax.set_xticklabels(labels)
ax.set_ylim(0.0, 1.24)
ax.set_ylabel(r"Normalized gap $q^2 \left(\frac{q-1}{q} - \lambda^*_q(d,1)\right)$")
ax.set_title(r"(b) $q=4$ breaks $1/5$ & $1/4$; $q=5, d \geq 3 \to 17/25$")
ax.grid(True, axis="y", linestyle=":", alpha=0.45)
ax.legend(loc="upper center", ncol=2, frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=6.9, columnspacing=0.8, handlelength=1.6)

# ----------------------------------------------------------------------------
# Panel (c): Zero-Exception Universal Progression Reaching 99.89% of q=3 Cap
# ----------------------------------------------------------------------------
ax = axes[2]
cycles = ["C48", "C49", "C50", "C52", "C53", "C54"]
univ = [1 / 19, 1 / 12, 1 / 9, 1 / 7, 1 / 6, 7 / 40]
fracs = [r"$1/19$", r"$1/12$", r"$1/9$", r"$1/7$", r"$1/6$", r"$\mathbf{7/40}$"]

cx = np.arange(len(cycles))
ax.axhline(219 / 1250, color="#b22222", linestyle="--", linewidth=1.15, label=r"$q=3$ bottleneck ($219/1250 = 0.1752$)")
ax.plot(cx, univ, "-o", color="#d95f02", linewidth=2.1, markersize=6.4, markerfacecolor="#ffffff", markeredgewidth=1.8,
        label=r"Universal ($\forall q \geq 3, d \geq 2$)")
ax.fill_between(cx, 0, univ, color="#d95f02", alpha=0.10)

for i, (u, ft) in enumerate(zip(univ, fracs)):
    if i == 4:
        ax.text(i + 0.05, u - 0.011, ft, ha="center", va="top", fontsize=8.1, color="#333333")
    else:
        dy = 0.008 if i < len(univ) - 1 else 0.012
        ax.text(i, u + dy, ft, ha="center", va="bottom", fontsize=8.1,
                color="#b34700" if i == len(univ) - 1 else "#333333")

inset_text = (
    r"First time $q=4$ overtakes $q=3$:" + "\n"
    r"$\bullet$ $\forall q \geq 3, d \geq 2$: $7/(40q^2)$" + "\n"
    r"$\bullet$ $\forall q \geq 4, d \geq 2$: $2/(9q^2) > 1/(5q^2)$" + "\n"
    r"$\bullet$ $\forall q \geq 4, d \geq 3$: $7/(24q^2) > 1/(4q^2)$"
)
ax.text(
    0.04, 0.95, inset_text, transform=ax.transAxes,
    va="top", ha="left", fontsize=7.4,
    bbox=dict(boxstyle="round,pad=0.35", facecolor="#f7f9fc", edgecolor="#8aa0b8", linewidth=0.8),
)

ax.set_xticks(cx)
ax.set_xticklabels(cycles)
ax.set_xlim(-0.35, 5.45)
ax.set_ylim(0.0, 0.255)
ax.set_xlabel("Verified AIRR release cycle")
ax.set_ylabel(r"Universal constant $c$ in $\frac{q-1}{q} - \frac{c}{q^2}$")
ax.set_title(r"(c) Universal bound hits $99.89\%$ of $q=3$ cap")
ax.grid(True, linestyle=":", alpha=0.45)
ax.legend(loc="lower right", frameon=True, framealpha=0.94, edgecolor="#cccccc", fontsize=6.9)

fig.suptitle(
    r"Cycle 54: First Non-Prime Sub-Unit Constant $\bar{C}_4 = 8/9$ ($\eta_0 = 249/1000$), $q=4$ Overtakes $q=3$, and Universal $7/(40q^2)$",
    fontsize=10.6, fontweight="bold", y=0.965,
)

fig.savefig(OUT / "fig_f4_spectral_c54.pdf")
fig.savefig(OUT / "fig_f4_spectral_c54.png", dpi=300)
print("Generated figures/fig_f4_spectral_c54.pdf and figures/fig_f4_spectral_c54.png")
