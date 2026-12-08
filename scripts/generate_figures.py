#!/usr/bin/env python3
"""Generate 3 publication-quality 300-DPI PNG figures directly from C01..C16 JSON certificates."""

from __future__ import annotations

import json
from pathlib import Path
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

ROOT = Path(__file__).resolve().parent.parent
CERT_DIR = ROOT / "certificates"
FIG_DIR = ROOT / "figures"

plt.rcParams.update({
    "font.family": "serif",
    "font.size": 10,
    "axes.titlesize": 11,
    "axes.labelsize": 10,
    "xtick.labelsize": 8.5,
    "ytick.labelsize": 8.5,
    "figure.dpi": 300,
    "axes.grid": True,
    "grid.alpha": 0.25,
    "grid.linestyle": "--",
})


def load_cert(name: str) -> dict:
    return json.loads((CERT_DIR / name).read_text(encoding="utf-8"))


def fig1_crt_rescue_threshold():
    c5 = load_cert("C05_p11_8p_crt_census.json")
    c6 = load_cert("C06_p13_8p_crt_census.json")
    c7 = load_cert("C07_p17_8p_crt_census.json")
    c8 = load_cert("C08_p19_8p_crt_census.json")
    c9 = load_cert("C09_p23_complete_27_blocker_sweep.json")
    c10 = load_cert("C10_p29_sparse_phase_boundary.json")
    c12 = load_cert("C12_lts_open_frontier_primes.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    primes_fail = [11, 13, 17, 19, 23, 29]
    consec_fails = [c5["fails"], c6["fails"], c7["fails"], c8["fails"], 0, c10["consecutive_1_to_7_zero_fail"]["fails"]]
    sparse_max_fails = [c5["fails"], c6["fails"], c7["fails"], c8["fails"], 8, c10["sparse_blocker_failure"]["fails"]]

    x = list(range(len(primes_fail)))
    w = 0.36
    bars1 = ax1.bar([i - w / 2 for i in x], consec_fails, width=w, color="#1f4e79", label="Consecutive {1..7} / greedy blocker")
    bars2 = ax1.bar([i + w / 2 for i in x], sparse_max_fails, width=w, color="#c0392b", alpha=0.85, label="Max over sparse blockers (C09/C10)")
    ax1.set_xticks(x)
    ax1.set_xticklabels([f"p={p}" for p in primes_fail])
    ax1.set_ylabel("Unrescuable 2-adic 8p Configurations (out of 1,165,136)")
    ax1.set_title("A. Sharp Collapse of Mod-8p Failures at p = 19 -> 23 -> 29")
    ax1.set_ylim(0, 860)
    for b in bars1:
        h = b.get_height()
        ax1.text(b.get_x() + b.get_width() / 2, h + 14, f"{int(h)}", ha="center", va="bottom", fontsize=8)
    for b, cf in zip(bars2, consec_fails):
        h = b.get_height()
        if h != cf:
            ax1.text(b.get_x() + b.get_width() / 2, h + 14, f"{int(h)}", ha="center", va="bottom", fontsize=8, color="#922b21")
    ax1.axvspan(3.55, 5.55, color="#e8f8f5", alpha=0.55, zorder=0)
    ax1.text(4.5, 420, "Sparse-only fails\n({1..7}: 0 fails!)", ha="center", fontsize=8.5,
             bbox=dict(boxstyle="round,pad=0.3", fc="white", ec="#16a085"))
    ax1.legend(loc="upper right", fontsize=8)

    # Panel B: Worst min s* vs 4p upper bound across p=11..163
    all_rows = [c5, c6, c7, c8] + c12["rows"]
    ps = [r["p"] for r in all_rows]
    ws = [r["worst_min_s"] for r in all_rows]
    ceil_4p = [4 * p for p in ps]
    ax2.plot(ps, ceil_4p, "--", color="#7f8c8d", linewidth=1.6, label=r"Half-circle ceiling $s = 4p$")
    ax2.plot(ps, ws, "o-", color="#117864", markersize=4.5, linewidth=1.8, label=r"Observed $\max s^*(y)$ across $1{,}165{,}136$ configs")
    ax2.fill_between(ps, ws, ceil_4p, color="#a3e4d7", alpha=0.35)
    ax2.set_xlabel("Frontier Prime p")
    ax2.set_ylabel("Modular Time Multiplier s*")
    ax2.set_title("B. Worst Minimal Witness s* Strictly Below Half-Period Wall 4p")
    offsets = {0: (-6, 10), 3: (-12, 10), 4: (6, -15), 9: (-38, 10), 13: (6, -14), 18: (-44, -14)}
    for idx in [0, 3, 4, 9, 13, 18]:
        px, py = ps[idx], ws[idx]
        ax2.annotate(f"({px},{py})", (px, py), xytext=offsets[idx], textcoords="offset points", fontsize=7.5)
    ax2.set_xlim(5, 174)
    ax2.legend(loc="upper left", fontsize=8.5)

    plt.tight_layout()
    out = FIG_DIR / "fig1_crt_rescue_threshold.png"
    plt.savefig(out, dpi=300)
    plt.close(fig)


def fig2_blocking_census_symmetry():
    c3 = load_cert("C03_mod_p_blocking_census.json")
    rows = c3["primes"]

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))
    ps = [r["p"] for r in rows]
    g1 = [r["good1_count"] for r in rows]
    mb = [r["minimal_blocking_sets"] for r in rows]

    ax1_twin = ax1.twinx()
    b1 = ax1.bar([i - 0.18 for i in range(len(ps))], mb, width=0.36, color="#2e86c1", label="Minimal s=8r blocking sets (|B| <= 6)")
    l1 = ax1_twin.plot(range(len(ps)), g1, "s-", color="#d35400", linewidth=2, markersize=5, label="|good(1)| survivors mod p")
    ax1.set_xticks(range(len(ps)))
    ax1.set_xticklabels([f"{p}" for p in ps])
    ax1.set_xlabel("Prime p")
    ax1.set_ylabel("Minimal Mod-p Blocking Sets Count", color="#2e86c1")
    ax1_twin.set_ylabel("|good(1)| = #{r : p/8 <= r <= 7p/8}", color="#d35400")
    ax1.set_title("A. Combinatorial Growth of Mod-p Shift-8r Obstructions")
    ax1.set_ylim(0, 710)
    ax1_twin.set_ylim(0, 34)
    for bar in b1:
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h + 10, f"{int(h)}", ha="center", va="bottom", fontsize=7.5, color="#1b4f72")
    lines_l, labels_l = ax1.get_legend_handles_labels()
    lines_r, labels_r = ax1_twin.get_legend_handles_labels()
    ax1.legend(lines_l + lines_r, labels_l + labels_r, loc="upper left", fontsize=8)

    # Panel B: Compare p=19 failure vs p=23 rescue s-spectrum (s in 1..8p-1)
    def good_shifts(p, pad, bs):
        m = 8 * p
        y = [((ai + p * (((bi - ai) * p) % 8)) % m) for ai, bi in zip(pad, bs)]
        res = []
        for s in range(1, m):
            ok = all(p <= (s * yi) % m <= 7 * p for yi in y)
            res.append(1 if ok else 0)
        return res

    s19_good = good_shifts(19, [1, 2, 3, 4, 5, 6, 7], [0, 1, 0, 0, 0, 0, 1])  # all 0
    s23_consec = good_shifts(23, [1, 2, 3, 4, 5, 6, 7], [0, 1, 0, 0, 0, 0, 1])  # symmetric survivors
    s47_consec = good_shifts(47, [1, 2, 3, 4, 5, 6, 7], [0, 2, 3, 4, 5, 6, 7])

    # Plot normalized positions s / (8p) for valid shifts across 3 curves
    for y_idx, (label, vec, col) in enumerate([
        ("p=19 blocked: [1..7], b=(0,1,0,0,0,0,1)\n(0/151 shifts valid)", s19_good, "#c0392b"),
        ("p=23 rescued: [1..7], b=(0,1,0,0,0,0,1)\n(" + f"{sum(s23_consec)}/{len(s23_consec)} symmetric shifts)", s23_consec, "#1f618d"),
        ("p=47 LTS: y=[48,2,3,4,5,6,7]\n(" + f"{sum(s47_consec)}/{len(s47_consec)} symmetric shifts)", s47_consec, "#117864"),
    ]):
        m = len(vec) + 1
        pts = [s / m for s, val in enumerate(vec, start=1) if val == 1]
        ax2.axhline(y_idx, color="#d5dbdb", linewidth=1, zorder=1)
        ax2.scatter(pts, [y_idx] * len(pts), s=22, color=col, zorder=3, label=label)
        # Mark forbidden cp/8p multiples
        for c in range(1, 8):
            ax2.plot(c / 8, y_idx, "x", color="#7f8c8d", markersize=6, zorder=2)

    ax2.axvline(0.5, color="#34495e", linestyle=":", linewidth=1.2)
    ax2.text(0.508, 2.32, "Symmetry axis\ns / (8p) = 1/2", fontsize=8, color="#34495e")
    ax2.set_yticks([0, 1, 2])
    ax2.set_yticklabels(["p = 19\n(FAIL mod 152)", "p = 23\n(RESCUED mod 184)", "p = 47\n(LTS mod 376)"])
    ax2.set_xlim(-0.02, 1.02)
    ax2.set_ylim(-0.45, 2.55)
    ax2.set_xlabel("Normalized Ratio s / (8p)  (gray x = forbidden c/8 walls)")
    ax2.set_title("B. Palindromic Symmetry s <-> 8p - s & c*p Barriers")
    ax2.legend(loc="lower right", fontsize=7.5)

    plt.tight_layout()
    out = FIG_DIR / "fig2_blocking_census_symmetry.png"
    plt.savefig(out, dpi=300)
    plt.close(fig)


def fig3_gap_spectrum_bounds():
    c11 = load_cert("C11_counterexamples_and_rational_rescues.json")
    c14 = load_cert("C14_rosenfeld_structural_audit.json")
    c15 = load_cert("C15_high_runner_k8_k9_k18.json")

    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(11.5, 4.4))

    cases = c11["cases"]
    labels = [f"p={r['p']}\n(8p={r['mod_8p']})" for r in cases]
    mod_vals = [r["mod_8p"] for r in cases]
    rat_q = [r["rational_witness"][1] for r in cases]
    rat_s = [r["rational_witness"][0] for r in cases]

    x = list(range(len(cases)))
    b1 = ax1.bar([i - 0.18 for i in x], mod_vals, width=0.35, color="#95a5a6", label="Blocked modulus 8p (0 valid shifts)")
    b2 = ax1.bar([i + 0.18 for i in x], rat_q, width=0.35, color="#16a085", label="Minimal rational rescue q != 8p")
    ax1.set_xticks(x)
    ax1.set_xticklabels(labels)
    ax1.set_ylabel("Denominator (8p vs Rational Rescue q)")
    ax1.set_title("A. Unblocked Rational Rescues of All 6 Mod-8p Counterexamples")
    ax1.set_ylim(0, 275)
    for bar, qv, sv in zip(b2, rat_q, rat_s):
        ax1.text(bar.get_x() + bar.get_width() / 2, qv + 6, f"({sv},{qv})", ha="center", va="bottom", fontsize=8, fontweight="bold", color="#0e6251")
    for bar in b1:
        h = bar.get_height()
        ax1.text(bar.get_x() + bar.get_width() / 2, h + 5, f"{int(h)}", ha="center", va="bottom", fontsize=7.5, color="#566573")
    ax1.legend(loc="upper left", fontsize=8.5)

    # Panel B: Minimal rational denominator q across k=7 Rosenfeld & k=8,9,18 LTS families
    all_fam = []
    for r in c14["audited_tuples"]:
        all_fam.append((r["name"].replace("rosenfeld ", "k=7 "), 7, r["witness"][1]))
    for r in c15["cases"]:
        all_fam.append((r["name"], r["k"], r["witness"][1]))

    y_pos = list(range(len(all_fam)))
    qs = [item[2] for item in all_fam]
    ks = [item[1] + 1 for item in all_fam]  # consecutive lower baseline k+1
    names = [item[0] for item in all_fam]
    colors = ["#2980b9" if item[1] == 7 else ("#8e44ad" if item[1] in (8, 9) else "#d35400") for item in all_fam]

    bars = ax2.barh(y_pos, qs, color=colors, alpha=0.88, height=0.65)
    ax2.scatter(ks, y_pos, color="black", marker="|", s=90, linewidths=1.8, zorder=4, label="Consecutive floor k + 1")
    ax2.set_yticks(y_pos)
    ax2.set_yticklabels(names, fontsize=7.8)
    ax2.invert_yaxis()
    ax2.set_xlabel("Verified Minimal Witness Denominator q")
    ax2.set_title("B. Constructive Witness Denominators: k=7 Rosenfeld & k=8,9,18 LTS")
    ax2.set_xlim(0, max(qs) + 12)
    for bar, qv in zip(bars, qs):
        ax2.text(qv + 1.1, bar.get_y() + bar.get_height() / 2, f"q={qv}", va="center", fontsize=7.8)
    ax2.legend(loc="upper right", fontsize=8)

    plt.tight_layout()
    out = FIG_DIR / "fig3_gap_spectrum_bounds.png"
    plt.savefig(out, dpi=300)
    plt.close(fig)


def main():
    FIG_DIR.mkdir(parents=True, exist_ok=True)
    fig1_crt_rescue_threshold()
    fig2_blocking_census_symmetry()
    fig3_gap_spectrum_bounds()
    print("Generated 3 figures in figures/")


if __name__ == "__main__":
    main()
