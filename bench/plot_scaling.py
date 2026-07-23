# /// script
# requires-python = ">=3.11"
# dependencies = ["matplotlib>=3.9", "numpy>=2.0"]
# ///
"""Plot albf_benchmark CSV output: almost-linear solver vs Bellman-Ford.

Usage:
    uv run bench/plot_scaling.py scaling.csv [more.csv ...] --out bench/plots

Reads one or more benchmark CSVs (the same header, concatenated by size), takes
the per-size median over samples, and writes light and dark PNGs.
"""

from __future__ import annotations

import argparse
import csv
import math
from collections import defaultdict
from pathlib import Path

import matplotlib

matplotlib.use("Agg")

import matplotlib.pyplot as plt
import numpy as np
from matplotlib.ticker import FuncFormatter, NullFormatter

# --- Theme -----------------------------------------------------------------
# Slots and chrome from the reference palette; both modes are selected steps,
# not an automatic flip. Series 1 = almost-linear, series 2 = Bellman-Ford.
THEMES = {
    "light": {
        "surface": "#fcfcfb",
        "page": "#f9f9f7",
        "primary": "#0b0b0b",
        "secondary": "#52514e",
        "muted": "#898781",
        "grid": "#e1e0d9",
        "axis": "#c3c2b7",
        "series": ("#2a78d6", "#eb6834"),
    },
    "dark": {
        "surface": "#1a1a19",
        "page": "#0d0d0d",
        "primary": "#ffffff",
        "secondary": "#c3c2b7",
        "muted": "#898781",
        "grid": "#2c2c2a",
        "axis": "#383835",
        "series": ("#3987e5", "#d95926"),
    },
}

ALBF = "Almost-linear"
BF = "Bellman–Ford"
FAMILY_TITLE = {
    "chain": "chain — adversarial: Θ(n) negative edges on the shortest path",
    "random": "random — easy for Bellman–Ford: converges in a few passes",
}


def read_rows(paths: list[Path]) -> list[dict]:
    rows: list[dict] = []
    for path in paths:
        with path.open(newline="") as handle:
            for row in csv.DictReader(handle):
                rows.append(row)
    return rows


def aggregate(rows: list[dict]) -> dict[str, dict]:
    """Per family: sorted sizes and the median/min/max of each metric."""
    grouped: dict[tuple[str, int], list[dict]] = defaultdict(list)
    for row in rows:
        grouped[(row["family"], int(row["n"]))].append(row)

    out: dict[str, dict] = {}
    for family in sorted({family for family, _ in grouped}):
        sizes = sorted({n for fam, n in grouped if fam == family})
        series: dict[str, list] = defaultdict(list)
        for n in sizes:
            group = grouped[(family, n)]
            series["n"].append(n)
            series["m"].append(int(group[0]["m"]))
            # The solver uses an exact routine until the negative-vertex count
            # exceeds the b^3 base threshold; past that it actually recurses.
            series["recursive"].append(
                int(group[0]["negative_vertices"]) > int(group[0]["base"])
            )
            for key, column in (
                ("albf", "seconds"),
                ("bf", "bellman_ford_seconds"),
                ("scans", "edge_scans"),
                ("peak_edges", "peak_edges"),
            ):
                values = sorted(float(row[column]) for row in group)
                series[key].append(float(np.median(values)))
                series[f"{key}_lo"].append(values[0])
                series[f"{key}_hi"].append(values[-1])
        out[family] = {key: np.asarray(value) for key, value in series.items()}
    return out


def log_slope(x: np.ndarray, y: np.ndarray, keep: np.ndarray | None = None) -> tuple[float, float]:
    """Least-squares log-log slope and R^2, optionally over a sub-regime."""
    mask = (x > 0) & (y > 0)
    if keep is not None:
        mask &= keep
    lx, ly = np.log(x[mask]), np.log(y[mask])
    slope, intercept = np.polyfit(lx, ly, 1)
    residual = ly - (slope * lx + intercept)
    total = ly - ly.mean()
    r2 = 1.0 - float(residual @ residual) / float(total @ total)
    return float(slope), r2


def crossover(x: np.ndarray, ratio: np.ndarray) -> float | None:
    """Where the BF/ALBF speedup ratio first crosses 1, by log-log interpolation."""
    for i in range(len(ratio) - 1):
        lo, hi = ratio[i], ratio[i + 1]
        if (lo - 1.0) * (hi - 1.0) <= 0 and lo != hi:
            t = (0.0 - math.log(lo)) / (math.log(hi) - math.log(lo))
            return float(math.exp(math.log(x[i]) + t * (math.log(x[i + 1]) - math.log(x[i]))))
    return None


def style_axes(ax, theme: dict, *, xlabel: str, ylabel: str, title: str | None = None) -> None:
    ax.set_facecolor(theme["surface"])
    if title:
        ax.set_title(title, color=theme["secondary"], fontsize=10, pad=10, loc="left")
    ax.set_xlabel(xlabel, color=theme["muted"], fontsize=9)
    ax.set_ylabel(ylabel, color=theme["muted"], fontsize=9)
    ax.grid(True, which="major", color=theme["grid"], linewidth=0.8, zorder=0)
    ax.grid(True, which="minor", color=theme["grid"], linewidth=0.4, alpha=0.6, zorder=0)
    ax.tick_params(colors=theme["muted"], labelsize=8.5, length=0)
    for side, spine in ax.spines.items():
        spine.set_visible(side in ("bottom", "left"))
        spine.set_color(theme["axis"])
        spine.set_linewidth(1.0)
    ax.set_axisbelow(True)


def set_log(ax, which: str = "both") -> None:
    """Log scales with minor tick labels suppressed (they collide on dense axes)."""
    if which in ("x", "both"):
        ax.set_xscale("log")
        ax.xaxis.set_minor_formatter(NullFormatter())
    if which in ("y", "both"):
        ax.set_yscale("log")
        ax.yaxis.set_minor_formatter(NullFormatter())


def label_box(theme: dict) -> dict:
    """Surface-filled backing so a callout never sits directly on a mark."""
    return dict(facecolor=theme["surface"], edgecolor="none", pad=2.0, alpha=0.85)


def mark_base_case(ax, d: dict, theme: dict, x_key: str = "m") -> None:
    """Shade the prefix where the solver stays in its exact base-case routine."""
    recursive = d["recursive"]
    if recursive.all() or not (~recursive).any():
        return
    x = d[x_key]
    boundary = float(np.sqrt(x[(~recursive).sum() - 1] * x[(~recursive).sum()]))
    ax.axvspan(ax.get_xlim()[0], boundary, color=theme["muted"], alpha=0.07, zorder=0, linewidth=0)
    ax.annotate(
        "exact base case\n(no recursion yet)",
        xy=(boundary, 0.5), xycoords=("data", "axes fraction"),
        xytext=(-6, 0), textcoords="offset points",
        color=theme["muted"], fontsize=8, ha="right", va="center",
        bbox=label_box(theme),
    )


def eng(value: float, _pos=None) -> str:
    for scale, suffix in ((1e9, "B"), (1e6, "M"), (1e3, "k")):
        if value >= scale:
            trimmed = f"{value / scale:.1f}".rstrip("0").rstrip(".")
            return f"{trimmed}{suffix}"
    return f"{value:g}"


def legend(ax, theme: dict, **kwargs) -> None:
    leg = ax.legend(
        frameon=True,
        facecolor=theme["surface"],
        edgecolor=theme["axis"],
        labelcolor=theme["secondary"],
        fontsize=8.5,
        **kwargs,
    )
    leg.get_frame().set_linewidth(0.8)


def line(ax, x, y, *, color, label, lo=None, hi=None, marker="o"):
    """2px line, >=8px markers, min-max band as a recessive envelope."""
    if lo is not None:
        ax.fill_between(x, lo, hi, color=color, alpha=0.15, linewidth=0, zorder=2)
    ax.plot(
        x, y,
        color=color, linewidth=2.0, marker=marker, markersize=6,
        markeredgecolor=color, markeredgewidth=0, label=label, zorder=3,
    )


# --- Figures ---------------------------------------------------------------

def figure_runtime(data: dict, theme: dict) -> plt.Figure:
    families = list(data)
    fig, axes = plt.subplots(1, len(families), figsize=(12, 5), sharey=False)
    axes = np.atleast_1d(axes)

    for ax, family in zip(axes, families):
        d = data[family]
        style_axes(
            ax, theme,
            xlabel="edges m (log)", ylabel="wall-clock seconds (log)",
            title=FAMILY_TITLE.get(family, family),
        )
        set_log(ax)
        keep = d["recursive"]
        for key, label, color in (
            ("albf", ALBF, theme["series"][0]),
            ("bf", BF, theme["series"][1]),
        ):
            slope, r2 = log_slope(d["m"], d[key], keep)
            line(
                ax, d["m"], d[key],
                color=color, lo=d[f"{key}_lo"], hi=d[f"{key}_hi"],
                label=f"{label}  —  fitted m^{slope:.2f}  (R²={r2:.3f})",
                marker="o" if key == "albf" else "s",
            )
        cross = crossover(d["m"], d["bf"] / d["albf"])
        if cross is not None:
            ax.axvline(cross, color=theme["muted"], linewidth=1.0, linestyle=(0, (4, 3)), zorder=1)
            ax.annotate(
                f"crossover\nm ≈ {eng(cross)}",
                xy=(cross, 0.02), xycoords=("data", "axes fraction"),
                xytext=(6, 0), textcoords="offset points",
                color=theme["secondary"], fontsize=8.5, ha="left", va="bottom",
                bbox=label_box(theme),
            )
        mark_base_case(ax, d, theme)
        ax.xaxis.set_major_formatter(FuncFormatter(eng))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g} s"))
        legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Wall-clock scaling: almost-linear Bellman–Ford vs the O(nm) reference",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.008, ha="left", y=0.995,
    )
    fig.text(
        0.008, 0.95,
        "Median of 3 samples per size; shaded band spans min–max. Sparse graphs, m = 4n.",
        color=theme["muted"], fontsize=9, ha="left", va="top",
    )
    return fig


def figure_speedup(data: dict, theme: dict) -> plt.Figure:
    fig, ax = plt.subplots(figsize=(9, 5.5))
    style_axes(
        ax, theme,
        xlabel="vertices n (log)",
        ylabel="speedup  =  Bellman–Ford time / almost-linear time (log)",
    )
    set_log(ax)

    ax.axhline(1.0, color=theme["muted"], linewidth=1.0, linestyle=(0, (4, 3)), zorder=1)
    ax.annotate(
        "parity", xy=(1.0, 1.0), xycoords=("axes fraction", "data"),
        xytext=(-4, 4), textcoords="offset points",
        color=theme["muted"], fontsize=8.5, ha="right", va="bottom",
    )

    for (family, color, marker) in zip(data, theme["series"], ("o", "s")):
        d = data[family]
        ratio = d["bf"] / d["albf"]
        line(ax, d["n"], ratio, color=color, label=f"{family} family", marker=marker)
        # Direct label at the last point rather than a number on every point.
        ax.annotate(
            f"{family}  ×{ratio[-1]:.2f}",
            xy=(d["n"][-1], ratio[-1]), xytext=(8, 0), textcoords="offset points",
            color=theme["secondary"], fontsize=9, va="center", fontweight="bold",
        )
        cross = crossover(d["n"], ratio)
        if cross is not None:
            ax.plot(
                [cross], [1.0], marker="o", markersize=9,
                color=color, markeredgecolor=theme["surface"], markeredgewidth=2, zorder=4,
            )
            ax.annotate(
                f"crosses at n ≈ {eng(cross)}",
                xy=(cross, 1.0), xytext=(-14, -26), textcoords="offset points",
                color=theme["secondary"], fontsize=8.5, ha="right", va="top",
                bbox=label_box(theme),
            )

    ax.xaxis.set_major_formatter(FuncFormatter(eng))
    ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"×{v:g}"))
    ax.set_xmargin(0.18)
    legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Above the parity line, the almost-linear solver is faster",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.008, ha="left", y=0.995,
    )
    fig.text(
        0.008, 0.95,
        "Ratio of medians. The chain family is the adversarial comparison; random is "
        "near-best-case for Bellman–Ford.",
        color=theme["muted"], fontsize=9, ha="left", va="top",
    )
    return fig


def figure_work(data: dict, theme: dict) -> plt.Figure:
    """Machine-independent work: edge relaxations the solver actually performed."""
    families = list(data)
    fig, axes = plt.subplots(1, len(families), figsize=(12, 5))
    axes = np.atleast_1d(axes)

    for ax, family in zip(axes, families):
        d = data[family]
        style_axes(
            ax, theme,
            xlabel="edges m (log)", ylabel="count (log)",
            title=FAMILY_TITLE.get(family, family),
        )
        set_log(ax)
        keep = d["recursive"]

        # Reference slopes anchored at the first recursive point: recessive guides.
        start = int((~keep).sum())
        anchor, anchor_m = d["scans"][start], d["m"][start]
        for exponent, dash, offset, va in (
            (1.0, (0, (5, 3)), -5, "top"),
            (2.0, (0, (1, 2)), 5, "bottom"),
        ):
            guide = anchor * (d["m"] / anchor_m) ** exponent
            ax.plot(d["m"], guide, color=theme["muted"], linewidth=1.0, linestyle=dash, zorder=1)
            ax.annotate(
                "m²" if exponent == 2.0 else "m  (linear)",
                xy=(d["m"][-1], guide[-1]), xytext=(-4, offset), textcoords="offset points",
                color=theme["muted"], fontsize=8.5, ha="right", va=va,
                bbox=label_box(theme),
            )

        for key, label, color, marker in (
            ("scans", "edge relaxations", theme["series"][0], "o"),
            ("peak_edges", "peak graph size", theme["series"][1], "s"),
        ):
            slope, r2 = log_slope(d["m"], d[key], keep)
            line(ax, d["m"], d[key], color=color,
                 label=f"{label}  —  m^{slope:.2f}  (R²={r2:.3f})", marker=marker)

        mark_base_case(ax, d, theme)
        ax.xaxis.set_major_formatter(FuncFormatter(eng))
        ax.yaxis.set_major_formatter(FuncFormatter(eng))
        legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Machine-independent work performed by the almost-linear solver",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.008, ha="left", y=0.995,
    )
    fig.text(
        0.008, 0.95,
        "Edge relaxations and peak materialized graph size, against linear and quadratic guides.",
        color=theme["muted"], fontsize=9, ha="left", va="top",
    )
    return fig


def figure_per_edge(data: dict, theme: dict) -> plt.Figure:
    """Time divided by m: a flat curve is linear, a rising one is the n^o(1) factor."""
    families = list(data)
    fig, axes = plt.subplots(1, len(families), figsize=(12, 5), sharey=True)
    axes = np.atleast_1d(axes)

    for ax, family in zip(axes, families):
        d = data[family]
        style_axes(
            ax, theme,
            xlabel="vertices n (log)", ylabel="microseconds per edge",
            title=FAMILY_TITLE.get(family, family),
        )
        set_log(ax)
        for key, label, color, marker in (
            ("albf", ALBF, theme["series"][0], "o"),
            ("bf", BF, theme["series"][1], "s"),
        ):
            per_edge = d[key] / d["m"] * 1e6
            line(ax, d["n"], per_edge, color=color, label=label, marker=marker)
        mark_base_case(ax, d, theme, x_key="n")
        ax.xaxis.set_major_formatter(FuncFormatter(eng))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))
        legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Cost per edge — flat means linear, rising means a growing factor",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.008, ha="left", y=0.995,
    )
    fig.text(
        0.008, 0.95,
        "Wall time / m. The almost-linear curve rises slowly (the n^o(1) factor); "
        "Bellman–Ford rises linearly on chain.",
        color=theme["muted"], fontsize=9, ha="left", va="top",
    )
    return fig


FIGURES = {
    "runtime_scaling": figure_runtime,
    "speedup": figure_speedup,
    "work_scaling": figure_work,
    "cost_per_edge": figure_per_edge,
}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv", nargs="+", type=Path, help="benchmark CSV file(s)")
    parser.add_argument("--out", type=Path, default=Path("bench/plots"), help="output directory")
    args = parser.parse_args()

    data = aggregate(read_rows(args.csv))
    args.out.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": ["Helvetica Neue", "Helvetica", "Arial", "DejaVu Sans"],
        "figure.dpi": 160,
        "savefig.bbox": "tight",
    })

    for mode, theme in THEMES.items():
        for name, builder in FIGURES.items():
            fig = builder(data, theme)
            fig.patch.set_facecolor(theme["page"])
            fig.tight_layout(rect=(0, 0, 1, 0.915))
            suffix = "" if mode == "light" else "-dark"
            path = args.out / f"{name}{suffix}.png"
            fig.savefig(path, facecolor=theme["page"])
            plt.close(fig)
            print(f"wrote {path}")


if __name__ == "__main__":
    main()
