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
from dataclasses import dataclass
from fractions import Fraction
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

SOURCE_FIELD = "__source"
REQUIRED_COLUMNS = {
    "mode",
    "b",
    "h",
    "base",
    "family",
    "n",
    "m",
    "sample",
    "almost_linear_used_recursion",
    "seconds",
    "bellman_ford_seconds",
    "bellman_ford_edge_scans",
    "edge_scans",
    "peak_edges",
}
METRICS = (
    ("albf", "seconds"),
    ("bf", "bellman_ford_seconds"),
    ("bf_scans", "bellman_ford_edge_scans"),
    ("scans", "edge_scans"),
    ("peak_edges", "peak_edges"),
)


@dataclass(frozen=True)
class DatasetMetadata:
    mode: str
    samples_per_size: int
    density: Fraction

    @property
    def density_text(self) -> str:
        if self.density.denominator == 1:
            return f"m = {self.density.numerator}n"
        return f"m/n = {float(self.density):g}"

    @property
    def sample_text(self) -> str:
        suffix = "" if self.samples_per_size == 1 else "s"
        return f"{self.samples_per_size} sample{suffix} per family/size"

    @property
    def mode_text(self) -> str:
        return {
            "generalized_asymptotic": "generalized asymptotic parameters",
            "explicit_non_asymptotic": "explicit non-asymptotic parameters",
        }[self.mode]


def read_rows(paths: list[Path]) -> list[dict]:
    rows: list[dict] = []
    expected_header: tuple[str, ...] | None = None
    for path in paths:
        with path.open(newline="") as handle:
            reader = csv.DictReader(handle)
            if reader.fieldnames is None:
                raise ValueError(f"{path}: missing CSV header")
            header = tuple(reader.fieldnames)
            if len(header) != len(set(header)):
                raise ValueError(f"{path}: duplicate CSV column")
            missing = sorted(REQUIRED_COLUMNS - set(header))
            if missing:
                raise ValueError(
                    f"{path}: missing required column(s): {', '.join(missing)}"
                )
            if expected_header is None:
                expected_header = header
            elif header != expected_header:
                raise ValueError(
                    f"{path}: header differs from the first input; "
                    "do not combine different benchmark schemas"
                )
            for line_number, row in enumerate(reader, start=2):
                if None in row or any(value is None for value in row.values()):
                    raise ValueError(f"{path}:{line_number}: malformed CSV row")
                row[SOURCE_FIELD] = f"{path}:{line_number}"
                rows.append(row)
    if not rows:
        raise ValueError("no benchmark rows found")
    return rows


def row_value(row: dict, column: str) -> str:
    value = row[column].strip()
    if not value:
        raise ValueError(f"{row[SOURCE_FIELD]}: empty {column}")
    return value


def integer_value(row: dict, column: str, minimum: int = 0) -> int:
    text = row_value(row, column)
    try:
        value = int(text)
    except ValueError as error:
        raise ValueError(
            f"{row[SOURCE_FIELD]}: invalid integer {column}={text!r}"
        ) from error
    if value < minimum:
        raise ValueError(
            f"{row[SOURCE_FIELD]}: {column} must be at least {minimum}"
        )
    return value


def float_value(row: dict, column: str) -> float:
    text = row_value(row, column)
    try:
        value = float(text)
    except ValueError as error:
        raise ValueError(
            f"{row[SOURCE_FIELD]}: invalid number {column}={text!r}"
        ) from error
    if not math.isfinite(value) or value <= 0.0:
        raise ValueError(
            f"{row[SOURCE_FIELD]}: {column} must be finite and positive"
        )
    return value


def boolean_value(row: dict, column: str) -> bool:
    text = row_value(row, column).lower()
    if text in {"1", "true", "yes"}:
        return True
    if text in {"0", "false", "no"}:
        return False
    raise ValueError(
        f"{row[SOURCE_FIELD]}: {column} must be true/false, yes/no, or 1/0"
    )


def validate_rows(rows: list[dict]) -> DatasetMetadata:
    modes: set[str] = set()
    densities: set[Fraction] = set()
    size_configuration: dict[int, tuple[str, int, int, int, int]] = {}
    samples_by_group: dict[tuple[str, int], set[int]] = defaultdict(set)
    seen_runs: set[tuple[str, int, int]] = set()

    for row in rows:
        mode = row_value(row, "mode")
        if mode not in {"generalized_asymptotic", "explicit_non_asymptotic"}:
            raise ValueError(f"{row[SOURCE_FIELD]}: unknown benchmark mode {mode!r}")
        family = row_value(row, "family")
        if family not in FAMILY_TITLE:
            raise ValueError(
                f"{row[SOURCE_FIELD]}: unknown graph family {family!r}"
            )
        n = integer_value(row, "n", 2)
        m = integer_value(row, "m", 1)
        sample = integer_value(row, "sample")
        b = integer_value(row, "b", 2)
        h = integer_value(row, "h", 1)
        base = integer_value(row, "base", 1)
        boolean_value(row, "almost_linear_used_recursion")
        for _key, column in METRICS:
            float_value(row, column)

        modes.add(mode)
        densities.add(Fraction(m, n))
        configuration = (mode, m, b, h, base)
        previous = size_configuration.setdefault(n, configuration)
        if previous != configuration:
            raise ValueError(
                f"{row[SOURCE_FIELD]}: mode/m/b/h/base differs from another "
                f"row at n={n}; do not mix benchmark configurations"
            )

        run_key = (family, n, sample)
        if run_key in seen_runs:
            raise ValueError(
                f"{row[SOURCE_FIELD]}: duplicate family/n/sample {run_key}; "
                "this commonly means overlapping or differently seeded runs "
                "were combined"
            )
        seen_runs.add(run_key)
        samples_by_group[(family, n)].add(sample)

    if len(modes) != 1:
        raise ValueError(
            "input mixes benchmark modes: " + ", ".join(sorted(modes))
        )
    if len(densities) != 1:
        formatted = ", ".join(str(value) for value in sorted(densities))
        raise ValueError(f"input mixes graph densities m/n: {formatted}")

    sample_counts = {len(samples) for samples in samples_by_group.values()}
    if len(sample_counts) != 1:
        raise ValueError("input mixes sample counts across family/size groups")
    samples_per_size = sample_counts.pop()
    expected_samples = set(range(samples_per_size))
    for group, samples in samples_by_group.items():
        if samples != expected_samples:
            raise ValueError(
                f"group family={group[0]}, n={group[1]} has sample IDs "
                f"{sorted(samples)}, expected {sorted(expected_samples)}"
            )

    return DatasetMetadata(
        mode=next(iter(modes)),
        samples_per_size=samples_per_size,
        density=next(iter(densities)),
    )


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
            recursive_rows = [
                row
                for row in group
                if boolean_value(row, "almost_linear_used_recursion")
            ]
            series["recursive"].append(bool(recursive_rows))
            series["recursive_samples"].append(len(recursive_rows))
            for key, column in METRICS:
                values = sorted(float_value(row, column) for row in group)
                series[key].append(float(np.median(values)))
                series[f"{key}_lo"].append(values[0])
                series[f"{key}_hi"].append(values[-1])
                recursive_values = [
                    float_value(row, column) for row in recursive_rows
                ]
                series[f"fit_{key}"].append(
                    float(np.median(recursive_values))
                    if recursive_values
                    else float("nan")
                )
        out[family] = {key: np.asarray(value) for key, value in series.items()}
    return out


def log_slope(x: np.ndarray, y: np.ndarray) -> tuple[float, float] | None:
    """Least-squares log-log slope and R², or None with fewer than two sizes."""
    mask = np.isfinite(x) & np.isfinite(y) & (x > 0) & (y > 0)
    if int(mask.sum()) < 2 or len(np.unique(x[mask])) < 2:
        return None
    lx, ly = np.log(x[mask]), np.log(y[mask])
    slope, intercept = np.polyfit(lx, ly, 1)
    residual = ly - (slope * lx + intercept)
    total = ly - ly.mean()
    total_variation = float(total @ total)
    r2 = (
        1.0
        if total_variation == 0.0
        else 1.0 - float(residual @ residual) / total_variation
    )
    return float(slope), r2


def fit_label(label: str, fit: tuple[float, float] | None) -> str:
    if fit is None:
        return f"{label}  —  fit unavailable (<2 recursive sizes)"
    slope, r2 = fit
    return f"{label}  —  fitted m^{slope:.2f}  (R²={r2:.3f})"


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


def mark_no_recursion(ax, d: dict, theme: dict, x_key: str = "m") -> None:
    """Shade sizes at which no measured sample actually used recursion."""
    recursive = d["recursive"].astype(bool)
    nonrecursive = np.flatnonzero(~recursive)
    if len(nonrecursive) == 0:
        return
    x = d[x_key]
    x_limits = ax.get_xlim()
    for index in nonrecursive:
        left = (
            x_limits[0]
            if index == 0
            else float(np.sqrt(x[index - 1] * x[index]))
        )
        right = (
            x_limits[1]
            if index + 1 == len(x)
            else float(np.sqrt(x[index] * x[index + 1]))
        )
        ax.axvspan(
            left,
            right,
            color=theme["muted"],
            alpha=0.07,
            zorder=0,
            linewidth=0,
        )
    annotation_index = int(nonrecursive[len(nonrecursive) // 2])
    ax.annotate(
        "no recursive samples",
        xy=(x[annotation_index], 0.5),
        xycoords=("data", "axes fraction"),
        color=theme["muted"], fontsize=8, ha="center", va="center",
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

def figure_runtime(
    data: dict, metadata: DatasetMetadata, theme: dict
) -> plt.Figure:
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
        for key, label, color in (
            ("albf", ALBF, theme["series"][0]),
            ("bf", BF, theme["series"][1]),
        ):
            fit = log_slope(d["m"], d[f"fit_{key}"])
            line(
                ax, d["m"], d[key],
                color=color, lo=d[f"{key}_lo"], hi=d[f"{key}_hi"],
                label=fit_label(label, fit),
                marker="o" if key == "albf" else "s",
            )
        recursive_sizes = int(np.isfinite(d["fit_albf"]).sum())
        if recursive_sizes < 2:
            ax.text(
                0.98,
                0.04,
                f"fit unavailable: {recursive_sizes} recursive "
                f"size{'s' if recursive_sizes != 1 else ''}; need 2",
                transform=ax.transAxes,
                color=theme["muted"],
                fontsize=8,
                ha="right",
                va="bottom",
                bbox=label_box(theme),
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
        mark_no_recursion(ax, d, theme)
        ax.xaxis.set_major_formatter(FuncFormatter(eng))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g} s"))
        legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Wall-clock scaling: almost-linear Bellman–Ford vs the O(nm) reference",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.008, ha="left", y=0.995,
    )
    fig.text(
        0.008, 0.95,
        f"Median of {metadata.sample_text}; shaded band spans min–max. "
        f"{metadata.density_text}; {metadata.mode_text}. "
        "Fits use only samples that actually used recursion.",
        color=theme["muted"], fontsize=9, ha="left", va="top",
    )
    return fig


def figure_speedup(
    data: dict, metadata: DatasetMetadata, theme: dict
) -> plt.Figure:
    fig, ax = plt.subplots(figsize=(9, 5.5))
    style_axes(
        ax, theme,
        xlabel="vertices n (log)",
        ylabel="speedup  =  Bellman–Ford time / almost-linear time (log)",
    )
    set_log(ax)

    ax.axhline(1.0, color=theme["muted"], linewidth=1.0, linestyle=(0, (4, 3)), zorder=1)
    ax.annotate(
        "parity", xy=(0.72, 1.0), xycoords=("axes fraction", "data"),
        xytext=(0, 4), textcoords="offset points",
        color=theme["muted"], fontsize=8.5, ha="center", va="bottom",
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
    ax.set_xmargin(0.24)
    legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Above the parity line, the almost-linear solver is faster",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.008, ha="left", y=0.995,
    )
    fig.text(
        0.008, 0.95,
        f"Ratio of medians from {metadata.sample_text}; "
        f"{metadata.density_text}; {metadata.mode_text}. "
        "The chain family is adversarial; random is "
        "near-best-case for Bellman–Ford.",
        color=theme["muted"], fontsize=9, ha="left", va="top",
    )
    return fig


def figure_work(
    data: dict, metadata: DatasetMetadata, theme: dict
) -> plt.Figure:
    """Search-volume scans and logical graph size."""
    families = list(data)
    fig, axes = plt.subplots(1, len(families), figsize=(13.5, 5.2))
    axes = np.atleast_1d(axes)

    for ax, family in zip(axes, families):
        d = data[family]
        style_axes(
            ax, theme,
            xlabel="edges m (log)", ylabel="count (log)",
            title=FAMILY_TITLE.get(family, family),
        )
        set_log(ax)

        # Reference slopes anchored at the first recursive point: recessive guides.
        recursive_indices = np.flatnonzero(np.isfinite(d["fit_scans"]))
        if len(recursive_indices) != 0:
            start = int(recursive_indices[0])
            anchor, anchor_m = d["fit_scans"][start], d["m"][start]
            for exponent, dash, offset, va in (
                (1.0, (0, (5, 3)), -5, "top"),
                (2.0, (0, (1, 2)), 5, "bottom"),
            ):
                guide = anchor * (d["m"] / anchor_m) ** exponent
                ax.plot(
                    d["m"],
                    guide,
                    color=theme["muted"],
                    linewidth=1.0,
                    linestyle=dash,
                    zorder=1,
                )
                ax.annotate(
                    "m²" if exponent == 2.0 else "m  (linear)",
                    xy=(d["m"][-1], guide[-1]),
                    xytext=(-4, offset),
                    textcoords="offset points",
                    color=theme["muted"],
                    fontsize=8.5,
                    ha="right",
                    va=va,
                    bbox=label_box(theme),
                )

        for key, label, color, marker in (
            ("scans", "Almost-linear search scans", theme["series"][0], "o"),
            ("bf_scans", "Bellman–Ford edge scans", theme["series"][1], "s"),
            ("peak_edges", "ALBF peak logical graph edges", theme["muted"], "^"),
        ):
            fit = log_slope(d["m"], d[f"fit_{key}"])
            line(
                ax,
                d["m"],
                d[key],
                color=color,
                label=fit_label(label, fit),
                marker=marker,
            )

        mark_no_recursion(ax, d, theme)
        ax.xaxis.set_major_formatter(FuncFormatter(eng))
        ax.yaxis.set_major_formatter(FuncFormatter(eng))
        legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Search volume and ALBF logical graph expansion",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.015, ha="left", y=0.995,
    )
    fig.text(
        0.015, 0.95,
        f"Medians from {metadata.sample_text}; {metadata.density_text}; "
        f"{metadata.mode_text}. "
        "Fits use only samples that actually used ALBF recursion.",
        color=theme["muted"], fontsize=9, ha="left", va="top",
    )
    return fig


def figure_per_edge(
    data: dict, metadata: DatasetMetadata, theme: dict
) -> plt.Figure:
    """Time divided by m: flat is linear; rising shows growing overhead."""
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
        mark_no_recursion(ax, d, theme, x_key="n")
        ax.xaxis.set_major_formatter(FuncFormatter(eng))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f"{v:g}"))
        legend(ax, theme, loc="upper left")

    fig.suptitle(
        "Cost per edge — flat means linear, rising means a growing factor",
        color=theme["primary"], fontsize=13, fontweight="bold", x=0.008, ha="left", y=0.995,
    )
    fig.text(
        0.008, 0.95,
        f"Median wall time / m from {metadata.sample_text}; "
        f"{metadata.density_text}; {metadata.mode_text}. A flat curve is linear.",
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

    try:
        rows = read_rows(args.csv)
        metadata = validate_rows(rows)
        data = aggregate(rows)
    except (OSError, ValueError) as error:
        parser.error(str(error))
    args.out.mkdir(parents=True, exist_ok=True)

    plt.rcParams.update({
        "font.family": ["Helvetica Neue", "Helvetica", "Arial", "DejaVu Sans"],
        "figure.dpi": 160,
        "savefig.bbox": "tight",
    })

    for mode, theme in THEMES.items():
        for name, builder in FIGURES.items():
            fig = builder(data, metadata, theme)
            fig.patch.set_facecolor(theme["page"])
            fig.tight_layout(rect=(0, 0, 1, 0.915))
            suffix = "" if mode == "light" else "-dark"
            path = args.out / f"{name}{suffix}.png"
            fig.savefig(path, facecolor=theme["page"])
            plt.close(fig)
            print(f"wrote {path}")


if __name__ == "__main__":
    main()
