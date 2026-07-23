#!/usr/bin/env python3
"""Summarize albf_benchmark CSV output and render the runtime study."""

from __future__ import annotations

import argparse
import csv
import math
import platform
import statistics
import sys
from collections import defaultdict
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, Sequence

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.lines import Line2D  # noqa: E402


TIMER_NOISE_FLOOR_SECONDS = 1e-4

ALGORITHM_ORDER = (
    "bellman-ford",
    "shortcutting",
    "almost-linear-engineering",
)

DISPLAY_NAMES = {
    "bellman-ford": "Bellman–Ford",
    "shortcutting": "Shortcutting prototype",
    "almost-linear-engineering": "Almost-linear engineering",
}

# These literal colors are replaced by host theme variables in the generated
# inline HTML fragment. The standalone PNG intentionally uses a light canvas.
SERIES_COLORS = {
    "bellman-ford": "#006BA4",
    "shortcutting": "#FF800E",
    "almost-linear-engineering": "#3EBCD2",
}
TEXT_COLOR = "#4B5563"
BORDER_COLOR = "#9CA3AF"
FALLBACK_COLOR = "#B91C1C"

REQUIRED_COLUMNS = {
    "n",
    "m",
    "negative_edges",
    "seed",
    "repeat",
    "algorithm",
    "seconds",
    "peak_edges",
    "resource_fallback",
    "safety_fallback",
    "nonpaper_parameters",
}


@dataclass(frozen=True)
class Sample:
    n: int
    m: int
    negative_edges: int
    seed: int
    repeat: int
    algorithm: str
    seconds: float
    peak_edges: int | None
    resource_fallback: bool
    safety_fallback: bool
    nonpaper_parameters: bool

    @property
    def used_fallback(self) -> bool:
        return self.resource_fallback or self.safety_fallback


@dataclass(frozen=True)
class GroupSummary:
    algorithm: str
    n: int
    m: int
    samples: int
    median_seconds: float
    q1_seconds: float
    q3_seconds: float
    minimum_seconds: float
    maximum_seconds: float
    median_negative_edges: float
    median_peak_edges: float | None
    resource_fallback_runs: int
    safety_fallback_runs: int
    nonpaper_runs: int

    @property
    def any_fallback(self) -> bool:
        return self.resource_fallback_runs > 0 or self.safety_fallback_runs > 0


def parse_args(argv: Sequence[str]) -> argparse.Namespace:
    parser = argparse.ArgumentParser(
        description="Summarize albf_benchmark CSV and draw a Matplotlib figure."
    )
    parser.add_argument("raw_csv", nargs="?", type=Path)
    parser.add_argument("--summary", type=Path)
    parser.add_argument("--markdown", type=Path)
    parser.add_argument("--png", type=Path)
    parser.add_argument("--svg", type=Path)
    parser.add_argument("--html", type=Path)
    parser.add_argument(
        "--version-info",
        action="store_true",
        help="print the plotting runtime versions and exit",
    )
    args = parser.parse_args(argv)

    if args.version_info:
        return args

    required_outputs = (args.summary, args.markdown, args.png, args.svg)
    if args.raw_csv is None or any(path is None for path in required_outputs):
        parser.error(
            "raw_csv, --summary, --markdown, --png, and --svg are required"
        )
    return args


def optional_int(value: str | None) -> int | None:
    if value is None or value == "":
        return None
    return int(value)


def boolean_field(value: str | None) -> bool:
    return value == "1"


def load_samples(path: Path) -> list[Sample]:
    with path.open(newline="", encoding="utf-8") as handle:
        reader = csv.DictReader(handle)
        missing = REQUIRED_COLUMNS.difference(reader.fieldnames or ())
        if missing:
            raise ValueError(f"{path} is missing columns: {', '.join(sorted(missing))}")

        samples = [
            Sample(
                n=int(row["n"]),
                m=int(row["m"]),
                negative_edges=int(row["negative_edges"]),
                seed=int(row["seed"]),
                repeat=int(row["repeat"]),
                algorithm=row["algorithm"],
                seconds=float(row["seconds"]),
                peak_edges=optional_int(row["peak_edges"]),
                resource_fallback=boolean_field(row["resource_fallback"]),
                safety_fallback=boolean_field(row["safety_fallback"]),
                nonpaper_parameters=boolean_field(row["nonpaper_parameters"]),
            )
            for row in reader
        ]

    if not samples:
        raise ValueError(f"{path} contains no benchmark rows")
    unknown = sorted({sample.algorithm for sample in samples} - set(ALGORITHM_ORDER))
    if unknown:
        raise ValueError(f"unsupported algorithms in {path}: {', '.join(unknown)}")
    if any(sample.seconds <= 0.0 for sample in samples):
        raise ValueError("all measured durations must be positive")
    return samples


def percentile(values: Sequence[float], probability: float) -> float:
    ordered = sorted(values)
    if len(ordered) == 1:
        return ordered[0]
    position = probability * (len(ordered) - 1)
    lower = math.floor(position)
    upper = math.ceil(position)
    if lower == upper:
        return ordered[lower]
    fraction = position - lower
    return ordered[lower] * (1.0 - fraction) + ordered[upper] * fraction


def summarize(samples: Iterable[Sample]) -> list[GroupSummary]:
    grouped: dict[tuple[str, int, int], list[Sample]] = defaultdict(list)
    for sample in samples:
        grouped[(sample.algorithm, sample.n, sample.m)].append(sample)

    summaries: list[GroupSummary] = []
    for (algorithm, n, m), group in grouped.items():
        seconds = [sample.seconds for sample in group]
        peak_edges = [sample.peak_edges for sample in group if sample.peak_edges is not None]
        summaries.append(
            GroupSummary(
                algorithm=algorithm,
                n=n,
                m=m,
                samples=len(group),
                median_seconds=statistics.median(seconds),
                q1_seconds=percentile(seconds, 0.25),
                q3_seconds=percentile(seconds, 0.75),
                minimum_seconds=min(seconds),
                maximum_seconds=max(seconds),
                median_negative_edges=statistics.median(
                    sample.negative_edges for sample in group
                ),
                median_peak_edges=(statistics.median(peak_edges) if peak_edges else None),
                resource_fallback_runs=sum(sample.resource_fallback for sample in group),
                safety_fallback_runs=sum(sample.safety_fallback for sample in group),
                nonpaper_runs=sum(sample.nonpaper_parameters for sample in group),
            )
        )

    algorithm_rank = {name: index for index, name in enumerate(ALGORITHM_ORDER)}
    return sorted(summaries, key=lambda row: (algorithm_rank[row.algorithm], row.m))


def descriptive_exponent(rows: Sequence[GroupSummary]) -> float | None:
    eligible = [
        row
        for row in rows
        if not row.any_fallback and row.median_seconds >= TIMER_NOISE_FLOOR_SECONDS
    ]
    if len(eligible) < 3:
        return None
    x_values = [math.log(row.m) for row in eligible]
    y_values = [math.log(row.median_seconds) for row in eligible]
    x_mean = statistics.mean(x_values)
    y_mean = statistics.mean(y_values)
    denominator = sum((value - x_mean) ** 2 for value in x_values)
    if denominator == 0.0:
        return None
    return sum(
        (x_value - x_mean) * (y_value - y_mean)
        for x_value, y_value in zip(x_values, y_values)
    ) / denominator


def exponent_map(summaries: Sequence[GroupSummary]) -> dict[str, float | None]:
    return {
        algorithm: descriptive_exponent(
            [row for row in summaries if row.algorithm == algorithm]
        )
        for algorithm in ALGORITHM_ORDER
    }


def capture_description(samples: Sequence[Sample]) -> str:
    seed_count = len({sample.seed for sample in samples})
    repeat_count = len({sample.repeat for sample in samples})
    seed_word = "seed" if seed_count == 1 else "seeds"
    repeat_word = "repeat" if repeat_count == 1 else "repeats"
    return f"{seed_count} graph {seed_word} × {repeat_count} {repeat_word}"


def density_description(samples: Sequence[Sample]) -> str:
    densities = {sample.m / sample.n for sample in samples}
    if len(densities) != 1:
        return "varied density"
    density = densities.pop()
    if density.is_integer():
        return f"m = {int(density)}n"
    return f"m = {density:.3g}n"


def ensure_parent(path: Path | None) -> None:
    if path is not None:
        path.parent.mkdir(parents=True, exist_ok=True)


def write_summary_csv(
    path: Path,
    summaries: Sequence[GroupSummary],
    exponents: dict[str, float | None],
) -> None:
    ensure_parent(path)
    fieldnames = [
        "algorithm",
        "n",
        "m",
        "samples",
        "median_seconds",
        "q1_seconds",
        "q3_seconds",
        "min_seconds",
        "max_seconds",
        "median_negative_edges",
        "median_negative_edge_fraction",
        "median_peak_edges",
        "median_peak_to_input_edges",
        "resource_fallback_runs",
        "safety_fallback_runs",
        "nonpaper_runs",
        "descriptive_unflagged_exponent",
    ]
    with path.open("w", newline="", encoding="utf-8") as handle:
        writer = csv.DictWriter(handle, fieldnames=fieldnames)
        writer.writeheader()
        for row in summaries:
            exponent = exponents[row.algorithm]
            writer.writerow(
                {
                    "algorithm": row.algorithm,
                    "n": row.n,
                    "m": row.m,
                    "samples": row.samples,
                    "median_seconds": f"{row.median_seconds:.9g}",
                    "q1_seconds": f"{row.q1_seconds:.9g}",
                    "q3_seconds": f"{row.q3_seconds:.9g}",
                    "min_seconds": f"{row.minimum_seconds:.9g}",
                    "max_seconds": f"{row.maximum_seconds:.9g}",
                    "median_negative_edges": f"{row.median_negative_edges:.9g}",
                    "median_negative_edge_fraction": (
                        f"{row.median_negative_edges / row.m:.9g}"
                    ),
                    "median_peak_edges": (
                        "" if row.median_peak_edges is None else f"{row.median_peak_edges:.9g}"
                    ),
                    "median_peak_to_input_edges": (
                        ""
                        if row.median_peak_edges is None
                        else f"{row.median_peak_edges / row.m:.9g}"
                    ),
                    "resource_fallback_runs": row.resource_fallback_runs,
                    "safety_fallback_runs": row.safety_fallback_runs,
                    "nonpaper_runs": row.nonpaper_runs,
                    "descriptive_unflagged_exponent": (
                        "" if exponent is None else f"{exponent:.6g}"
                    ),
                }
            )


def human_duration(seconds: float) -> str:
    if seconds < 1e-6:
        return f"{seconds * 1e9:.2f} ns"
    if seconds < 1e-3:
        return f"{seconds * 1e6:.2f} µs"
    if seconds < 1.0:
        return f"{seconds * 1e3:.2f} ms"
    return f"{seconds:.3f} s"


def expansion_text(row: GroupSummary) -> str:
    if row.median_peak_edges is None:
        return "—"
    return f"{row.median_peak_edges:,.0f} ({row.median_peak_edges / row.m:,.0f}×)"


def write_markdown(
    path: Path,
    samples: Sequence[Sample],
    summaries: Sequence[GroupSummary],
    exponents: dict[str, float | None],
) -> None:
    ensure_parent(path)
    by_key = {(row.m, row.algorithm): row for row in summaries}
    edge_counts = sorted({row.m for row in summaries})
    lines = [
        "# Runtime study summary",
        "",
        f"Medians are across {capture_description(samples)} per size. `R` and `S`",
        "count resource and safety fallback runs.",
        "",
        "| input edges | Bellman–Ford | Shortcutting | Almost-linear engineering | fallback counts (shortcut / almost) |",
        "| ---: | ---: | ---: | ---: | ---: |",
    ]
    for m in edge_counts:
        baseline = by_key[(m, "bellman-ford")]
        shortcutting = by_key[(m, "shortcutting")]
        almost = by_key[(m, "almost-linear-engineering")]
        lines.append(
            "| "
            f"{m} | {human_duration(baseline.median_seconds)} | "
            f"{human_duration(shortcutting.median_seconds)} | "
            f"{human_duration(almost.median_seconds)} | "
            f"R{shortcutting.resource_fallback_runs}/S{shortcutting.safety_fallback_runs}; "
            f"R{almost.resource_fallback_runs}/S{almost.safety_fallback_runs} |"
        )

    lines.extend(
        [
            "",
            "## Workload and intermediate expansion",
            "",
            "Peak cells show median materialized edges and the multiple of the input",
            "edge count. The generated workload intentionally contains many negative edges.",
            "",
            "| input edges | median negative edges | Shortcutting peak | Almost-linear peak |",
            "| ---: | ---: | ---: | ---: |",
        ]
    )
    for m in edge_counts:
        baseline = by_key[(m, "bellman-ford")]
        shortcutting = by_key[(m, "shortcutting")]
        almost = by_key[(m, "almost-linear-engineering")]
        negative_fraction = baseline.median_negative_edges / m
        lines.append(
            "| "
            f"{m:,} | {baseline.median_negative_edges:,.0f} "
            f"({negative_fraction:.0%}) | {expansion_text(shortcutting)} | "
            f"{expansion_text(almost)} |"
        )

    lines.extend(
        [
            "",
            "A larger input can run faster after a resource fallback: the cap stops an",
            "expensive layered construction earlier and transfers the instance to the exact",
            "hybrid base solver. Do not interpret the fallback-marked tail as one smooth",
            "scaling regime with the unflagged points.",
        ]
    )

    lines.extend(["", "Descriptive log–log fits use only size medians whose runs are all"])
    lines.append(
        f"unflagged and at least {human_duration(TIMER_NOISE_FLOOR_SECONDS)}. "
        "They are diagnostics, not asymptotic estimates."
    )
    lines.append("")
    for algorithm in ALGORITHM_ORDER:
        exponent = exponents[algorithm]
        value = "not fit" if exponent is None else f"p = {exponent:.2f}"
        lines.append(f"- {DISPLAY_NAMES[algorithm]}: {value}")
    lines.extend(
        [
            "",
            "The candidate implementations use non-paper engineering parameters. A marked",
            "fallback preserves correctness but leaves the theorem execution profile.",
            "",
        ]
    )
    path.write_text("\n".join(lines), encoding="utf-8")


def style_axis(axis: plt.Axes) -> None:
    axis.tick_params(colors=TEXT_COLOR, labelsize=9)
    axis.xaxis.label.set_color(TEXT_COLOR)
    axis.yaxis.label.set_color(TEXT_COLOR)
    axis.title.set_color(TEXT_COLOR)
    axis.grid(which="major", color=BORDER_COLOR, alpha=0.32, linewidth=0.8)
    axis.grid(which="minor", color=BORDER_COLOR, alpha=0.12, linewidth=0.5)
    for spine in axis.spines.values():
        spine.set_color(BORDER_COLOR)


def label_input_edge_ticks(axis: plt.Axes, samples: Sequence[Sample]) -> None:
    edge_counts = sorted({sample.m for sample in samples})
    axis.set_xticks(edge_counts, [str(value) for value in edge_counts])


def jittered_x(group: Sequence[Sample]) -> list[float]:
    if len(group) == 1:
        return [float(group[0].m)]
    offsets = [index - (len(group) - 1) / 2.0 for index in range(len(group))]
    return [sample.m * math.exp(0.014 * offset) for sample, offset in zip(group, offsets)]


def plot_runtime_panel(
    axis: plt.Axes,
    samples: Sequence[Sample],
    summaries: Sequence[GroupSummary],
    exponents: dict[str, float | None],
) -> None:
    for algorithm in ALGORITHM_ORDER:
        color = SERIES_COLORS[algorithm]
        algorithm_samples = [sample for sample in samples if sample.algorithm == algorithm]
        algorithm_rows = [row for row in summaries if row.algorithm == algorithm]

        grouped_samples: dict[int, list[Sample]] = defaultdict(list)
        for sample in algorithm_samples:
            grouped_samples[sample.m].append(sample)
        for m in sorted(grouped_samples):
            group = sorted(grouped_samples[m], key=lambda row: (row.seed, row.repeat))
            x_values = jittered_x(group)
            ordinary = [(x, row) for x, row in zip(x_values, group) if not row.used_fallback]
            fallback = [(x, row) for x, row in zip(x_values, group) if row.used_fallback]
            if ordinary:
                axis.scatter(
                    [item[0] for item in ordinary],
                    [item[1].seconds for item in ordinary],
                    s=18,
                    color=color,
                    alpha=0.42,
                    linewidths=0,
                    zorder=2,
                )
            if fallback:
                axis.scatter(
                    [item[0] for item in fallback],
                    [item[1].seconds for item in fallback],
                    s=30,
                    color=FALLBACK_COLOR,
                    marker="x",
                    linewidths=1.25,
                    alpha=0.9,
                    zorder=4,
                )

        x_values = [row.m for row in algorithm_rows]
        medians = [row.median_seconds for row in algorithm_rows]
        q1_values = [row.q1_seconds for row in algorithm_rows]
        q3_values = [row.q3_seconds for row in algorithm_rows]
        exponent = exponents[algorithm]
        label = DISPLAY_NAMES[algorithm]
        if exponent is not None:
            label += f" (unflagged p≈{exponent:.2f})"
        axis.fill_between(x_values, q1_values, q3_values, color=color, alpha=0.12)
        axis.plot(
            x_values,
            medians,
            color=color,
            marker="o",
            markersize=4.5,
            linewidth=1.9,
            label=label,
            zorder=3,
        )

    minimum_time = min(sample.seconds for sample in samples)
    if minimum_time < TIMER_NOISE_FLOOR_SECONDS:
        axis.axhspan(
            minimum_time * 0.62,
            TIMER_NOISE_FLOOR_SECONDS,
            color=BORDER_COLOR,
            alpha=0.11,
            zorder=0,
        )
        axis.text(
            0.985,
            0.04,
            "<100 µs: timer / OS noise dominates",
            transform=axis.transAxes,
            ha="right",
            va="bottom",
            fontsize=8,
            color=TEXT_COLOR,
        )

    axis.set_xscale("log", base=2)
    axis.set_yscale("log")
    label_input_edge_ticks(axis, samples)
    axis.set_xlabel(f"Input edges m ({density_description(samples)})")
    axis.set_ylabel("Solver time (seconds)")
    axis.set_title("Runtime scaling")
    axis.legend(loc="upper left", fontsize=8.1, frameon=False)
    style_axis(axis)


def plot_structure_panel(
    axis: plt.Axes,
    samples: Sequence[Sample],
    summaries: Sequence[GroupSummary],
) -> None:
    candidates = ("shortcutting", "almost-linear-engineering")
    for algorithm in candidates:
        color = SERIES_COLORS[algorithm]
        rows = [
            row
            for row in summaries
            if row.algorithm == algorithm and row.median_peak_edges is not None
        ]
        grouped_samples: dict[int, list[Sample]] = defaultdict(list)
        for sample in samples:
            if sample.algorithm == algorithm and sample.peak_edges is not None:
                grouped_samples[sample.m].append(sample)

        for m in sorted(grouped_samples):
            group = sorted(grouped_samples[m], key=lambda row: (row.seed, row.repeat))
            x_values = jittered_x(group)
            ordinary = [(x, row) for x, row in zip(x_values, group) if not row.used_fallback]
            fallback = [(x, row) for x, row in zip(x_values, group) if row.used_fallback]
            if ordinary:
                axis.scatter(
                    [item[0] for item in ordinary],
                    [item[1].peak_edges for item in ordinary],
                    s=18,
                    color=color,
                    alpha=0.42,
                    linewidths=0,
                    zorder=2,
                )
            if fallback:
                axis.scatter(
                    [item[0] for item in fallback],
                    [item[1].peak_edges for item in fallback],
                    s=30,
                    color=FALLBACK_COLOR,
                    marker="x",
                    linewidths=1.25,
                    alpha=0.9,
                    zorder=4,
                )

        axis.plot(
            [row.m for row in rows],
            [row.median_peak_edges for row in rows],
            color=color,
            marker="o",
            markersize=4.5,
            linewidth=1.9,
            label=DISPLAY_NAMES[algorithm],
            zorder=3,
        )

    edge_counts = sorted({sample.m for sample in samples})
    axis.plot(
        edge_counts,
        edge_counts,
        color=TEXT_COLOR,
        linestyle="--",
        linewidth=1.1,
        alpha=0.75,
        label="input size y = m",
    )
    axis.set_xscale("log", base=2)
    axis.set_yscale("log")
    label_input_edge_ticks(axis, samples)
    axis.set_xlabel("Input edges m")
    axis.set_ylabel("Peak materialized edges")
    axis.set_title("Intermediate graph expansion")
    axis.legend(loc="upper left", fontsize=8.1, frameon=False)
    style_axis(axis)


def make_figure(
    samples: Sequence[Sample],
    summaries: Sequence[GroupSummary],
    exponents: dict[str, float | None],
) -> plt.Figure:
    matplotlib.rcParams.update(
        {
            "font.family": "DejaVu Sans",
            "font.size": 10,
            "axes.facecolor": "none",
            "figure.facecolor": "none",
            "savefig.transparent": True,
            "svg.fonttype": "none",
            "svg.hashsalt": "albf-runtime-study-v1",
        }
    )
    figure, axes = plt.subplots(1, 2, figsize=(13.2, 5.75))
    plot_runtime_panel(axes[0], samples, summaries, exponents)
    plot_structure_panel(axes[1], samples, summaries)

    fallback_legend = Line2D(
        [0],
        [0],
        color=FALLBACK_COLOR,
        marker="x",
        linestyle="None",
        markersize=6,
        label="resource or safety fallback",
    )
    figure.legend(
        handles=[fallback_legend],
        loc="upper right",
        bbox_to_anchor=(0.975, 0.975),
        frameon=False,
        fontsize=8.5,
    )
    figure.suptitle(
        "Almost-linear Bellman–Ford implementation: observed scaling",
        x=0.06,
        y=0.982,
        ha="left",
        fontsize=15,
        fontweight="semibold",
        color=TEXT_COLOR,
    )
    figure.text(
        0.06,
        0.925,
        "Raw samples are faint; solid lines and bands show medians and IQR across "
        f"{capture_description(samples)}.",
        ha="left",
        fontsize=9.2,
        color=TEXT_COLOR,
    )
    figure.text(
        0.06,
        0.02,
        "Candidates use a non-paper engineering profile. × runs preserve correctness via fallback but leave the "
        "theorem profile. Timings do not validate an m^(1+o(1)) bound.",
        ha="left",
        fontsize=8.2,
        color=TEXT_COLOR,
    )
    figure.subplots_adjust(left=0.065, right=0.985, bottom=0.15, top=0.86, wspace=0.25)
    return figure


def theme_svg(svg_text: str) -> str:
    replacements = {
        "#006ba4": "var(--viz-series-1, #006ba4)",
        "#ff800e": "var(--viz-series-2, #ff800e)",
        "#3ebcd2": "var(--viz-series-3, #3ebcd2)",
        "#4b5563": "var(--muted-foreground, #4b5563)",
        "#9ca3af": "var(--border, #9ca3af)",
        "#b91c1c": "var(--destructive, #b91c1c)",
    }
    for literal, themed in replacements.items():
        svg_text = svg_text.replace(literal, themed)

    start = svg_text.find("<svg ")
    if start < 0:
        raise ValueError("Matplotlib output does not contain an SVG root")
    svg_text = svg_text[start:]
    svg_text = svg_text.replace(
        "<svg ",
        '<svg role="img" aria-labelledby="albf-runtime-svg-title albf-runtime-svg-desc" '
        'style="display:block;width:100%;height:auto" ',
        1,
    )
    close = svg_text.find(">")
    accessible_text = (
        '<title id="albf-runtime-svg-title">Observed runtime and graph-expansion scaling</title>'
        '<desc id="albf-runtime-svg-desc">Two log-scale panels compare solver time and peak '
        "materialized edges as the input edge count grows. Red x marks identify fallback runs.</desc>"
    )
    return svg_text[: close + 1] + accessible_text + svg_text[close + 1 :]


def write_inline_html(path: Path, svg_path: Path) -> None:
    ensure_parent(path)
    svg = theme_svg(svg_path.read_text(encoding="utf-8"))
    fragment = (
        '<section id="albf-runtime-scaling" aria-labelledby="albf-runtime-heading" '
        'style="color:var(--foreground);font-family:var(--font-sans,ui-sans-serif,system-ui,sans-serif)">\n'
        '  <h2 id="albf-runtime-heading" style="position:absolute;width:1px;height:1px;'
        'padding:0;margin:-1px;overflow:hidden;clip:rect(0,0,0,0);white-space:nowrap;'
        'border:0">Almost-linear Bellman–Ford runtime study</h2>\n'
        f"  {svg}\n"
        "</section>\n"
    )
    path.write_text(fragment, encoding="utf-8")


def main(argv: Sequence[str] | None = None) -> int:
    args = parse_args(sys.argv[1:] if argv is None else argv)
    if args.version_info:
        print(f"python={platform.python_version()}")
        print(f"matplotlib={matplotlib.__version__}")
        return 0

    samples = load_samples(args.raw_csv)
    summaries = summarize(samples)
    exponents = exponent_map(summaries)
    write_summary_csv(args.summary, summaries, exponents)
    write_markdown(args.markdown, samples, summaries, exponents)

    figure = make_figure(samples, summaries, exponents)
    ensure_parent(args.png)
    ensure_parent(args.svg)
    figure.savefig(
        args.png,
        dpi=180,
        facecolor="white",
        edgecolor="none",
        metadata={"Software": "Matplotlib; bench/runtime-study/plot_runtime.py"},
    )
    figure.savefig(
        args.svg,
        transparent=True,
        metadata={"Date": None, "Creator": "bench/runtime-study/plot_runtime.py"},
    )
    plt.close(figure)

    if args.html is not None:
        write_inline_html(args.html, args.svg)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
