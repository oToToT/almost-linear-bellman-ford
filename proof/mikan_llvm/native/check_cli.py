#!/usr/bin/env python3
"""Differential smoke tests for the public Mikan executable once linked."""

from argparse import ArgumentParser
from pathlib import Path
import random
import subprocess


MIN_I64 = -(1 << 63)
MAX_I64 = (1 << 63) - 1
MIN_WORD = -(1 << 1023)
MAX_WORD = (1 << 1023) - 1


def reference(n, src, arcs):
    if not 0 <= src < n or any(not (0 <= u < n and 0 <= v < n) for u, v, _ in arcs):
        return "invalid"
    dist = [None] * n
    dist[src] = 0
    for _ in range(n - 1):
        changed = False
        for u, v, w in arcs:
            if dist[u] is not None and (dist[v] is None or dist[u] + w < dist[v]):
                dist[v] = dist[u] + w
                changed = True
        if not changed:
            break
    if any(dist[u] is not None and (dist[v] is None or dist[u] + w < dist[v])
           for u, v, w in arcs):
        return "negative cycle"
    if any(d is not None and not MIN_WORD <= d <= MAX_WORD for d in dist):
        return "overflow"
    return " ".join("inf" if d is None else str(d) for d in dist)


def cases(count):
    yield "empty-invalid", 0, 0, []
    yield "isolated-source", 1, 0, []
    yield "invalid-source", 3, 3, [(0, 1, 5)]
    yield "invalid-endpoint", 3, 0, [(1, 3, -1)]
    yield "parallel-arcs-and-unreachable", 5, 0, [(0, 1, 9), (0, 1, 1), (1, 2, -4), (2, 3, 5)]
    yield "reachable-negative-cycle", 4, 0, [(0, 1, -3), (1, 2, 1), (2, 1, -2)]
    yield "unreachable-negative-cycle", 4, 0, [(0, 1, -3), (2, 3, 1), (3, 2, -2)]
    yield "signed-lower-bound", 2, 0, [(0, 1, MIN_I64)]
    yield "below-i64-but-exact-in-i1024", 3, 0, [(0, 1, MIN_I64), (1, 2, -1)]
    yield "twice-signed-lower-bound", 3, 0, [(0, 1, MIN_I64), (1, 2, MIN_I64)]
    yield "above-i64-but-exact-in-i1024", 3, 0, [(0, 1, MAX_I64), (1, 2, 1)]
    yield "beyond-leaf-size", 20, 0, [(u, u + 1, (-1)**u * (u + 1)) for u in range(19)]
    n = 96
    potential = [(-1)**v * (v**2 + v) for v in range(n)]
    yield "larger-mixed-sign-cyclic", n, 0, [
        (u, v, potential[v] - potential[u] + k)
        for u in range(n) for k, v in enumerate(((u + 1) % n, (u + 11) % n, (u - 7) % n))
    ]
    rng = random.Random(846513)
    for i in range(count):
        n = rng.randint(3, 17)
        dag = i % 2
        possible = [(u, v) for u in range(n) for v in range(n) if not dag or u < v]
        darts = [(*rng.choice(possible), rng.randint(-20, 30)) for _ in range(3 * n)]
        yield f"random-{i:02d}", n, rng.randrange(n), darts


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("executable", type=Path)
    parser.add_argument("--random", type=int, default=8)
    parser.add_argument("--timeout", type=float, default=30)
    args = parser.parse_args()
    suite = list(cases(args.random))
    for name, n, s, arcs in suite:
        data = "\n".join([f"{n} {len(arcs)} {s}", *(f"{u} {v} {w}" for u, v, w in arcs)]) + "\n"
        expected = reference(n, s, arcs)
        result = subprocess.run([str(args.executable.resolve())], input=data, capture_output=True,
                                text=True, timeout=args.timeout, check=False)
        actual = result.stdout.strip()
        if result.returncode or actual != expected:
            raise SystemExit(f"{name}: expected {expected!r}, got {actual!r} (exit {result.returncode})"
                             f"\n{result.stderr}\nInput:\n{data}")
    print(f"Mikan CLI matched the independent reference on {len(suite)} cases.")


if __name__ == "__main__":
    main()
