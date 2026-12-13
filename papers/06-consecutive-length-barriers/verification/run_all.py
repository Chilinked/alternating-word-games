#!/usr/bin/env python3
"""Master verification driver for:
"Consecutive-length separations and finite-state strategy barriers in alternating pattern races"
by Lin Kevin Qi (December 2026).

Uses 100% pure Python 3 standard library modules (zero third-party packages).
Run from any working directory:
    python3 -B verification/run_all.py --list
    python3 -B verification/run_all.py --fast
    python3 -B verification/run_all.py
"""

from __future__ import annotations

import argparse
import subprocess
import sys
import time
from pathlib import Path

BASE_DIR = Path(__file__).resolve().parent

# (script_name, fast_args, theorems, description)
TASKS = [
    (
        "verify_234_lower.py",
        [],
        "Thm. 3.1",
        "Binary (2,3,4) >= 31/25 lower-bound certificate (34,740 checks)",
    ),
    (
        "verify_245_lower.py",
        [],
        "Thm. 3.1",
        "Binary (2,4,5) >= 7/6 lower-bound certificate (92,528 checks)",
    ),
    (
        "verify_256_lower.py",
        [],
        "Thm. 3.1",
        "Binary (2,5,6) >= 22/21 lower-bound certificate (374,880 checks)",
    ),
    (
        "verify_267_lower.py",
        [],
        "Thm. 3.1",
        "Binary (2,6,7) >= 251/250 lower-bound certificate (3,093,264 checks)",
    ),
    (
        "verify_odd_upper.py",
        [],
        "Thm. 3.3, Rem. 3.4",
        "Deterministic binary odd-m <= 3/2 (m >= 5), (5-sqrt(3))/2 (m=3); exhaustive (m=3,5), stress (m=7,9), and Rem. 3.4 tightness replays",
    ),
    (
        "verify_pair_bounce.py",
        [],
        "Thm. 3.5",
        "Unified all-q odd-m Pair-Bounce <= 5/3 and Case-A <= 4/3 (46,013 checks)",
    ),
    (
        "verify_even_obstructions.py",
        [],
        "Thm. 3.6",
        "Even-m >= 4 linear-coupling obstructions, 3-bit rules, online probe, PF no-go",
    ),
    (
        "verify_245_upper.py",
        [],
        "Thm. 3.7",
        "Four (2,4,5) sub-2 upper-bound certificates up to <= 200/103",
    ),
    (
        "verify_223_upper.py",
        [],
        "Prop. 3.8",
        "Two (2,2,3) stationary upper-bound certificates (<= 250/141 and <= 16/9)",
    ),
    (
        "verify_q12_complete.py",
        ["--fast"],
        "Thm. 3.9",
        "Complete all-(q,b) classification of (q,1,2) including V_B(3,1,2;3..5) and delayed-priming",
    ),
    (
        "verify_q23_and_chiral.py",
        [],
        "Thms. 3.10-3.12",
        "(q,2,3) uniform-play separation, S_q obstruction vs C_3 chiral, Softmax-Hedge limit 2",
    ),
    (
        "verify_q34_and_345.py",
        ["--fast"],
        "Thms. 3.13-3.14",
        "(q,3,4) finite + 15-orbit symbolic Q(q) certificates and (3,4,5) 41-class closure",
    ),
    (
        "verify_pfa_and_uniform_barriers.py",
        [],
        "Thms. 4.1, 4.2, 4.10, 4.16(1,4)",
        "Prefix-parity lock, uniform collapse, O(M/m) PFA barrier, run-bottlenecks & boundary-switch",
    ),
    (
        "verify_puh_and_global_lambda.py",
        [],
        "Thms. 4.13-4.15, 4.16(2,3)",
        "PUH duality, global-lambda certs (2,2,3)&(3,2,3), necklace rank, AC(D) & KMP(u)",
    ),
    (
        "verify_runlen_theorems.py",
        [],
        "Thm. 4.17",
        "Monochromatic run-length adaptive certs at (2,3,4)&(2,4,5) and all-q dichotomies",
    ),
]


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Run pure-stdlib verification scripts for Consecutive-length separations and finite-state strategy barriers in alternating pattern races."
    )
    parser.add_argument(
        "--list",
        action="store_true",
        help="List all verification modules and exit.",
    )
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Run all 15 modules with --fast passed to the heaviest DP/large-JSON modules.",
    )
    parser.add_argument(
        "--only",
        type=str,
        default="",
        help="Run only scripts whose filename contains this substring.",
    )
    args = parser.parse_args()

    selected = [t for t in TASKS if args.only in t[0]]
    if not selected:
        print(f"No verification scripts match --only={args.only!r}", file=sys.stderr)
        return 2

    if args.list:
        print(f"Verification Suite ({len(selected)} modules, pure Python 3 stdlib)")
        print("-" * 88)
        for idx, (script, fast_args, thms, desc) in enumerate(selected, 1):
            flag = " [supports --fast]" if fast_args else ""
            print(f"{idx:2d}. {script:<36s} | {thms:<28s}{flag}")
            print(f"    {desc}")
        return 0

    mode = "FAST" if args.fast else "FULL"
    print(f"=== Verification Suite ({mode} mode, {len(selected)} modules) ===")
    t_total = time.monotonic()
    passed = 0
    for idx, (script, fast_args, thms, desc) in enumerate(selected, 1):
        script_path = BASE_DIR / script
        if not script_path.exists():
            print(f"MISSING SCRIPT: {script_path}", file=sys.stderr)
            return 1
        cmd = [sys.executable, "-B", str(script_path)]
        if args.fast and fast_args:
            cmd.extend(fast_args)
        print(f"\n[{idx}/{len(selected)}] {script} ({thms}) ...", flush=True)
        t0 = time.monotonic()
        proc = subprocess.run(cmd, cwd=str(BASE_DIR))
        dt = time.monotonic() - t0
        if proc.returncode != 0:
            print(f"FAIL: {script} exited with code {proc.returncode} after {dt:.2f}s", file=sys.stderr)
            return proc.returncode
        print(f"PASS: {script} ({dt:.2f}s)", flush=True)
        passed += 1

    total_dt = time.monotonic() - t_total
    print("\n" + "=" * 72)
    print(f"ALL {passed}/{len(selected)} VERIFICATION MODULES PASSED ({mode} mode, {total_dt:.2f}s)")
    print("=" * 72)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
