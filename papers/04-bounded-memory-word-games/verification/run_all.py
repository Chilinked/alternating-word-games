#!/usr/bin/env python3
"""Standalone verification driver for:
"Finite-horizon, bounded-memory, and biased unavoidable sets in alternating word games"
by Lin Kevin Qi.

Runs all 10 pure-stdlib Python 3.9+ and C++17 verifiers together with the
4 exact rational LP certificates in `certs/`, checking SHA-256 digests first
and compiling C++17 programs into a temporary directory so no build artifacts
pollute `verification/`.

Usage:
  python3 -B run_all.py              # Full verification suite (includes n=9 & m_2(10)=7)
  python3 -B run_all.py --fast       # Fast verification pass (skips n=9 & m_2(10)=7)
  python3 -B run_all.py --skip-cpp   # Run only the 5 Python verifiers
  python3 -B run_all.py --list       # List all verification stages and exit
"""

from __future__ import annotations

import argparse
import hashlib
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent

EXPECTED_SHA256 = {
    "check_extrema.py": "1abf84a5a329d3072d16e3dca2f9b02318b64d4b407d4a76fbf059676171e935",
    "independent_check.cpp": "a1323984f56cef57ea77570cacde24317a9bfec058dc3d54f56c75d06756a591",
    "verify_finite_closures.cpp": "81027bc4afe077a2e6def93c86434d1dc5cc96d50ef92a612487350d682973a0",
    "verify_generalizations.py": "011e168a839e72ef27da7ab0602f70f57d1ec474fa11e22572136a85aeef6b1c",
    "verify_biased_asymptotics_and_zimin.py": "fae3fda81e3b13c8801e2c20d189f69ffad7532671be797731845b650c5aec8c",
    "verify_s2_all_k.cpp": "1e01a464b550ea0037efc3db3ae03dda67fbde711ca7b7358f1c26652930abf5",
    "verify_s2_odd_all_k.cpp": "1705bd2fcc8a1b86f8d71b7fa4532798b57c214c1215eedf8a969d46893a8d95",
    "verify_dfes_and_transducers.cpp": "5772e6268e50f11018611aa1328293b53ed3d02bf8de771fb4b58a39c0f94c4f",
    "verify_steady_state_matching.py": "18642edaf55f1ddb5678892d6582d03a4e65278261e44cafeaa12278d78727ac",
    "verify_barriers_and_duals.py": "724fbfd5cb1c80e56e655655e6a6c29959c3d7b656191b78b90ba5095d24e557",
    "certs/cert_lp_n6_p3.json": "a49da8b43d09057e1da076593e7734015650d4d93e623a5339c7e9a8b5346908",
    "certs/cert_lp_n6_p4.json": "fe30fc338988bc3fb477dd3af4b29d64c130f4847597740b2161b4fe871096b7",
    "certs/cert_lp_n8_p4.json": "fe647e60a667babe193cfd58041ee2caf3ee90f486be7bb3a7bfdf1ccd788d0e",
    "certs/cert_lp_n10_all.json": "91b78c624d0fc7e3266a28703a9964060527e44f9864ac2240eb373eef19e504",
}

STAGES = [
    {
        "id": 1,
        "name": "verify_steady_state_matching.py",
        "kind": "py",
        "args_full": [],
        "args_fast": [],
        "desc": "Remark 3.4: (3, 3) transducer counterexample (8 shared trajectories, 16 distinct necklaces)",
    },
    {
        "id": 2,
        "name": "verify_biased_asymptotics_and_zimin.py",
        "kind": "py",
        "args_full": [],
        "args_fast": [],
        "desc": "Lemma 4.4, Theorem 4.5, Theorem 4.7: Zimin border bound, k=1 thresholds, track alignment, A_q^{(rA)}(k)",
    },
    {
        "id": 3,
        "name": "verify_generalizations.py",
        "kind": "py",
        "args_full": [],
        "args_fast": [],
        "desc": "Sections 2-4: finite deadlines, one-state/delay-d bounds, transducer periodicity, and biased games (Prop. 4.1, Thms. 4.2-4.3)",
    },
    {
        "id": 4,
        "name": "verify_barriers_and_duals.py",
        "kind": "py",
        "args_full": [],
        "args_fast": [],
        "desc": "Proposition 5.1(3)-(4) & Table 3: exact rational LP duals (certs/cert_lp_*.json), exact row counts (26,53,88) & matching primals, (4,4) primal, k=6 witness",
    },
    {
        "id": 5,
        "name": "check_extrema.py",
        "kind": "py",
        "args_full": ["--nine"],
        "args_fast": [],
        "desc": "Section 1 & Section 2: small unrestricted minima (m_2(2)..m_2(8); m_2(9)=6 in full mode) and finite deadline checks (560 3-word sets at H=5; t=2k for k=1,2,3)",
    },
    {
        "id": 6,
        "name": "verify_s2_all_k.cpp",
        "kind": "cpp",
        "flags": ["-O3", "-std=c++17"],
        "args_full": [],
        "args_fast": [],
        "desc": "Theorem 3.6 (even) & Table 2: base cases, mod-840 sweep, m_{2,2}(11) = 8, mixed-transient checks (k<=60), and even-exception sanity checks across all 256 two-state binary machines",
    },
    {
        "id": 7,
        "name": "verify_s2_odd_all_k.cpp",
        "kind": "cpp",
        "flags": ["-O3", "-std=c++17"],
        "args_full": [],
        "args_fast": [],
        "desc": "Theorem 3.6 (odd) & Table 2: base cases, mod-840 sweep, k in {6,7} checks, analytic integer bounds (k<=50), and k<=60 sanity checks across all 256 two-state binary machines",
    },
    {
        "id": 8,
        "name": "verify_dfes_and_transducers.cpp",
        "kind": "cpp",
        "flags": ["-O3", "-std=c++17"],
        "args_full": [],
        "args_fast": [],
        "desc": "Theorem 3.3(2): active-subgraph periodicity & exhaustive steady-state closures across all 46,656 (3,2)- and (2,3)-transducers",
    },
    {
        "id": 9,
        "name": "independent_check.cpp",
        "kind": "cpp",
        "flags": ["-O3", "-std=c++17"],
        "args_full": [],
        "args_fast": [],
        "desc": "Section 1: standalone C++17 binary exclusions for m_2(8) = 5 and m_2(9) = 6",
    },
    {
        "id": 10,
        "name": "verify_finite_closures.cpp",
        "kind": "cpp",
        "flags": ["-O3", "-std=c++17", "-pthread"],
        "args_full": [],
        "args_fast": ["--skip-n10"],
        "desc": "Section 1: exact cold-start Aho-Corasick witnesses, m_4(4) = 8, and m_2(10) = 7 (skipped under --fast)",
    },
]


def verify_sha256() -> None:
    print("=== Checking SHA-256 digests ===")
    for rel, expected in EXPECTED_SHA256.items():
        path = HERE / rel
        if not path.is_file():
            raise FileNotFoundError(f"Missing verification file: {rel}")
        actual = hashlib.sha256(path.read_bytes()).hexdigest()
        if actual != expected:
            raise RuntimeError(
                f"SHA-256 mismatch for {rel}:\n  expected {expected}\n  actual   {actual}"
            )
    print(f"[PASS] All {len(EXPECTED_SHA256)} verification files match recorded SHA-256 digests.\n")


def find_cpp_compiler() -> str:
    for cand in ("c++", "clang++", "g++"):
        found = shutil.which(cand)
        if found:
            return found
    raise RuntimeError("No C++17 compiler (c++, clang++, or g++) found on PATH.")


def run_cmd(cmd: list[str], cwd: Path) -> None:
    proc = subprocess.run(cmd, cwd=str(cwd), check=False)
    if proc.returncode != 0:
        raise RuntimeError(f"Command failed with exit code {proc.returncode}: {' '.join(cmd)}")


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--list", action="store_true", help="List all verification stages and exit.")
    parser.add_argument(
        "--fast",
        action="store_true",
        help="Run all analytic/rational checks and fast C++17 closures, skipping n=9 in check_extrema.py and m_2(10)=7 in verify_finite_closures.cpp.",
    )
    parser.add_argument("--skip-cpp", action="store_true", help="Run only the Python verifiers.")
    parser.add_argument("--skip-sha256", action="store_true", help="Skip SHA-256 integrity checks.")
    args = parser.parse_args()

    if args.list:
        for st in STAGES:
            mode = "Python" if st["kind"] == "py" else "C++17"
            print(f"{st['id']:2d}. [{mode:6s}] {st['name']} — {st['desc']}")
        return 0

    t_start = time.monotonic()
    if not args.skip_sha256:
        verify_sha256()

    compiler = None if args.skip_cpp else find_cpp_compiler()

    with tempfile.TemporaryDirectory(prefix="bounded_memory_verify_") as tmpdir:
        tmp = Path(tmpdir)
        ran = 0
        for st in STAGES:
            if st["kind"] == "cpp" and args.skip_cpp:
                print(f"[SKIP] Stage {st['id']:2d}: {st['name']} (--skip-cpp)")
                continue

            stage_args = st["args_fast"] if args.fast else st["args_full"]
            t0 = time.monotonic()
            print(f"=== Stage {st['id']:2d}/{len(STAGES)}: {st['name']} {' '.join(stage_args)} ===")
            print(f"    {st['desc']}")
            if st["kind"] == "py":
                run_cmd([sys.executable, "-B", str(HERE / st["name"]), *stage_args], cwd=HERE)
            else:
                exe = tmp / Path(st["name"]).stem
                compile_cmd = [compiler, *st["flags"], str(HERE / st["name"]), "-o", str(exe)]
                run_cmd(compile_cmd, cwd=HERE)
                run_cmd([str(exe), *stage_args], cwd=HERE)
            dt = time.monotonic() - t0
            print(f"[PASS] Stage {st['id']:2d} completed in {dt:.2f}s.\n")
            ran += 1

    total_dt = time.monotonic() - t_start
    print(f"ALL {ran} VERIFICATION STAGES PASSED ({total_dt:.2f}s total).")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
