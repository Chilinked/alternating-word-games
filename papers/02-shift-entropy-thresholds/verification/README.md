# Verification Scripts and Exact Certificates

This directory contains self-contained Python 3 verification scripts and exact integer certificates for *"Unavoidable sets and discontinuous entropy thresholds in finite-state shifts"* by Lin Kevin Qi.

Both scripts rely exclusively on the Python 3 standard library (`fractions`, `json`, `ast`, `collections`, `itertools`, `pathlib`) and enforce a self-AST audit prohibiting floating-point literals, true division (`ast.Div`), and external numerical libraries. All checks execute in exact integer and rational arithmetic.

## Usage

Run both verifiers from inside this directory:

```bash
python3 -B verify_cycle_lp_and_obstructions.py
python3 -B verify_sofic_and_bellman_hierarchy.py
```

Both scripts exit with status `0` when all checks pass.

## Contents

- **`verify_cycle_lp_and_obstructions.py`** — Exact integer and rational verification for Section 5:
  - **Theorem 5.3(3) & Table 1:** Exhaustive enumeration of all $2^9 = 512$ binary $3 \times 3$ matrices up to simultaneous vertex relabeling and graph reversal, confirming $24$ primitive classes ($15$ with an all-ones row or column, $3$ doubly $2$-regular, and $6$ irregular classes $M_{\mathrm{pl}}, M_{\mathrm{sg}}, M_{\mathrm{gm},1}, M_{\mathrm{gm},0}, M_3, M_6$). Verifies exact characteristic polynomials, eigenvector polynomial identities, integer matrix inequalities ($M^2 \le J$, $M^3 \le J$, $I + M \le J$, $I + M^3 \le 3J$, $M^3 \le 3J$), and rational root-isolation certificates proving $\mathrm{LP}_*(M) > \lambda$ on all $9$ classes lacking an all-ones row or column and matching constants on $22$ of the $24$ classes.
  - **Proposition 5.4 (`M_open`):** Loads `cert_mopen_k1_to_7.json` and verifies:
    1. Exact Burnside periodic-orbit counts $C_X(1..7) = (3, 6, 8, 15, 24, 52, 99)$;
    2. Explicit forbidden sets $D_k \subseteq \mathcal{L}_k(X)$ of size $C_X(k)$ for $1 \le k \le 6$ whose complements are certified acyclic by Kahn's topological sort, proving $U_X(k) = C_X(k)$ for $1 \le k \le 6$;
    3. An explicit $254$-cycle integer dual packing on $G^{[7]}$ with denominator $96$, maximum edge load $96$, and total weight $9512 / 96 = 1189 / 12 > 99$, proving $U_{\mathrm{frac}}(7) \ge 1189/12$ and $U_X(7) \ge 100 > 99 = C_X(7)$;
    4. Exact rational spectral bounds confirming $\mathrm{LP}_*(M_{\mathrm{open}}) = \lambda$.

- **`cert_mopen_k1_to_7.json`** — Machine-readable exact integer certificate for $M_{\mathrm{open}}$ containing the $4 \times 4$ adjacency matrix, the six minimum unavoidable sets $D_1, \ldots, D_6$ (0-indexed states `0..3` corresponding to states `1..4` in the paper), and the $254$ directed cycles with positive integer weights certifying $U_{\mathrm{frac}}(7) \ge 1189/12$.

- **`verify_sofic_and_bellman_hierarchy.py`** — Finite-case exact cross-checks for Sections 4 and 5:
  - **Theorem 1.3 & Corollary 4.1 (`X_even`):** Verifies $C_{X_{\mathrm{GM}}}(k+1) = C_{X_{\mathrm{even}}}(k+1) - \mathbf{1}_{\{k\text{ even}\}}$, the exact orbit-incidence bound on $\mathcal{P}_{k+1}(X_{\mathrm{even}})$, projected minimum unavoidable sets $D_k$ of size $C_{X_{\mathrm{GM}}}(k+1)$ leaving the lifted right-resolving Fischer-cover graph $G_{\mathrm{even}}^{[k]} \setminus D_k$ acyclic, and nonempty zero-entropy subshift witnesses for $2 \le k \le 8$.
  - **Proposition 5.6 (`G^(s)` and `M_dp`):** Verifies in exact integer and `Fraction` arithmetic the primitivity, Perron eigenvalue $\lambda = 2$, exact Parry bound $1 + 3s/2$, and exact depth-$t$ Bellman ceilings $\mathrm{UB}_t(G^{(s)}) = 2^{s-t} + s + t/2$ ($0 \le t \le s$) for $s \in \{1, 2, 3, 4\}$, together with $\mathrm{UB}_0(M_{\mathrm{dp}}) = \mathrm{UB}_1(M_{\mathrm{dp}}) = 5/2 > 9/4 = \mathrm{UB}_2(M_{\mathrm{dp}})$ on the $4$-state matrix $M_{\mathrm{dp}}$.
