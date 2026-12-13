# Optional Verification Script

All theorems and proofs in *Random target sets in alternating word games* are 100% self-contained and computer-free. Nothing in the manuscript depends on computer execution.

The script `verify_joint_scaling_and_windows.py` is provided solely as an optional, pure-stdlib, exact-rational (`fractions.Fraction`, zero floats, zero floating-point division) arithmetic sanity check for auxiliary algebraic identities and finite-$q$ critical-parameter brackets:

1. Exact binary values $u_c(2) = 2/3$, $r_c(2) = 27/32$, $\theta_c(2) = 64/81$ and rational root isolation for $q \in \{2, 3, 4, 5, 6, 8, 10, 15, 20, 30, 50, 100\}$.
2. Strict ordering $r_c(q) > \rho_*(q)$ (equivalently $p_c(q) < p_{\Gamma_1}(q) < p_*(q)$) across those alphabet sizes via outward-rounded rational Taylor brackets.
3. Strict subcritical contraction $\lambda(q, r_c(q) + \varepsilon/q) < 1$ for $2 \le q \le 20$ at $\varepsilon \in \{1/20, 1/5, 1/2\}$.
4. Exact polynomial and combinatorial identities used in the proofs (numerator cancellation in $(\ln \lambda_q)'(u) < 0$, the binomial MGF variance identity for $X = (1-\rho)^M$, the rooted ordered tree bound $S_k \le 16^k$ for $1 \le k \le 25$, and $\ln 20 > 299/100$).

## Usage

Run directly from this directory with Python 3 (no third-party packages required):

```bash
python3 verify_joint_scaling_and_windows.py
```
