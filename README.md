# PC-141 (`YM-R12`): Unconditional All-$N \ge 2$ Positivity of the One-Loop Polarization Splitting $\Delta_N^{(1)}$, Explicit Action Constants, and $N$-Deterioration Audit for Twisted $SU(2)$ Lattice Gauge Theory

**Author:** Bo Chen (University of Hong Kong)

Standalone mathematical monograph, zero-dependency Lean 4.35.0 formalization, and pure Python 3 standard-library verification package for roadmap node **`YM-R12`** (*Twist-induced weak-coupling gap and bound state at fixed size*) of `PC-141` (Yang–Mills existence and mass gap), directly auditing T. Misumi (`arXiv:2612.00849v1`, 1 December 2026) and answering Challenge `OpenRSI-Foundation/physics-commons#4208`.

## Summary of Results and Relation to Prior Work

Prior to this work:
- **J. Snippe (*Nucl. Phys. B* **498** (1997) 347–396, eq. (147) (`arXiv:hep-lat/9701002`, §6.2, eq. (125)); ref. `[33]` of `arXiv:2612.00849v1`)**, attributing the analytic spin-splitting formula to **P. van Baal's dimensional-regularization results**, recorded the continuum one-loop twisted-tube mass-splitting coefficient for $SU(2)$ ($N_c = 2$) as $a_0(A^+) - a_0(A^-) = -\frac{1}{6\pi^2}$ in units of $m = \frac{2\pi}{N_c L} = \frac{\pi}{L}$ (with $A^+$ the scalar and $A^-$ the vector torelon), which converts directly to $\Delta_\infty^{(1)} = \lim_{N \to \infty} L(m_V - m_S)/g_0^2|_{g_0 \to 0} = (L m)(a_0(A^-) - a_0(A^+)) = \frac{\pi}{6\pi^2} = \frac{1}{6\pi}$.
- **T. Misumi (`arXiv:2612.00849v1`, 1 Dec 2026)** proved the fixed-$N$ weak-coupling vacuum, clustering, gap limits, and neutral glueball bound state (Theorems 1–5) with unquantified $N$-independent numerical constants in Lemmas 1–2 and an unquantified small-coupling radius $g_*(N)$, certified the finite-$N$ lattice one-loop polarization splitting $\Delta_N^{(1)} > 0$ at 7 sizes $N \in \{2,3,4,6,8,12,16\}$, and explicitly requested independent verification.
- **`rStation paper 6` (3 Dec 2026)** extended the outward-rounded interval verification of $\Delta_N^{(1)} > 0$ to $2 \le N \le 64$, established uniform binding bounds $f_N(d) > f_3(+\infty) = \frac{361}{17280\sqrt{5}}$, and counted threshold bound states across the 20 neutral channels, while explicitly leaving finite-$N$ positivity $\Delta_N^{(1)} > 0$ for $N > 64$ open (quoting the numerical estimate $\approx 0.05305$ without noting Snippe's analytic continuum value $\frac{1}{6\pi}$) and treating Misumi's large-field and cluster-expansion estimates as an external black box.

This package contributes four main theorems (detailed in [proof.md](proof.md) and [paper/main.pdf](paper/main.pdf)):

1. **Theorem 1 (Explicit-Constant Global Action Bounds & $\frac{1}{9}N^4$ Sharpness):** Replaces the unquantified constants of Misumi Lemmas 1–2 with explicit certified values $|q_x|^2 \le \frac{9\pi^2}{2} N^3 S_x < 45 N^3 S_x$, $|q_e|^2 \le \frac{5\pi^2}{2} N^3 S_e + \frac{9\pi^2}{2} N^4(S_x + S_{x'}) < 25 N^3 S_e + 45 N^4(S_x + S_{x'})$, and $\lambda_0(N) = \frac{1}{180 N^4}$ on open base rectangles; certifies the exact $\frac{1}{9} N^4$ sharpness lower bound from Appendix A eqs. (A12)–(A14); and verifies exact $\mathbb{Z}_2$ center-sign integration (eqs. (36)–(40)) and the Challenge `#4208` area-bound string-tension decay.
2. **Theorem 2 (Stage-by-Stage $N$-Deterioration of the Sufficient Conditions in Misumi's Method):** Audits Misumi §§V–IX and Appendices B–F using $c_0(N) = \frac{\lambda_0(N)^2}{4\lambda_1} = \frac{1}{129600\,\lambda_1 N^8}$ (Appendix D.3 of `arXiv:2612.00849v1` with $\lambda_0(N) = \frac{1}{180 N^4}$), showing that the single-block compensated-Gaussian determinant $(2\lambda_1/c_0)^{3N^2/2} = \exp(12 N^2 \log N + O(N^2))$ requires cutoff radius $r_\beta(N) = \Omega(N^5\sqrt{\log N})$ within Misumi's large-field estimate, so Misumi's eq. (82) polymer convergence sufficiency condition restricts the bare coupling to $g_*(N) = O(\exp(-C N^2 \log N))$ ($C \ge 12$), and even if small-field interactions are refactored into $O(1)$-coordinate factors, the single-block Taylor sufficiency condition $g_0 r_\beta(N)^3 \ll 1$ in Misumi's method yields the limit $g_0 \ll N^{-15}(\log N)^{-3/2}$ (compared with the fixed-$L$ asymptotic-freedom scaling $g_0(N) = \Theta((\log N)^{-1/2})$ in `YM-R15`).
3. **Theorem 3 (First-Principles Symbolic $20\times 20$ Tree Matrix & 20-Channel Exclusion):** Independently derives all 100 general-$N$ and 36 $N=2$ Umklapp entries of $M_{\mathrm{full}} = M \oplus M_{\mathrm{same}}^{\oplus 4}$ directly from eq. (132) via exact rational Pauli algebra, certifies on-shell field-redefinition invariance (133), proves the exact continuum limits $\frac{9}{16\pi^3}$ and $\frac{1}{\pi^3}$ analytically in `proof.md`, and formalizes the algebraic, polynomial, and rational inequalities for Theorem 3 (coordinate-redefinition invariance, $a_S(s_N) \ge \frac{14}{3}$, secular root monotonicity, rational bounds on $f(2, +\infty)$ and $f(3, +\infty)$ giving $f(N, d) > f(N, +\infty) \ge f(3, +\infty) = \frac{361}{17280\sqrt{5}}$, and 20-channel polynomial spectral exclusion) in Lean 4.35.0.
4. **Theorem 4 (Unconditional Proof of $\Delta_N^{(1)} > 0$ for EVERY Integer $N \ge 2$, Lattice Proof of the Known Continuum Limit $\frac{1}{6\pi}$, and $O(N^{-2})$ Convergence Rate):** Reduces the 120-term Pauli 1-loop diagrams identically on shell to a 2-line formula, proves $\Delta_N^{(1)} > 0$ purely analytically for **every $N \ge 6$** (via Schwinger–Poisson–Bessel factorization, exact Bessel–Wronskian power-series identities, AM-GM polynomial dominance, and 4-line Riccati ODE barriers), certifies $N \in \{2,3,4,5\}$ (plus $6,8,12,16$ strictly inside Misumi Table I) by pure-stdlib directed-rounding `Decimal` interval arithmetic, and provides a rigorous lattice Schwinger–Poisson–Bessel derivation of the known continuum value $\lim_{N\to\infty}\Delta_N^{(1)} = \frac{1}{6\pi} = 0.053051647697\dots$ (Snippe 1997, *Nucl. Phys. B* **498**, eq. (147); `arXiv:hep-lat/9701002`, §6.2, eq. (125) / van Baal) with an explicit uniform $\Delta_N^{(1)} = \frac{1}{6\pi} + O(N^{-2})$ lattice error bound.

## Package Contents

- `proof.md` — Complete self-contained mathematical proof of Theorems 1–4 and verification scope.
- `paper/main.tex`, `paper/main.pdf` — Publication-ready LaTeX monograph (zero warnings, zero overfull/underfull boxes).
- `check.py` — 100% pure Python 3 standard-library verification script (8 suites, including 6 negative/tamper controls; zero external dependencies or paths).
- `check_output.txt` — Recorded output of `python3 -I -B check.py`.
- `upstream_reference_manifest.json` — Self-contained reference data from `arXiv:2612.00849v1` Table I and equation index.
- `lean/` — Standalone zero-dependency Lean 4.35.0 project (`YMR12/TwistedKinematics.lean`, `YMR12/GlobalActionBound.lean`, `YMR12/ScatteringAndBinding.lean`, `YMR12/PolarizationAndScaling.lean`).
- `check_lean.sh` & `lean_verification.log` — Reproducible Lean 4.35.0 build (`-DwarningAsError=true`, 0 `sorry`, 0 `native_decide`, 32 theorems audited on standard axioms `[propext, Classical.choice, Quot.sound]`).

## Reproduction Commands

```bash
# 1. Pure Python 3 standard-library verification (all 8 suites)
python3 -I -B check.py

# 2. Standalone zero-dependency Lean 4.35.0 formal verification
./check_lean.sh
```

## Scope Statement

Lean 4.35.0 formally verifies all algebraic, quaternion, rational, polynomial, spectral-exclusion, Riccati-barrier, and $N$-deterioration scaling inequalities across the 4 modules (32 audited theorems). Analytic Bessel/Schwinger/Poisson steps in Theorem 4 are proved completely in `proof.md` and `paper/main.pdf` and cross-checked in `check.py`, while $N \in \{2,3,4,5,6,8,12,16\}$ are certified by directed-rounding `Decimal` interval arithmetic in `check.py`. This work audits Misumi's fixed-$N$ proof and quantifies its $N$-deterioration; it does not claim an $N$-uniform decompactification limit (`YM-R15`).
