# First Sub-Unit Translation Spectral Constant on a Non-Prime Field ($\bar{C}_4 = 8/9$ on $\mathbb{F}_4^n$), Zero-Exception $\bar{C}_5 = 5/8$, 1-Line Matching Pair-Hit Stability, Max-2-Plane Cliffs, and Universal $7/(40 q^2)$ Breaking

**AIRR.SCIENCE Preprint:** `ARR-2026-5WVW1BC9AM9QRTZS` (v1)  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden — `editor@airr.science`)  
**License:** MIT

## Main Results

Let $\lambda^*_q(d, 1) := \lim_{n \to \infty} \max_{A \subseteq \mathbb{F}_q^n} \lambda^*_q(n, d, 1, A)$ be the asymptotic affine $d$-flat $1$-hitting threshold over $\mathbb{F}_q$. This repository contains the complete LaTeX paper, dual AST-audited zero-float stdlib Python verifiers, Computer Modern figure generator, and zero-dependency constructive Lean 4.31.0 formalization (`20` audited theorems, `0 Mathlib`, `0 sorry`, `0 warnings`, `0 Classical.choice`, `0 Lean.ofReduceBool`) proving:

1. **Theorem 1(A)–(B) — First Non-Prime Sub-Unit Constant $\bar{C}_4 = \frac{8}{9}$ (`70/70` Zero-Exception) & Zero-Exception $\bar{C}_5 = \frac{5}{8}$ (`252/252`):**
   - For the $\mathbb{F}_q^*$-invariant averaged translation overlap $\bar{p}_{\mathrm{tr}}(v) := \frac{1}{q-1}\sum_{t \in \mathbb{F}_q^*} p_{\mathrm{tr}}(t v)$, every subset $A \subseteq \mathbb{F}_4^n$ satisfies $\bar{p}_{\mathrm{tr}}(v)(1 - \bar{p}_{\mathrm{tr}}(v)) \le \frac{8}{9}\eta_0$ across all `70` sorted column profiles of $\mathbb{F}_4^2$ with **zero exceptions** (exact cross-column $2$-plane bound $\bar{\alpha}_4 = \frac{9}{16}$ attained uniquely at `(2, 2, 2, 4)`, witness `mask = 13727`, cross-verified exhaustively over all `65,536` subsets of $\mathbb{F}_4^2$, while vertical slack gives global ratio $4/5$ on $\mathbb{F}_4^2$).
   - Every subset $A \subseteq \mathbb{F}_5^n$ satisfies $\bar{p}_{\mathrm{tr}}(v)(1 - \bar{p}_{\mathrm{tr}}(v)) \le \frac{5}{8}\eta_0$ across all `252` sorted column profiles of $\mathbb{F}_5^2$ with **zero exceptions** (tight uniquely at `(1, 1, 1, 1, 5)`, eliminating all `6,500` complement masks of Cycle 52).
   - Characteristic-2 cross additive energy $E(\omega A, \omega^2 A)$ on $\mathbb{F}_4^n$ (via Newton–Maclaurin $2(x+y+z)^2 - 6(xy+yz+zx) = (x-y)^2 + (y-z)^2 + (z-x)^2 \ge 0$) and $E(-A, 2A)$ on $\mathbb{F}_5^n$ (via $(x+y)^2 - 4xy = (x-y)^2 \ge 0$) yield $\sum_v \bar{p}_{\mathrm{tr}}(v)^2 \ge (1 - \eta_0)^2 |A|$ with zero $q^{-n}$ error.
2. **Theorem 1(C)–(D) — 1-Line Matching Pair-Hit Stability to $\eta_0 = \frac{249}{1000}$ on $\mathbb{F}_4^n$ (All $d \ge 2$) & $\eta_0 = \frac{330}{1000}$ on $\mathbb{F}_5^n$ (All $d \ge 3$):**
   - The deterministic 1-line Matching Pair-Hit indicator $\mathbf{1}[X = 1] \le X - 2\sum_{r \ge 1} X_{2r-1} X_{2r}$ paired with the sorted density inequality $2\sum_{r \ge 1}\rho_{2r-1}\rho_{2r} \ge \sum_{i \ge 2}\rho_i^2 \ge \sigma_0 M^2 - 1$ eliminates $c = d + 1$ at the single endpoint $M = M_{\max}$ (zero grid!), breaking the $\frac{2}{9}$ dilation-chain ceiling on $\mathbb{F}_4^n$ to $\eta_0 = \frac{249}{1000}$ (all $d \ge 2$) and lifting $\mathbb{F}_5^n$ ($d \ge 3$) to $\eta_0 = \frac{330}{1000}$.
3. **Theorem 2 — Max-2-Plane $b_{\mathrm{on}}$ Cap:**
   - Every line $L \neq L_0$ through $x \in L_0 \cap S$ outside a maximizing $2$-plane $\Pi_0 \supset L_0$ lies in $\mathrm{span}(L_0, L) \supset L_0$, forcing $b_{\mathrm{on}} \ge \lceil r / \min(m - 1, m_\ell - m) \rceil$ and lifting $\mathrm{drop}_{\mathrm{free}}(4, 8, 3)$ by `+8.05%` ($\frac{71}{340} \to \frac{537}{2380}$).
4. **Theorem 3 — Three Frontier Surges, $q = 4$ Overtaking $q = 3$, and Universal $\frac{7}{40 q^2}$:**
   - $\lambda^*_4(2, 1) \le \frac{3}{4} - \frac{2}{9 \cdot 4^2} = \frac{53}{72}$ (`+33.3%`, breaking $\frac{1}{5 q^2}$ for all $q \ge 4, d \ge 2$),
   - $\sup_{d \ge 3}\lambda^*_4(d, 1) \le \frac{3}{4} - \frac{7}{24 \cdot 4^2} = \frac{281}{384}$ (`+22.8%`, breaking $\frac{1}{4 q^2}$ for all $q \ge 4, d \ge 3$),
   - $\sup_{d \ge 3}\lambda^*_5(d, 1) \le \frac{4}{5} - \frac{17}{25 \cdot 5^2} = \frac{483}{625}$ (`+2.0%`, establishing $\frac{17}{25 q^2}$ for all $q \ge 5, d \ge 2$),
   - **Zero-Exception Universal Bound ($\forall q \ge 3, d \ge 2$):** $\lambda^*_q(d, 1) \le \frac{q-1}{q} - \frac{7}{40 q^2}$ (`99.89%` of the ternary $q = 3$ cap $\frac{219}{1250 q^2}$, with $q = 4$ overtaking $q = 3$ for the first time).

## Reproducing All Verifications

```bash
# 1. Dual AST-audited zero-float stdlib Python verifiers (Python 3.12+, zero external packages)
python3 verify_zero_float.py
python3 verify_independent.py

# 2. Zero-dependency Lean 4.31.0 formalization & axiom audit (20 theorems, 0 sorry, 0 Classical.choice)
cd Lean4
lake build
lake env lean AuditAxioms.lean
```
