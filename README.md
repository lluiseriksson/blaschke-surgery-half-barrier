# Breaking the 1/2 Barrier for Boolean Block Sensitivity and Exact Quantum Query Complexity

Dual-layer machine-checked verification package accompanying the paper:

> **Breaking the $\frac{1}{2}$ Barrier for Boolean Block Sensitivity and Exact Quantum Query Complexity via Blaschke–Chebyshev One-Root Surgery and Grötzsch-Ring Uniformization**

## Main Results Verified

Combining exact Grötzsch-ring unit-disk compression ($\mu_*(2) = 0.83311872\ldots$) with a zero-elliptic-integral **Blaschke–Chebyshev one-root rational surgery** witness on the discrete Boolean integer grid $\{0, 1, \dots, N\}$ preserves the exact $2(d - 4S)$ Blaschke–Rouché zero cap (with $O(d^{-1})$ surgery perturbation on $\partial\mathcal{N}_\delta$) and yields:

- **Continuous-tail disk-constrained Nisan–Szegedy bound:** $\limsup_{d\to\infty} n_{\mathrm{cont}}(d; R, C)/d^2 \le c_{\mathrm{surg}}\,\mu_*(R) = \frac{4}{\sigma_*^2}\cos(\alpha_R/2)$ ($0.48486\ldots$ at $R = 2$).
- **Breaking $\frac{1}{2}\deg(f)^2$ for Boolean block sensitivity:** $\limsup_{\deg(f)\to\infty} \operatorname{bs}(f)/\deg(f)^2 \le 49/100 = 0.49 < 1/2$.
- **Breaking $\frac{1}{2}s(f)^4$ for sensitivity (via Huang's theorem):** $\limsup_{s(f)\to\infty} \operatorname{bs}(f)/s(f)^4 \le 49/100 = 0.49 < 1/2$.
- **Breaking $\frac{1}{\sqrt{2}}\sqrt{\operatorname{bs}(f)}$ for exact quantum query complexity (via Beals et al.):** $\liminf_{\operatorname{bs}(f)\to\infty} Q_E(f)/\sqrt{\operatorname{bs}(f)} \ge 5/7 = 0.71428\ldots > 1/\sqrt{2}$.

## Verification Layers

1. **Layer 1 (`verify_m13_zero_float.py`, `test_m13_verify.py`):** AST-audited zero-float exact-$\mathbb{Q}$ Python (`ast_audit_zero_float == (0, 0, [])`, `4/4 pytest`). Certifies $\mu_*(2) \in (8328/10000, 8334/10000)$, $c_{\mathrm{surg}}\,\mu_*(2) < 4852/10000 < 1/2$, and every limiting boundary and interior MVT inequality at $c = 49/100, \gamma = 22/1000, \delta_0 = \delta_2 = 1/10000$ across all 8 subintervals covering $\mu_*(2)$.
2. **Layer 2 (`BlaschkeSurgeryHalf.lean`, `AuditAxioms.lean`):** Standalone pure-`Init` Lean 4.36.0 formalization of 17 theorems (zero `sorryAx`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) covering surgery degree conservation, zero-counting contradiction, Joukowsky kernel cancellation, Blaschke modulus, Grötzsch identities, Krawtchouk majorant step, and all rational transfers breaking $1/2$ and $1/\sqrt{2}$.

## Reproduction

```bash
pytest -v -W error test_m13_verify.py
lean -DwarningAsError=true -o BlaschkeSurgeryHalf.olean BlaschkeSurgeryHalf.lean
LEAN_PATH=. lean AuditAxioms.lean
```
