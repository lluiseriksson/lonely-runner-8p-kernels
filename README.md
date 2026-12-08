# Lonely Runner Conjecture: 8-Runner (`k=7`) Modulo-8p Shift Kernels & Constructive Bounds

Formal Lean 4.36.0 (`Init`-only, zero `Classical.choice`, zero `sorry`) + AST-pure zero-float exact-$\mathbb{Z}/\mathbb{Q}$ investigation of the **Lonely Runner Conjecture** (`LonelyRunnerConjecture.lonely_runner_conjecture`), focused on the critical first open 8-runner (`k = 7`) modulo-$8p$ covering branches (`R1.H2.R1.H3.*`) and $k=2..18$ constructive witness regimes.

## Key Verified Results

1. **Universal `Init`-Only Lean 4.36.0 Proofs (`lean/LonelyRunnerKernels.lean`, `-DwarningAsError=true`):**
   - **26/26 theorems verified** with zero `sorry`, zero `Classical.choice`, zero `Mathlib`, zero `grind`.
   - **Constructive $k=2$ (3-Runner) Proof (`two_runner_always_lonely`):** Proves unconditionally for every $0 < w_0 < w_1$ that dividing by $g = \gcd(w_0, w_1)$ and solving the Bezout midpoint congruence mod $q = (w_0 + w_1)/g$ yields an exact rational lonely witness.
   - **Universal $\{1,\dots,7\}$ Modulo-$p$ Interval Theorem (`universal_1_to_7_blocks_8r_all_n`):** Proves for **every** integer $n \ge 17$ with $8 \nmid n$ that no multiplier $r < n$ keeps all $\{1,\dots,7\}$ inside $[n/8, 7n/8] \pmod n$ (covering `[1, \lfloor n/2 \rfloor]` via an exact 10-interval `omega` partition, while $8 \mid n$ admits $r = n/8$).
   - **2-Adic $8p$ Obstruction Laws & Negation Symmetry:** Proves `shift_4p_impossible_of_exists_even`, `shift_cp_impossible_of_div8`, `shift_8r_iff_mod_p`, `isLonelyMod_neg_symm`, `isLonelyMod_half_window`, and `consecutive_witness_universal` ($\forall k \ge 1$).
   - **15 Kernel-Verified Ground Theorems (no axioms):** Explicit modulo-$8p$ counterexamples failing all $8p$ shifts yet rescued rationally at $p \in \{11, 13, 17, 19, 23, 29\}$, Rosenfeld coprime-sieved tuples, $k=18$ `List.range' 1 18` (`q=19`), and $p \in \{47..163\}$ obstructions.

2. **Exact-$\mathbb{Z}/\mathbb{Q}$ 8p-Bitmask CRT Census (`certificates/C01..C16`, `MANIFEST.json`):**
   - **Mod-$p$ $s = 8r$ Blocking Census (`C03`):** Minimal blocking sets of size $\le 6$ grow from `1` ($p=11, 13$), `12` ($p=17$), `18` ($p=19$), `27` ($p=23$), `180` ($p=29$), `112` ($p=31$), to `625` ($p=37$).
   - **Sharp $p = 19 \to 23 \to 29$ Transition (`C05–C10`):** Across all `1,165,136` admissible 2-adic vectors ($1 \le \#\text{even} \le 5$, $\exists i, 8 \mid y_i$), $\{1..7\}$-like blockers exhibit `648` ($p=11$), `192` ($p=13$), `628` ($p=17$), and `32` ($p=19$) failures before collapsing to **`0` failures** on $\{1..7\}$ for $p \ge 23$. Complete sweep of all `27` mod-$23$ minimal blockers (`31,458,672` configs) reveals `23/27` zero-fail blockers and `20` rare failures confined to `4` sparse blockers (`8` max per blocker); at `p=29`, sparse `[1, 4, 6, 7, 9, 10, 13]` still exhibits `4` failures (`[4,0,1,5,5,1,6]`).
   - **Rational Rescues (`C11`):** Every mod-$8p$ failure at $p \in \{11,13,17,19,23,29\}$ holds unconditionally as a genuine velocity tuple via tiny rational denominators $q \in \{11, 13, 14, 16\}$.
   - **All 15 Open LTS Frontier Primes Verified Zero-Fail on $\{1..7\}$ (`C12`):** Across $p \in \{47, 61, 73, 79, 89, 97, 101, 103, 107, 109, 113, 137, 151, 157, 163\}$ (`17,477,040` configs), `0` failures occur and $\max s^* < 4p$ everywhere.

## Verification

- **Lean 4.36.0 (`ovh-compute`):** `cd lean && lake build && lake env lean AuditAxioms.lean` -> `Build completed successfully (4 jobs)`, `0 Classical.choice`, `0 sorry`.
- **Adversarial Suite (`ovh-compute`):** `pytest -v tests/test_adversarial.py` -> **65/65 passed** (`0.18s`), AST-pure zero-float / zero-div verified.
- **Monograph & Figures:** 3 300-DPI inspected figures in `figures/` and `paper/main.pdf` compiled cleanly with double `pdflatex` (`0` warnings/errors).
