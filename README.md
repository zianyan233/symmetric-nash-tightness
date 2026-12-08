# Exact Tightness of the Repair-LP Template for Symmetric Approximate Nash Equilibria

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24934658.svg)](https://doi.org/10.5281/zenodo.24934658)

**Yuanhongde Wang** · December 7, 2026 · cs.GT / cs.DS · [ORCID 0009-0002-0915-1481](https://orcid.org/0009-0002-0915-1481)

[Read the preprint](paper/main.pdf) · [End-to-end Lean 4 audit](lean/END_TO_END_AUDIT.md) · [Lean 4 proof](lean/EndToEnd.lean) · [LaTeX source](paper/main.tex) · [Build status](BUILD_STATUS.txt)

> **End-to-End Lean 4.33.1 + Mathlib Verification:** [EndToEnd.lean](lean/EndToEnd.lean) (`1,767` lines, `111` axiom-checked theorems) formalizes $[0,1]$ symmetric bimatrix games, simplex strategies, $\varepsilon$-Nash regret, and Algorithm 2 prefix/repair-LP semantics, proving **Theorem 1** (exact threshold $T_{K,D}$ for all $K,D \ge 1$, rational $(K+3)$-action defeating game, and $\inf T_{K,D} = 1-1/\sqrt{2}$) and **Lemmas 3–4** with `-DwarningAsError=true`, zero `sorry`, and standard axioms only. Theorem 2, Lemma 5, Corollary 6, Theorem 7, and Proposition 8 remain outside `EndToEnd.lean`; see [END_TO_END_AUDIT.md](lean/END_TO_END_AUDIT.md).

For every finite schedule in Algorithm 2 of Soleymani, Jaillet, and Farina, the smallest guaranteed target is the minimum of the published error fractions over all prefixes, including the initial strategy. Their infimum is **1 − 1/√2**. The lower bound accommodates early stopping and every threshold-feasible repair column. [SJF, arXiv:2610.25524v1](https://arxiv.org/abs/2610.25524v1)

A two-action game attains the finite target at the first return. On the repair branch, for every smaller positive target, a single rational game defeats all prefixes. The high-branch regrets approach the prefix budgets simultaneously. The game lower bound uses the prescribed SJF schedule with weight 1/(D+t+1). The scalar budget calculation also applies to arbitrary mixing weights.

At the limiting target a second game defeats both arbitrary convex reweighting of the generated directions and exhaustive search over supports of any fixed size. The explicit five-support example has 449,847,232 actions described by block formulas. At the exact irrational target its hull regret exceeds 0.29447 and its sparse regret exceeds 0.31449. Whether adaptive directions in later LPs can improve the guarantee remains open.

Separately, the minimum regret on at most five actions in the 331-action Paley tournament is **3/5** for both ordinary and well-supported symmetric equilibrium. Uniform play on actions 0, 1, 2, 3, and 5 attains both minima.

## Reproduce the certificates

Run from the repository root with Bash. Python 3.10 or later suffices. The verifier uses the standard library and exact arithmetic.

```bash
set -o pipefail
OPENBLAS_NUM_THREADS=1 python3 -B scripts/verify.py | diff -u scripts/results.txt -
```

A successful comparison exits zero with empty output. The verifier checks the two LP branches, arbitrary-weight budget identities, labelled copy averages and bounds, full-simplex descent, support contraction, and common dominators. The endpoint check encloses the target between consecutive rationals with denominator 10¹². The transcript retains the numerical certificates of the December 7 probe. [Verifier](scripts/verify.py) · [Expected output](scripts/results.txt)

## Check the Lean proofs

The checked environment uses Lean 4.33.1 and Mathlib v4.33.1 (commit `0df444a360eaa60ab8c11dca51a86af692955474`). The file imports Mathlib. Invoke Lean from the repository root, using the existing compiled dependency environment. An independently provisioned Mathlib project at the same revision can also supply the Lake environment.

```bash
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean -DwarningAsError=true lean/EndToEnd.lean
PATH="$HOME/.elan/bin:$PATH" lake --dir "$HOME/open-math-agents/.oma/formal-conjectures" env lean lean/SymmetricNashTightness.lean
```

The 18 theorem reports audit the barrier, constrained quadratic minimum, leading-degree ratio, budget update, finite-prefix tests and strict inequalities, self-payoff recurrence, perturbation bounds, and five-support arithmetic. The exhaustive tournament check is in Python. [Lean source](lean/SymmetricNashTightness.lean) · [Verification log](lean/verification.log)

## Build the paper

```bash
cd paper
pdflatex -halt-on-error main.tex && bibtex main && pdflatex -halt-on-error main.tex && pdflatex -halt-on-error main.tex
```

The PDF ships with the matching BibTeX bibliography and LaTeX reference and bookmark files so that the first pass of this command resolves citations and forward references from a fresh checkout. BibTeX regenerates the bibliography from [references.bib](paper/references.bib).

## Citation and licenses

The preferred citation and deposit metadata describe the December 2026 preprint (Zenodo DOI: [`10.5281/zenodo.24934658`](https://doi.org/10.5281/zenodo.24934658)). [CITATION.cff](CITATION.cff) · [Zenodo metadata](.zenodo.json)

© 2026 Yuanhongde Wang. The paper and its sources in `paper/` are licensed under CC BY 4.0. The verification code and remaining repository materials are licensed under MIT. [Paper license](paper/LICENSE) · [MIT license](LICENSE)
