# arxiv-2612-03131

Lean 4 and Mathlib formalization resolving Question 6.1 of Om Shah (*The Ramsey number of a hexagon with k pendant edges at one vertex is 2k+5 for even k >= 4*, [arXiv:2612.03131](https://arxiv.org/abs/2612.03131), December 2, 2026) in the affirmative and establishing the complete parity dichotomy above `n / 2` for Conjecture 4.2 of Richard M. Low and Ardak Kapbasov (*Australasian Journal of Combinatorics* 94 (2026), no. 1, 221-234).

## Summary

For integers `n >= 3` and `k >= 1`, let `C_n^k` (`pendantCycle n k`) be the unicyclic graph of order `n + k` obtained from the `n`-cycle by attaching `k` pendant edges at a single vertex, let `B_{k, n}` (`broomGraph k n`) be its spanning broom tree, let `K_{1, d}` (`starGraph d`) be the star with `d` leaves, and let `R(H)` (`diagonalRamsey H`) be the two-color diagonal graph Ramsey number.

- **Exact diagonal Ramsey numbers and Question 6.1** (`pendantCycle_isRamseyUpper`, `pendantCycle_ramsey_eq`, `broomGraph_ramsey_eq`, `pendantCycle_ramsey_eq_broomGraph_ramsey`, `arxiv_2612_03131_question`): for every even `n >= 6` and every `k >= n / 2 + 1`, `R(C_n^k) = R(B_{k, n}) = 2k + n - 1` (proved without computer search or assuming external broom or bipartite-cycle Ramsey theorems). In particular, `R(C_n^k) = 2k + n - 1` for every even `n >= 8` and every `k >= n / 2` with `k + n / 2` odd.
- **Complete parity dichotomy for Conjecture 4.2 of Low and Kapbasov above `n / 2`** (`starGraph_ramsey_eq`, `low_kapbasov_conjecture_refuted_of_odd`, `low_kapbasov_conjecture_even`): for every even `n >= 6`, `R(C_n^k) + 1 = R(K_{1, k + n/2}) = 2k + n` whenever `k >= n / 2` and `k + n / 2` is odd, whereas `R(C_n^k) = R(K_{1, k + n/2}) = 2k + n - 1` whenever `k >= n / 2 + 1` and `k + n / 2` is even.
- **Three general-`m` extremal pillars and sharpness** (`pendantCycle_balanced_anchored`, `bipartite_leftPath_or_evenCycle`, `bipartite_leftPath_or_evenCycle_sharp_balanced`, `bipartite_leftPath_or_evenCycle_sharp_right`, `halfDensity_incidence_hamiltonPath`, `halfDensity_incidence_hamiltonPath_sharp`, `pendantCycle_unbalanced_monochromatic`): balanced every-vertex anchored embedding for `m >= 3` and `k >= m - 1`; sharp asymmetric bipartite path-cycle Ramsey theorem `K_{2m+1, 2m-1} -> (P_{2m-1}^L, C_{2m})`; sharp half-density incidence Hamilton-path theorem for `1 <= m <= q`; and the unbalanced half-density embedding theorem for `m >= 3` and `k >= m + 1`.
- **Constructive lower bounds and boundary necessity** (`broomGraph_le_pendantCycle`, `broomGraph_ramsey_ge_two_mul_add_sub_one`, `pendantCycle_ramsey_ge_two_mul_add_sub_one`, `pendantCycle_ramsey_ge_three_half_add_sub_one`, `pendantCycle_ramsey_gt_of_lt_half`, `pendantCycle_four_ramsey_ge_of_odd`): `R(C_n^k) >= 3(n / 2) + k - 1 > 2k + n - 1` for even `n >= 4` and `1 <= k < n / 2`, and `R(C_4^k) >= 2k + 4` for odd `k >= 1`.

All 21 exported theorems in `Arxiv261203131.lean` rely only on `Mathlib.Combinatorics.SimpleGraph.DegreeSum`, contain no `sorry`, `decide`, `native_decide`, or custom axioms, and depend only on `propext`, `Classical.choice`, and `Quot.sound`.

## Repository Layout

- `Arxiv261203131.lean` -- self-contained Lean 4 development (12 definitions, 21 exported theorems).
- `Challenge.lean`, `Solution.lean`, `comparator.json` -- statement/solution interface for [`leanprover/comparator`](https://github.com/leanprover/comparator).
- `paper/arxiv_2612_03131.tex`, `paper/arxiv_2612_03131.pdf` -- companion AMS LaTeX paper (25 pages).
- `formalization.yaml` -- [Palomar Registry](https://submit.palomar-registry.org/) `v0.4` metadata.

## Build and Verification

```sh
lake exe cache get
lake build
./scripts/check-lean-sources.py Arxiv261203131.lean Challenge.lean Solution.lean
ruby scripts/validate-formalization.rb formalization.yaml
```

## Authors and License

Authored by Shubham Milind Phal and Gemini (Google DeepMind). Released under the Apache License 2.0 (`LICENSE`).
