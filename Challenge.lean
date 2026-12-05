module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

@[expose] public section

namespace Arxiv261203131

/-- The unicyclic graph `C_n^k` on `n + k` vertices obtained from the `n`-cycle on
`Sum.inl 0, ..., Sum.inl (n - 1)` by attaching `k` pendant leaves
`Sum.inr 0, ..., Sum.inr (k - 1)` to the single cycle vertex `Sum.inl 0`. -/
def pendantCycle (n k : ℕ) : SimpleGraph (Fin n ⊕ Fin k) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl i, Sum.inl j => (i.1 + 1) % n = j.1
    | Sum.inl i, Sum.inr _ => i.1 = 0
    | _, _ => False

/-- The broom tree `B_{k, n}` on `n + k` vertices formed from the `n`-vertex path
`Sum.inl 0, ..., Sum.inl (n - 1)` by attaching `k` pendant leaves
`Sum.inr 0, ..., Sum.inr (k - 1)` at the endpoint `Sum.inl 0`. -/
def broomGraph (k n : ℕ) : SimpleGraph (Fin n ⊕ Fin k) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | Sum.inl i, Sum.inl j => i.1 + 1 = j.1
    | Sum.inl i, Sum.inr _ => i.1 = 0
    | _, _ => False

/-- The star graph `K_{1, d}` on `d + 1` vertices with center `none` and `d` leaves `some i`. -/
def starGraph (d : ℕ) : SimpleGraph (Option (Fin d)) :=
  SimpleGraph.fromRel fun u v =>
    match u, v with
    | none, some _ => True
    | _, _ => False

/-- `G` contains a (not necessarily induced) subgraph copy of `H`. -/
def HasSubgraphCopy {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W ↪ V, ∀ u v : W, H.Adj u v → G.Adj (f u) (f v)

/-- A two-coloring of the edges of `K_N`, represented by `G` (red) and `Gᶜ` (blue), contains a
monochromatic (not necessarily induced) subgraph copy of `H`. -/
def HasMonochromaticCopy {W : Type*} (H : SimpleGraph W) {N : ℕ}
    (G : SimpleGraph (Fin N)) : Prop :=
  (∃ f : W ↪ Fin N, ∀ u v : W, H.Adj u v → G.Adj (f u) (f v)) ∨
    ∃ f : W ↪ Fin N, ∀ u v : W, H.Adj u v → Gᶜ.Adj (f u) (f v)

/-- Every two-coloring of the edges of `K_N` contains a monochromatic copy of `H`. -/
def IsRamseyUpper {W : Type*} (H : SimpleGraph W) (N : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin N), HasMonochromaticCopy H G

/-- The two-color diagonal graph Ramsey number `R(H)`: the least `N : ℕ` such that every
two-coloring of the edges of `K_N` contains a monochromatic copy of `H`. -/
noncomputable def diagonalRamsey {W : Type*} (H : SimpleGraph W) : ℕ :=
  sInf {N : ℕ | IsRamseyUpper H N}

/-- `G` contains a subgraph copy of `pendantCycle n k` whose hub vertex `Sum.inl 0` is mapped to
`v`. -/
def HasAnchoredPendantCycle {V : Type*} (G : SimpleGraph V) (v : V) (n k : ℕ) : Prop :=
  ∃ f : Fin n ⊕ Fin k ↪ V,
    (∀ i : Fin n, i.1 = 0 → f (Sum.inl i) = v) ∧
      ∀ u w : Fin n ⊕ Fin k, (pendantCycle n k).Adj u w → G.Adj (f u) (f w)

/-- `G` contains an alternating path `a_0 - b_0 - a_1 - ... - b_{m-2} - a_{m-1}` of order
`2 * m - 1` with `m` distinct vertices in `L` and `m - 1` distinct vertices in `M`. -/
def HasBipartiteLeftPath {V : Type*} (G : SimpleGraph V) (L M : Finset V) (m : ℕ) : Prop :=
  ∃ (a : Fin m ↪ V) (b : Fin (m - 1) ↪ V),
    (∀ i : Fin m, a i ∈ L) ∧
      (∀ j : Fin (m - 1), b j ∈ M) ∧
        ∀ (i : Fin m) (j : Fin (m - 1)), (i.1 = j.1 ∨ i.1 = j.1 + 1) → G.Adj (a i) (b j)

/-- `G` contains an alternating even cycle `a_0 - b_0 - a_1 - ... - a_{m-1} - b_{m-1} - a_0` of
length `2 * m` with `m` distinct vertices in `L` and `m` distinct vertices in `M`. -/
def HasBipartiteEvenCycle {V : Type*} (G : SimpleGraph V) (L M : Finset V) (m : ℕ) : Prop :=
  ∃ (a b : Fin m ↪ V),
    (∀ i : Fin m, a i ∈ L) ∧
      (∀ j : Fin m, b j ∈ M) ∧
        ∀ i j : Fin m, (j.1 = i.1 ∨ (j.1 + 1) % m = i.1) → G.Adj (a i) (b j)

/-- Two elements of `U` are adjacent in the overlap graph of a set family `S : U → Finset D` when
they are distinct and their assigned sets intersect nontrivially. -/
def overlapGraph {U D : Type*} [DecidableEq D] (S : U → Finset D) : SimpleGraph U :=
  SimpleGraph.fromRel fun u w => (S u ∩ S w).Nonempty

/-- A family `S : U → Finset D` has an alternating incidence Hamilton path through a finite set
`U` of size `m` when all `m` elements of `U` can be ordered `u_0, ..., u_{m-1}` with `m - 1`
pairwise distinct connectors `d_j ∈ S (u_j) ∩ S (u_{j+1})`. -/
def HasIncidenceHamiltonPath {U D : Type*} (A : Finset U) (S : U → Finset D) (m : ℕ) : Prop :=
  ∃ (u : Fin m ↪ U) (d : Fin (m - 1) ↪ D),
    (∀ i : Fin m, u i ∈ A) ∧
      (∀ x ∈ A, ∃ i : Fin m, u i = x) ∧
        ∀ (i : Fin m) (j : Fin (m - 1)), (i.1 = j.1 ∨ i.1 = j.1 + 1) → d j ∈ S (u i)

/-- The broom `B_{k, n}` is a spanning subgraph of the pendant cycle `C_n^k` whenever `n ≥ 2`. -/
theorem broomGraph_le_pendantCycle {n k : ℕ} (hn : 2 ≤ n) :
    broomGraph k n ≤ pendantCycle n k := by
  sorry

/-- Universal balanced two-clique lower bound for brooms:
`R(B_{k, n}) ≥ 2 * k + n - 1` for every even `n ≥ 4` and every `k ≥ 1`. -/
theorem broomGraph_ramsey_ge_two_mul_add_sub_one {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) :
    2 * k + n - 1 ≤ diagonalRamsey (broomGraph k n) := by
  sorry

/-- Universal balanced two-clique lower bound for pendant even cycles:
`R(C_n^k) ≥ 2 * k + n - 1` for every even `n ≥ 4` and every `k ≥ 1`. -/
theorem pendantCycle_ramsey_ge_two_mul_add_sub_one {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) :
    2 * k + n - 1 ≤ diagonalRamsey (pendantCycle n k) := by
  sorry

/-- Universal asymmetric two-clique lower bound for brooms and pendant even cycles:
`R(C_n^k) ≥ R(B_{k, n}) ≥ 3 * (n / 2) + k - 1` for every even `n ≥ 4` and every `k ≥ 1`. -/
theorem pendantCycle_ramsey_ge_three_half_add_sub_one {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) :
    3 * (n / 2) + k - 1 ≤ diagonalRamsey (pendantCycle n k) := by
  sorry

/-- Strict necessity of the threshold `k ≥ n / 2`: for every even `n ≥ 4` and `1 ≤ k < n / 2`,
`R(C_n^k) > 2 * k + n - 1`. -/
theorem pendantCycle_ramsey_gt_of_lt_half {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) (hlt : k < n / 2) :
    2 * k + n - 1 < diagonalRamsey (pendantCycle n k) := by
  sorry

/-- Strict necessity of `n ≥ 6` in Question 6.1: for `n = 4` and every odd `k ≥ 1` (so `k + n / 2`
is odd), `R(C_4^k) ≥ 2 * k + 4 > 2 * k + 4 - 1`. -/
theorem pendantCycle_four_ramsey_ge_of_odd {k : ℕ} (hodd : Odd k) :
    2 * k + 4 ≤ diagonalRamsey (pendantCycle 4 k) := by
  sorry

/-- Harary's star Ramsey formula (1972): for every `d ≥ 1`,
`R(K_{1, d}) = 2 * d - 1` if `d` is even and `R(K_{1, d}) = 2 * d` if `d` is odd. -/
theorem starGraph_ramsey_eq {d : ℕ} (hd : 1 ≤ d) :
    diagonalRamsey (starGraph d) = if Even d then 2 * d - 1 else 2 * d := by
  sorry

/-- **Balanced Every-Vertex Theorem (Pillar 1)**: for every `m ≥ 3` and `k ≥ m - 1`, in every
`(k + m - 1)`-regular simple graph `G` on `2 * (k + m - 1) + 1` vertices, every vertex `v` is the
pendant hub of a monochromatic copy of `C_{2m}^k` (either in `G` or in `Gᶜ`). -/
theorem pendantCycle_balanced_anchored {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m k : ℕ}
    (hm : 3 ≤ m) (hk : m - 1 ≤ k) (hcard : Fintype.card V = 2 * (k + m - 1) + 1)
    (hreg : ∀ x : V, G.degree x = k + m - 1) (v : V) :
    HasAnchoredPendantCycle G v (2 * m) k ∨ HasAnchoredPendantCycle Gᶜ v (2 * m) k := by
  sorry

/-- **Asymmetric Bipartite Path-Cycle Ramsey Theorem (Pillar 2)**: for every `m ≥ 3`, every simple
graph `G` on `V`, and every pair of disjoint subsets `L, M ⊆ V` with `2 * m + 1 ≤ L.card` and
`2 * m - 1 ≤ M.card`, either `G` contains an `L`-ended alternating path of order `2 * m - 1` or
`Gᶜ` contains an alternating even cycle of length `2 * m` across `(L, M)`. -/
theorem bipartite_leftPath_or_evenCycle {V : Type*} (G : SimpleGraph V)
    {L M : Finset V} {m : ℕ} (hm : 3 ≤ m) (hdisj : Disjoint L M)
    (hLc : 2 * m + 1 ≤ L.card) (hMc : 2 * m - 1 ≤ M.card) :
    HasBipartiteLeftPath G L M m ∨ HasBipartiteEvenCycle Gᶜ L M m := by
  sorry

/-- Sharpness of `bipartite_leftPath_or_evenCycle` on `K_{2m-1, 2m-2}`: for every `m ≥ 3`, there is
a two-coloring of `K_{2m-1, 2m-2}` containing neither a red left-ended `P_{2m-1}` nor a blue
`C_{2m}`. -/
theorem bipartite_leftPath_or_evenCycle_sharp_balanced (m : ℕ) (hm : 3 ≤ m) :
    ∃ (G : SimpleGraph (Fin (2 * m - 1) ⊕ Fin (2 * m - 2))),
      ¬ HasBipartiteLeftPath G
          (Finset.univ.map Function.Embedding.inl)
          (Finset.univ.map Function.Embedding.inr) m ∧
        ¬ HasBipartiteEvenCycle Gᶜ
          (Finset.univ.map Function.Embedding.inl)
          (Finset.univ.map Function.Embedding.inr) m := by
  sorry

/-- Sharpness of the smaller side in `bipartite_leftPath_or_evenCycle`: for every `m ≥ 3` and every
left-part size `N`, there is a two-coloring of `K_{N, 2m-3}` containing neither a red left-ended
`P_{2m-1}` nor a blue `C_{2m}` (so the right threshold cannot drop below `2 * m - 2`). -/
theorem bipartite_leftPath_or_evenCycle_sharp_right (m N : ℕ) (hm : 3 ≤ m) :
    ∃ (G : SimpleGraph (Fin N ⊕ Fin (2 * m - 3))),
      ¬ HasBipartiteLeftPath G
          (Finset.univ.map Function.Embedding.inl)
          (Finset.univ.map Function.Embedding.inr) m ∧
        ¬ HasBipartiteEvenCycle Gᶜ
          (Finset.univ.map Function.Embedding.inl)
          (Finset.univ.map Function.Embedding.inr) m := by
  sorry

/-- **Half-Density Incidence Hamilton-Path Theorem**: if `A` has `m ≥ 1` elements, `B` has at most
`2 * q` elements with `q ≥ m`, every `u ∈ A` is assigned a subset `S u ⊆ B` of size at least `q`,
and the overlap graph `overlapGraph S` is connected on `A`, then `(A, S)` has an alternating
incidence Hamilton path traversing all `m` elements of `A` via `m - 1` distinct connectors in `B`.
-/
theorem halfDensity_incidence_hamiltonPath {U D : Type*} [DecidableEq D]
    (A : Finset U) (B : Finset D) (S : U → Finset D) {m q : ℕ}
    (hm : 1 ≤ m) (hq : m ≤ q) (hA : A.card = m) (hB : B.card ≤ 2 * q)
    (hsub : ∀ u ∈ A, S u ⊆ B) (hdeg : ∀ u ∈ A, q ≤ (S u).card)
    (hconn : ∀ u ∈ A, ∀ w ∈ A,
      Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ (overlapGraph S).Adj x y) u w) :
    HasIncidenceHamiltonPath A S m := by
  sorry

/-- Sharpness of the threshold `q ≥ m` in `halfDensity_incidence_hamiltonPath`: for every `m ≥ 4`,
at `q = m - 1` there is a family `S : Fin m → Finset (Fin (2 * (m - 1)))` of `(m - 1)`-element
subsets whose overlap graph is a complete graph, yet `(univ, S)` has no incidence Hamilton path.
-/
theorem halfDensity_incidence_hamiltonPath_sharp (m : ℕ) (hm : 4 ≤ m) :
    ∃ S : Fin m → Finset (Fin (2 * (m - 1))),
      (∀ u : Fin m, m - 1 ≤ (S u).card) ∧
        (∀ u w : Fin m, u ≠ w → (overlapGraph S).Adj u w) ∧
          ¬ HasIncidenceHamiltonPath Finset.univ S m := by
  sorry

/-- **Pillar 3 — Unbalanced Half-Density Theorem**: for every `m ≥ 3` and every `k ≥ m + 1`, in
every two-coloring `(G, Gᶜ)` of the complete graph on `2 * k + 2 * m - 1` vertices containing a
vertex `v` with `k + m ≤ G.degree v`, there is a monochromatic subgraph copy of `C_{2m}^k`. -/
theorem pendantCycle_unbalanced_monochromatic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m k : ℕ}
    (hm : 3 ≤ m) (hk : m + 1 ≤ k) (hcard : Fintype.card V = 2 * k + 2 * m - 1)
    (hdeg : ∃ v : V, k + m ≤ G.degree v) :
    HasSubgraphCopy (pendantCycle (2 * m) k) G ∨ HasSubgraphCopy (pendantCycle (2 * m) k) Gᶜ := by
  sorry

/-- **Main Ramsey Upper Bound**: for every even `n ≥ 6` and every `k ≥ n / 2 + 1`, every
two-coloring of the edges of `K_{2k + n - 1}` contains a monochromatic copy of `C_n^k`. -/
theorem pendantCycle_isRamseyUpper {n k : ℕ} (hn : 6 ≤ n) (heven : Even n) (hk : n / 2 + 1 ≤ k) :
    IsRamseyUpper (pendantCycle n k) (2 * k + n - 1) := by
  sorry

/-- **Exact Diagonal Ramsey Number of `C_n^k`**: for every even `n ≥ 6` and every `k ≥ n / 2 + 1`
(regardless of the parity of `k + n / 2`), `R(C_n^k) = 2 * k + n - 1`. -/
theorem pendantCycle_ramsey_eq {n k : ℕ} (hn : 6 ≤ n) (heven : Even n) (hk : n / 2 + 1 ≤ k) :
    diagonalRamsey (pendantCycle n k) = 2 * k + n - 1 := by
  sorry

/-- **Exact Diagonal Ramsey Number of the Broom `B_{k, n}`**: for every even `n ≥ 6` and every
`k ≥ n / 2 + 1`, `R(B_{k, n}) = 2 * k + n - 1`. -/
theorem broomGraph_ramsey_eq {n k : ℕ} (hn : 6 ≤ n) (heven : Even n) (hk : n / 2 + 1 ≤ k) :
    diagonalRamsey (broomGraph k n) = 2 * k + n - 1 := by
  sorry

/-- **Broom-Closure Invariance**: for every even `n ≥ 6` and every `k ≥ n / 2 + 1`, closing the
broom `B_{k, n}` into the unicyclic graph `C_n^k` leaves the two-color diagonal Ramsey number
unchanged: `R(C_n^k) = R(B_{k, n})`. -/
theorem pendantCycle_ramsey_eq_broomGraph_ramsey {n k : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hk : n / 2 + 1 ≤ k) :
    diagonalRamsey (pendantCycle n k) = diagonalRamsey (broomGraph k n) := by
  sorry

/-- **Refutation of the Odd-Parity Half of Conjecture 4.2 of Low and Kapbasov (2026)**: for every
even `n ≥ 6` and every `k ≥ n / 2` such that `k + n / 2` is odd, `R(C_n^k)` falls strictly below
the star Ramsey number `R(K_{1, k + n / 2}) = 2 * k + n` by exactly `1`:
`R(C_n^k) + 1 = R(K_{1, k + n / 2})`. -/
theorem low_kapbasov_conjecture_refuted_of_odd {n k : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hk : n / 2 ≤ k) (hodd : Odd (k + n / 2)) :
    diagonalRamsey (pendantCycle n k) + 1 = diagonalRamsey (starGraph (k + n / 2)) := by
  sorry

/-- **Resolution of the Even-Parity Half of Conjecture 4.2 of Low and Kapbasov (2026)** for all
`k ≥ n / 2 + 1`: for every even `n ≥ 6` and every `k ≥ n / 2 + 1` with `k + n / 2` even,
`R(C_n^k) = R(K_{1, k + n / 2}) = 2 * k + n - 1`. -/
theorem low_kapbasov_conjecture_even {n k : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hk : n / 2 + 1 ≤ k) (hevenSum : Even (k + n / 2)) :
    diagonalRamsey (pendantCycle n k) = diagonalRamsey (starGraph (k + n / 2)) := by
  sorry

/-- **Affirmative Resolution of Question 6.1 of Shah (arXiv:2612.03131)**: for every even `n ≥ 8`
and every `k ≥ n / 2` with `k + n / 2` odd, `R(C_n^k) = 2 * k + n - 1`. -/
theorem arxiv_2612_03131_question :
    ∀ n k : ℕ, 8 ≤ n → Even n → n / 2 ≤ k → Odd (k + n / 2) →
      diagonalRamsey (pendantCycle n k) = 2 * k + n - 1 := by
  sorry

end Arxiv261203131

end
