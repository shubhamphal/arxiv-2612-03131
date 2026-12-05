module

public import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Diagonal Ramsey Numbers of Even Cycles with Pendant Edges at One Vertex

We resolve Question 6.1 of Om Shah, arXiv:2612.03131 (2026), and settle both parity cases of
Conjecture 4.2 of Richard M. Low and Ardak Kapbasov, Australas. J. Combin. 94 (2026), no. 1,
221--234 throughout `k >= n / 2 + 1`: for `pendantCycle n k` and its spanning broom
`broomGraph k n`, every even `n >= 6` and every `k >= n / 2 + 1` satisfy
`diagonalRamsey (pendantCycle n k) = diagonalRamsey (broomGraph k n) = 2 * k + n - 1`, answering
Question 6.1 affirmatively for all even `n >= 8` and `k >= n / 2` with `k + n / 2` odd and proving
`diagonalRamsey (pendantCycle n k) + 1 = diagonalRamsey (starGraph (k + n / 2))` for all even
`n >= 6` and `k >= n / 2` with `k + n / 2` odd.
-/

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

private lemma djSub {α : Type*} {s₁ s₂ t₁ t₂ : Finset α}
    (h₁ : s₁ ⊆ t₁) (h₂ : s₂ ⊆ t₂) (hd : Disjoint t₁ t₂) : Disjoint s₁ s₂ :=
  Finset.disjoint_left.mpr fun _ a b => Finset.disjoint_left.mp hd (h₁ a) (h₂ b)

private lemma getCons {α : Type*} (x : α) (xs : List α) (i k : ℕ)
    (hi : i < (x :: xs).length) (h : i = k + 1) :
    (x :: xs)[i]'hi = xs[k]'(by simp at hi; omega) := by subst h; rfl

/-- The broom `B_{k, n}` is a spanning subgraph of the pendant cycle `C_n^k` whenever `n ≥ 2`. -/
theorem broomGraph_le_pendantCycle {n k : ℕ} (hn : 2 ≤ n) :
    broomGraph k n ≤ pendantCycle n k := by
  intro u v h
  simp only [broomGraph, pendantCycle, SimpleGraph.fromRel_adj] at h ⊢
  refine ⟨h.1, ?_⟩
  have step : ∀ i j : Fin n, i.1 + 1 = j.1 → (i.1 + 1) % n = j.1 := fun i j e => by
    rw [e, Nat.mod_eq_of_lt j.2]
  have _ := hn; rcases u with i | l <;> rcases v with j | l'
  · exact h.2.imp (step i j) (step j i)
  · exact h.2
  · exact h.2
  · exact h.2

private lemma hasMonochromaticCopy_iff {W : Type*} (H : SimpleGraph W) {N : ℕ}
    (G : SimpleGraph (Fin N)) :
    HasMonochromaticCopy H G ↔ HasSubgraphCopy H G ∨ HasSubgraphCopy H Gᶜ :=
  Iff.rfl

private lemma hasMonochromaticCopy_mono_graph {W : Type*} {H₁ H₂ : SimpleGraph W}
    (hle : H₁ ≤ H₂) {N : ℕ} {G : SimpleGraph (Fin N)} (h : HasMonochromaticCopy H₂ G) :
    HasMonochromaticCopy H₁ G :=
  h.imp (fun ⟨f, hf⟩ => ⟨f, fun u v huv => hf u v (hle huv)⟩)
    fun ⟨f, hf⟩ => ⟨f, fun u v huv => hf u v (hle huv)⟩

private lemma isRamseyUpper_mono_graph {W : Type*} {H₁ H₂ : SimpleGraph W}
    (hle : H₁ ≤ H₂) {N : ℕ} (h : IsRamseyUpper H₂ N) : IsRamseyUpper H₁ N :=
  fun G => hasMonochromaticCopy_mono_graph hle (h G)

private lemma isRamseyUpper_mono_order {W : Type*} {H : SimpleGraph W} {M N : ℕ}
    (hMN : M ≤ N) (h : IsRamseyUpper H M) : IsRamseyUpper H N := by
  intro G; let emb : Fin M ↪ Fin N := Fin.castLEEmb hMN
  rcases h (G.comap emb) with ⟨f, hf⟩ | ⟨f, hf⟩
  · exact .inl ⟨f.trans emb, fun u v huv => hf u v huv⟩
  · refine .inr ⟨f.trans emb, fun u v huv => ?_⟩
    have hc := hf u v huv; rw [SimpleGraph.compl_adj] at hc ⊢
    exact ⟨emb.injective.ne hc.1, hc.2⟩

private lemma diagonalRamsey_ge_of_witness {W : Type*} {H : SimpleGraph W} {N : ℕ}
    (hne : ∃ M, IsRamseyUpper H M)
    (hw : ∃ G : SimpleGraph (Fin N), ¬ HasMonochromaticCopy H G) :
    N + 1 ≤ diagonalRamsey H := by
  refine le_csInf hne fun M hM => ?_
  by_contra hlt
  obtain ⟨G, hG⟩ := hw; exact hG (isRamseyUpper_mono_order (by omega) hM G)

private lemma diagonalRamsey_eq_of_bounds {W : Type*} {H : SimpleGraph W} {N : ℕ}
    (hup : IsRamseyUpper H (N + 1))
    (hlo : ∃ G : SimpleGraph (Fin N), ¬ HasMonochromaticCopy H G) :
    diagonalRamsey H = N + 1 :=
  le_antisymm (Nat.sInf_le hup) (diagonalRamsey_ge_of_witness ⟨N + 1, hup⟩ hlo)

private lemma isRamseyUpper_of_card_eq {W : Type*} {H : SimpleGraph W} {N : ℕ}
    (h : ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = N →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj],
        HasSubgraphCopy H G ∨ HasSubgraphCopy H Gᶜ) :
    IsRamseyUpper H N := by
  intro G
  classical
  exact h (Fin N) (Fintype.card_fin N) G

private lemma hasSubgraphCopy_of_anchored {V : Type*} {G : SimpleGraph V} {v : V} {n k : ℕ}
    (h : HasAnchoredPendantCycle G v n k) : HasSubgraphCopy (pendantCycle n k) G :=
  let ⟨f, _, hf⟩ := h; ⟨f, hf⟩

private lemma clique_ramsey_exists : ∀ a b : ℕ, ∃ N : ℕ,
    ∀ G : SimpleGraph (Fin N),
      (∃ s : Finset (Fin N), s.card = a ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.Adj x y) ∨
        ∃ s : Finset (Fin N), s.card = b ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → Gᶜ.Adj x y
  | 0, _ => ⟨0, fun _ => .inl ⟨∅, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  | _ + 1, 0 => ⟨0, fun _ => .inr ⟨∅, rfl, fun _ h => (Finset.notMem_empty _ h).elim⟩⟩
  | 1, _ + 1 => ⟨1, fun _ => .inl ⟨{0}, rfl, fun _ hx _ hy h =>
      (h ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm)).elim⟩⟩
  | a + 2, b + 1 => by
    obtain ⟨N₁, h₁⟩ := clique_ramsey_exists (a + 1) (b + 1)
    obtain ⟨N₂, h₂⟩ := clique_ramsey_exists (a + 2) b
    refine ⟨N₁ + N₂, fun G => ?_⟩
    classical
    rcases Nat.eq_zero_or_pos (N₁ + N₂) with h0 | hpos
    · have e1 : N₁ = 0 := by omega
      subst e1
      rcases h₁ (G.comap (Fin.castLEEmb (Nat.zero_le _))) with ⟨s, hs, _⟩ | ⟨s, hs, _⟩ <;>
        (rw [Finset.eq_empty_of_isEmpty s, Finset.card_empty] at hs; omega)
    · let v : Fin (N₁ + N₂) := ⟨0, hpos⟩
      let R : Finset (Fin (N₁ + N₂)) := (Finset.univ.erase v).filter (G.Adj v)
      let B : Finset (Fin (N₁ + N₂)) := (Finset.univ.erase v).filter (fun u => ¬ G.Adj v u)
      have hRB : R.card + B.card = N₁ + N₂ - 1 := by
        rw [Finset.card_filter_add_card_filter_not,
          Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_fin]
      by_cases hR : N₁ ≤ R.card
      · obtain ⟨R₀, hR₀sub, hR₀c⟩ := Finset.exists_subset_card_eq hR
        let e : Fin N₁ ≃ R₀ := (Fintype.equivFinOfCardEq (by simp [hR₀c])).symm
        let emb : Fin N₁ ↪ Fin (N₁ + N₂) := e.toEmbedding.trans (Function.Embedding.subtype _)
        rcases h₁ (G.comap emb) with ⟨s, hs, hcl⟩ | ⟨s, hs, hcl⟩
        · have hvs : v ∉ s.map emb := by
            intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hR₀sub (e i).2)).1).1 hi
          refine .inl ⟨insert v (s.map emb), by rw [Finset.card_insert_of_notMem hvs,
            Finset.card_map, hs], fun x hx y hy hxy => ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
            exact (Finset.mem_filter.mp (hR₀sub (e j).2)).2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
            exact G.adj_symm (Finset.mem_filter.mp (hR₀sub (e i).2)).2
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
            exact hcl i hi j hj (fun q => hxy (congrArg emb q))
        · refine .inr ⟨s.map emb, by rw [Finset.card_map, hs], fun x hx y hy hxy => ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
          have hc := hcl i hi j hj (fun q => hxy (congrArg emb q))
          rw [SimpleGraph.compl_adj] at hc ⊢; exact ⟨hxy, hc.2⟩
      · have hB : N₂ ≤ B.card := by omega
        obtain ⟨B₀, hB₀sub, hB₀c⟩ := Finset.exists_subset_card_eq hB
        let e : Fin N₂ ≃ B₀ := (Fintype.equivFinOfCardEq (by simp [hB₀c])).symm
        let emb : Fin N₂ ↪ Fin (N₁ + N₂) := e.toEmbedding.trans (Function.Embedding.subtype _)
        rcases h₂ (G.comap emb) with ⟨s, hs, hcl⟩ | ⟨s, hs, hcl⟩
        · refine .inl ⟨s.map emb, by rw [Finset.card_map, hs], fun x hx y hy hxy => ?_⟩
          obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
          exact hcl i hi j hj (fun q => hxy (congrArg emb q))
        · have hvs : v ∉ s.map emb := by
            intro hm; obtain ⟨i, _, hi⟩ := Finset.mem_map.mp hm
            exact (Finset.mem_erase.mp (Finset.mem_filter.mp (hB₀sub (e i).2)).1).1 hi
          refine .inr ⟨insert v (s.map emb), by rw [Finset.card_insert_of_notMem hvs,
            Finset.card_map, hs], fun x hx y hy hxy => ?_⟩
          rw [SimpleGraph.compl_adj]; refine ⟨hxy, ?_⟩
          rcases Finset.mem_insert.mp hx with rfl | hx <;>
            rcases Finset.mem_insert.mp hy with rfl | hy
          · exact (hxy rfl).elim
          · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
            exact (Finset.mem_filter.mp (hB₀sub (e j).2)).2
          · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hx
            exact fun hadj => (Finset.mem_filter.mp (hB₀sub (e i).2)).2 (G.adj_symm hadj)
          · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hx
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hy
            exact ((SimpleGraph.compl_adj _ _ _).mp (hcl i hi j hj (fun q => hxy (congrArg emb
              q)))).2

private lemma isRamseyUpper_nonempty {W : Type*} [Finite W] (H : SimpleGraph W) :
    ∃ N : ℕ, IsRamseyUpper H N := by
  cases nonempty_fintype W
  obtain ⟨N, hN⟩ := clique_ramsey_exists (Fintype.card W) (Fintype.card W)
  refine ⟨N, fun G => ?_⟩
  rcases hN G with ⟨s, hs, hcl⟩ | ⟨s, hs, hcl⟩
  · let e : W ≃ s := Fintype.equivOfCardEq (by simp [hs])
    exact .inl ⟨e.toEmbedding.trans (Function.Embedding.subtype _),
      fun u v huv => hcl (e u) (e u).2 (e v) (e v).2 (by simpa using H.ne_of_adj huv)⟩
  · let e : W ≃ s := Fintype.equivOfCardEq (by simp [hs])
    exact .inr ⟨e.toEmbedding.trans (Function.Embedding.subtype _),
      fun u v huv => hcl (e u) (e u).2 (e v) (e v).2 (by simpa using H.ne_of_adj huv)⟩

private def twoCliqueGraph (a b : ℕ) : SimpleGraph (Fin (a + b)) :=
  SimpleGraph.fromRel fun x y => (x.1 < a ↔ y.1 < a)

private lemma twoCliqueGraph_adj {a b : ℕ} {x y : Fin (a + b)} :
    (twoCliqueGraph a b).Adj x y ↔ x ≠ y ∧ (x.1 < a ↔ y.1 < a) := by
  simp only [twoCliqueGraph, SimpleGraph.fromRel_adj]
  exact and_congr_right fun _ => ⟨fun h => h.elim id Iff.symm, .inl⟩

private lemma twoCliqueGraph_compl_adj {a b : ℕ} {x y : Fin (a + b)} :
    (twoCliqueGraph a b)ᶜ.Adj x y ↔ (x.1 < a ↔ ¬ y.1 < a) := by
  rw [SimpleGraph.compl_adj, twoCliqueGraph_adj]
  constructor
  · rintro ⟨hne, hn⟩
    have := hne; by_cases hx : x.1 < a <;> by_cases hy : y.1 < a <;> simp_all
  · intro h; refine ⟨fun e => by subst e; exact iff_not_self h, fun ⟨_, _⟩ => ?_⟩
    by_cases hx : x.1 < a <;> by_cases hy : y.1 < a <;> simp_all

private lemma card_fin_lt (a b : ℕ) :
    ((Finset.univ : Finset (Fin (a + b))).filter (fun x => x.1 < a)).card = a := by
  refine Finset.card_bij (fun (i : Fin a) _ => (⟨i.1, by omega⟩ : Fin (a + b)))
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun x hx => ⟨⟨x.1, (Finset.mem_filter.mp hx).2⟩, Finset.mem_univ _, rfl⟩)
    |>.symm.trans (Finset.card_fin a)

private lemma card_fin_ge (a b : ℕ) :
    ((Finset.univ : Finset (Fin (a + b))).filter (fun x => ¬ x.1 < a)).card = b := by
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (a + b))))
    (fun x => x.1 < a)
  rw [card_fin_lt, Finset.card_fin] at this; omega

private lemma broom_inl_adj {k n : ℕ} {i : ℕ} (hi : i + 1 < n) :
    (broomGraph k n).Adj (Sum.inl ⟨i, by omega⟩) (Sum.inl ⟨i + 1, hi⟩) := by
  simp [broomGraph, SimpleGraph.fromRel_adj, Fin.ext_iff]

private lemma broom_inr_adj {k n : ℕ} (hn : 0 < n) (l : Fin k) :
    (broomGraph k n).Adj (Sum.inl ⟨0, hn⟩) (Sum.inr l) := by
  simp [broomGraph, SimpleGraph.fromRel_adj]

private lemma not_broom_red_twoClique {k n a b : ℕ} (hn : 1 ≤ n)
    (ha : a < n + k) (hb : b < n + k) :
    ¬ HasSubgraphCopy (broomGraph k n) (twoCliqueGraph a b) := by
  rintro ⟨f, hf⟩
  let u₀ : Fin n ⊕ Fin k := Sum.inl ⟨0, by omega⟩
  have hpath : ∀ (t : ℕ) (ht : t < n),
      (f (Sum.inl ⟨t, ht⟩)).1 < a ↔ (f u₀).1 < a := by
    intro t; induction t with
    | zero => intro _; exact Iff.rfl
    | succ t ih =>
      intro ht
      exact (twoCliqueGraph_adj.mp (hf _ _ (broom_inl_adj ht))).2.symm.trans (ih (by omega))
  have hall : ∀ w : Fin n ⊕ Fin k, (f w).1 < a ↔ (f u₀).1 < a := by
    rintro (⟨t, ht⟩ | l)
    · exact hpath t ht
    · exact (twoCliqueGraph_adj.mp (hf _ _ (broom_inr_adj (by omega) l))).2.symm
  by_cases h0 : (f u₀).1 < a
  · have hsub : Finset.univ.map f ⊆ Finset.univ.filter (fun x => x.1 < a) := by
      intro x hx; obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hall w).mpr h0⟩
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      card_fin_lt] at hc
    omega
  · have hsub : Finset.univ.map f ⊆ Finset.univ.filter (fun x => ¬ x.1 < a) := by
      intro x hx; obtain ⟨w, _, rfl⟩ := Finset.mem_map.mp hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g => h0 ((hall w).mp g)⟩
    have hc := Finset.card_le_card hsub
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_sum, Fintype.card_fin,
      card_fin_ge] at hc
    omega

private lemma broom_blue_parity {k n a b : ℕ} (hn : 1 ≤ n)
    {f : Fin n ⊕ Fin k ↪ Fin (a + b)}
    (hf : ∀ u v, (broomGraph k n).Adj u v → (twoCliqueGraph a b)ᶜ.Adj (f u) (f v)) :
    ∀ (t : ℕ) (ht : t < n),
      ((f (Sum.inl ⟨t, ht⟩)).1 < a) ↔ (Even t ↔ (f (Sum.inl ⟨0, by omega⟩)).1 < a) := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro ht; have hstep := twoCliqueGraph_compl_adj.mp (hf _ _ (broom_inl_adj ht))
    rw [ih (by omega)] at hstep; rw [Nat.even_add_one]
    revert hstep
    by_cases h0' : (f (Sum.inl ⟨0, by omega⟩)).1 < a <;>
      by_cases he : Even t <;>
      by_cases h1 : (f (Sum.inl ⟨t + 1, ht⟩)).1 < a <;>
      simp only [h0', he, h1, not_true_eq_false, not_false_eq_true, iff_true, iff_false, imp_self]

private lemma not_broom_twoClique_balanced {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ¬ HasMonochromaticCopy (broomGraph k (2 * m))
      (twoCliqueGraph (k + m - 1) (k + m - 1)) := by
  rintro (hred | ⟨f, hf⟩)
  · exact not_broom_red_twoClique (by omega) (by omega) (by omega) hred
  · have hpar := broom_blue_parity (n := 2 * m) (by omega) hf
    let u₀ : Fin (2 * m) ⊕ Fin k := Sum.inl ⟨0, by omega⟩
    let oddSet : Finset (Fin (2 * m) ⊕ Fin k) :=
      (Finset.univ : Finset (Fin m)).map
        ⟨fun j => Sum.inl ⟨2 * j.1 + 1, by omega⟩,
          fun _ _ h => Fin.ext (by have := Fin.mk.inj (Sum.inl.inj h); omega)⟩ ∪
      (Finset.univ : Finset (Fin k)).map (Function.Embedding.inr)
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin m)).map
          ⟨fun j => (Sum.inl ⟨2 * j.1 + 1, by omega⟩ : Fin (2 * m) ⊕ Fin k),
            fun _ _ h => Fin.ext (by have := Fin.mk.inj (Sum.inl.inj h); omega)⟩)
        ((Finset.univ : Finset (Fin k)).map Function.Embedding.inr) := by
      rw [Finset.disjoint_left]; intro x hx hy
      obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨_, _, h⟩ := Finset.mem_map.mp hy; cases h
    have hcard : oddSet.card = m + k := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
        Finset.card_fin, Finset.card_fin]
    have hopp : ∀ w ∈ oddSet, (f w).1 < k + m - 1 ↔ ¬ (f u₀).1 < k + m - 1 := by
      intro w hw; rcases Finset.mem_union.mp hw with hw | hw
      · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hw
        have hnot : ¬ Even (2 * j.1 + 1) := Nat.not_even_bit1 j.1
        have hp := hpar (2 * j.1 + 1) (by omega)
        simp only [hnot, false_iff] at hp; exact hp
      · obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hw
        exact (twoCliqueGraph_compl_adj.mp ((twoCliqueGraph _ _)ᶜ.adj_symm (hf _ _
          (broom_inr_adj (by omega) l))))
    by_cases h0 : (f u₀).1 < k + m - 1
    · have hsub : oddSet.map f ⊆ Finset.univ.filter (fun x => ¬ x.1 < k + m - 1) := by
        intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun g => ((hopp w hw).mp g) h0⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_map, hcard, card_fin_ge] at hc; omega
    · have hsub : oddSet.map f ⊆ Finset.univ.filter (fun x => x.1 < k + m - 1) := by
        intro x hx; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hopp w hw).mpr h0⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_map, hcard, card_fin_lt] at hc; omega

private lemma not_broom_twoClique_unbalanced {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    ¬ HasMonochromaticCopy (broomGraph k (2 * m))
      (twoCliqueGraph (2 * m + k - 1) (m - 1)) := by
  rintro (hred | ⟨f, hf⟩)
  · exact not_broom_red_twoClique (by omega) (by omega) (by omega) hred
  · have hpar := broom_blue_parity (n := 2 * m) (by omega) hf
    by_cases h0 : (f (Sum.inl ⟨0, by omega⟩)).1 < 2 * m + k - 1
    · let S : Finset (Fin ((2 * m + k - 1) + (m - 1))) :=
        (Finset.univ : Finset (Fin m)).map
          ⟨fun j => f (Sum.inl ⟨2 * j.1 + 1, by omega⟩), fun _ _ h =>
            Fin.ext (by have := Fin.mk.inj (Sum.inl.inj (f.injective h)); omega)⟩
      have hsub : S ⊆ Finset.univ.filter (fun x => ¬ x.1 < 2 * m + k - 1) := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        have hnot : ¬ Even (2 * j.1 + 1) := Nat.not_even_bit1 j.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun g => hnot (((hpar (2 * j.1 + 1) (by omega)).mp g).mpr h0)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_fin, card_fin_ge] at hc; omega
    · let S : Finset (Fin ((2 * m + k - 1) + (m - 1))) :=
        (Finset.univ : Finset (Fin m)).map
          ⟨fun j => f (Sum.inl ⟨2 * j.1, by omega⟩), fun _ _ h =>
            Fin.ext (by have := Fin.mk.inj (Sum.inl.inj (f.injective h)); omega)⟩
      have hsub : S ⊆ Finset.univ.filter (fun x => ¬ x.1 < 2 * m + k - 1) := by
        intro x hx; obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx
        have hev : Even (2 * j.1) := ⟨j.1, by omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun g => h0 (((hpar (2 * j.1) (by omega)).mp g).mp hev)⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_map, Finset.card_fin, card_fin_ge] at hc; omega

private lemma witness_cast {W : Type*} {H : SimpleGraph W} {M N : ℕ} (h : M = N)
    {G : SimpleGraph (Fin M)} (hG : ¬ HasMonochromaticCopy H G) :
    ∃ G' : SimpleGraph (Fin N), ¬ HasMonochromaticCopy H G' := by
  subst h; exact ⟨G, hG⟩

/-- Universal balanced two-clique lower bound for brooms:
`R(B_{k, n}) ≥ 2 * k + n - 1` for every even `n ≥ 4` and every `k ≥ 1`. -/
theorem broomGraph_ramsey_ge_two_mul_add_sub_one {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) :
    2 * k + n - 1 ≤ diagonalRamsey (broomGraph k n) := by
  obtain ⟨m, rfl⟩ := heven; have e : m + m = 2 * m := by omega
  rw [e] at hn ⊢
  obtain ⟨G', hG'⟩ := witness_cast (show (k + m - 1) + (k + m - 1) = 2 * k + 2 * m - 2 by omega)
    (not_broom_twoClique_balanced (by omega) hk)
  have hge := diagonalRamsey_ge_of_witness (isRamseyUpper_nonempty _) ⟨G', hG'⟩; omega

/-- Universal balanced two-clique lower bound for pendant even cycles:
`R(C_n^k) ≥ 2 * k + n - 1` for every even `n ≥ 4` and every `k ≥ 1`. -/
theorem pendantCycle_ramsey_ge_two_mul_add_sub_one {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) :
    2 * k + n - 1 ≤ diagonalRamsey (pendantCycle n k) := by
  refine (broomGraph_ramsey_ge_two_mul_add_sub_one hn heven hk).trans ?_
  exact csInf_le_csInf ⟨0, fun _ _ => Nat.zero_le _⟩ (isRamseyUpper_nonempty _)
    fun _ h => isRamseyUpper_mono_graph (broomGraph_le_pendantCycle (by omega)) h

/-- Universal asymmetric two-clique lower bound for brooms and pendant even cycles:
`R(C_n^k) ≥ R(B_{k, n}) ≥ 3 * (n / 2) + k - 1` for every even `n ≥ 4` and every `k ≥ 1`. -/
theorem pendantCycle_ramsey_ge_three_half_add_sub_one {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) :
    3 * (n / 2) + k - 1 ≤ diagonalRamsey (pendantCycle n k) := by
  obtain ⟨m, rfl⟩ := heven; have e : m + m = 2 * m := by omega
  rw [e] at hn ⊢
  obtain ⟨G', hG'⟩ := witness_cast
    (show (2 * m + k - 1) + (m - 1) = 3 * m + k - 2 by omega)
    (fun h => not_broom_twoClique_unbalanced (by omega) hk
      (hasMonochromaticCopy_mono_graph (broomGraph_le_pendantCycle (by omega)) h))
  have hge := diagonalRamsey_ge_of_witness (isRamseyUpper_nonempty _) ⟨G', hG'⟩; omega

/-- Strict necessity of the threshold `k ≥ n / 2`: for every even `n ≥ 4` and `1 ≤ k < n / 2`,
`R(C_n^k) > 2 * k + n - 1`. -/
theorem pendantCycle_ramsey_gt_of_lt_half {n k : ℕ}
    (hn : 4 ≤ n) (heven : Even n) (hk : 1 ≤ k) (hlt : k < n / 2) :
    2 * k + n - 1 < diagonalRamsey (pendantCycle n k) := by
  have hge := pendantCycle_ramsey_ge_three_half_add_sub_one hn heven hk
  obtain ⟨m, rfl⟩ := heven; omega

private def balancedCirculant (s : ℕ) : SimpleGraph (Fin (4 * s + 1)) :=
  let N := 4 * s + 1
  SimpleGraph.fromRel fun x y =>
    1 ≤ (y.1 + N - x.1) % N ∧ (y.1 + N - x.1) % N ≤ s

private lemma balancedCirculant_adj {s : ℕ} {x y : Fin (4 * s + 1)} :
    (balancedCirculant s).Adj x y ↔
      (1 ≤ (y.1 + (4 * s + 1) - x.1) % (4 * s + 1) ∧
          (y.1 + (4 * s + 1) - x.1) % (4 * s + 1) ≤ s) ∨
        (1 ≤ (x.1 + (4 * s + 1) - y.1) % (4 * s + 1) ∧
          (x.1 + (4 * s + 1) - y.1) % (4 * s + 1) ≤ s) := by
  simp only [balancedCirculant, SimpleGraph.fromRel_adj]
  refine ⟨And.right, fun h => ⟨fun e => ?_, h⟩⟩
  subst e
  have hz : (x.1 + (4 * s + 1) - x.1) % (4 * s + 1) = 0 := by
    rw [show x.1 + (4 * s + 1) - x.1 = 4 * s + 1 by omega, Nat.mod_self]
  rcases h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega

private lemma circ_diff_swap {N x y : ℕ} (hx : x < N) (hy : y < N) (hne : x ≠ y) :
    (x + N - y) % N = N - (y + N - x) % N := by
  by_cases hlt : x < y
  · have e1 : (y + N - x) % N = y - x := by
      rw [show y + N - x = (y - x) + 1 * N by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have e2 : (x + N - y) % N = N - (y - x) := by
      rw [show x + N - y = N - (y - x) by omega, Nat.mod_eq_of_lt (by omega)]
    omega
  · have e1 : (x + N - y) % N = x - y := by
      rw [show x + N - y = (x - y) + 1 * N by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have e2 : (y + N - x) % N = N - (x - y) := by
      rw [show y + N - x = N - (x - y) by omega, Nat.mod_eq_of_lt (by omega)]
    omega

private lemma circ_shift_card {N : ℕ} (hN : 0 < N) (x : Fin N) (S : Finset ℕ)
    (hS : ∀ d ∈ S, d < N) :
    ((Finset.univ : Finset (Fin N)).filter (fun y => (y.1 + N - x.1) % N ∈ S)).card = S.card := by
  refine (Finset.card_bij (fun (y : Fin N) _ => (y.1 + N - x.1) % N)
    (fun y hy => (Finset.mem_filter.mp hy).2)
    (fun y₁ _ y₂ _ heq => Fin.ext ?_)
    (fun d hd => ⟨⟨(x.1 + d) % N, Nat.mod_lt _ hN⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩))
  · have h1 : (x.1 + (y₁.1 + N - x.1) % N) % N = y₁.1 := by
      rw [Nat.add_mod_mod, show x.1 + (y₁.1 + N - x.1) = y₁.1 + 1 * N by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y₁.2]
    have h2 : (x.1 + (y₂.1 + N - x.1) % N) % N = y₂.1 := by
      rw [Nat.add_mod_mod, show x.1 + (y₂.1 + N - x.1) = y₂.1 + 1 * N by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt y₂.2]
    rw [← h1, ← h2, heq]
  · have hdN := hS d hd; dsimp only
    suffices ((x.1 + d) % N + N - x.1) % N = d by rwa [this]
    by_cases hlt : x.1 + d < N
    · rw [Nat.mod_eq_of_lt hlt, show x.1 + d + N - x.1 = d + 1 * N by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hdN]
    · have hxN := x.2; have h1 : x.1 + d - N < N := by omega
      have he : (x.1 + d) % N = x.1 + d - N :=
        (congrArg (· % N) (show x.1 + d = x.1 + d - N + N by omega)).trans
          ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt h1))
      rw [he, show x.1 + d - N + N - x.1 = d by omega, Nat.mod_eq_of_lt hdN]
  · have hdN := hS d hd; have hxN := x.2; dsimp only
    by_cases hlt : x.1 + d < N
    · rw [Nat.mod_eq_of_lt hlt, show x.1 + d + N - x.1 = d + N by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hdN]
    · have h1 : x.1 + d - N < N := by omega
      have he : (x.1 + d) % N = x.1 + d - N :=
        (congrArg (· % N) (show x.1 + d = x.1 + d - N + N by omega)).trans
          ((Nat.add_mod_right _ _).trans (Nat.mod_eq_of_lt h1))
      rw [he, show x.1 + d - N + N - x.1 = d by omega, Nat.mod_eq_of_lt hdN]

open Classical in
private lemma balancedCirculant_degrees (s : ℕ) (x : Fin (4 * s + 1)) :
    ((Finset.univ : Finset (Fin (4 * s + 1))).filter ((balancedCirculant s).Adj x)).card =
        2 * s ∧
      ((Finset.univ : Finset (Fin (4 * s + 1))).filter ((balancedCirculant s)ᶜ.Adj x)).card =
        2 * s := by
  let N := 4 * s + 1; let S : Finset ℕ := Finset.Icc 1 s ∪ Finset.Icc (3 * s + 1) (4 * s)
  have hSdisj : Disjoint (Finset.Icc 1 s) (Finset.Icc (3 * s + 1) (4 * s)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hScard : S.card = 2 * s := by
    rw [Finset.card_union_of_disjoint hSdisj, Nat.card_Icc, Nat.card_Icc]; omega
  have heq : (Finset.univ.filter ((balancedCirculant s).Adj x)) =
      Finset.univ.filter (fun y : Fin N => (y.1 + N - x.1) % N ∈ S) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_union,
      Finset.mem_Icc]
    rw [balancedCirculant_adj]; dsimp only [N]
    rcases eq_or_ne x y with rfl | hne
    · have hz : (x.1 + N - x.1) % N = 0 := by
        rw [show x.1 + N - x.1 = N by omega, Nat.mod_self]
      rw [hz]; omega
    · have hsw := circ_diff_swap x.2 y.2 (Fin.val_ne_of_ne hne)
      have hlt : (y.1 + N - x.1) % N < N := Nat.mod_lt _ (by omega); omega
  have hc1 : (Finset.univ.filter ((balancedCirculant s).Adj x)).card = 2 * s := by
    rw [heq, circ_shift_card (by omega) x S (fun d hd => by
      simp only [S, Finset.mem_union, Finset.mem_Icc] at hd; omega), hScard]
  refine ⟨hc1, ?_⟩
  have heq2 : Finset.univ.filter ((balancedCirculant s)ᶜ.Adj x) =
      (Finset.univ.erase x).filter (fun y => ¬ (balancedCirculant s).Adj x y) := by
    ext y; simp [SimpleGraph.compl_adj, eq_comm]
  have heq1 : Finset.univ.filter ((balancedCirculant s).Adj x) =
      (Finset.univ.erase x).filter ((balancedCirculant s).Adj x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => ⟨((balancedCirculant s).ne_of_adj h).symm, h⟩, And.right⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N)).erase x) ((balancedCirculant s).Adj x)
  rw [← heq1, ← heq2, hc1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hsum
  omega

/-- Strict necessity of `n ≥ 6` in Question 6.1: for `n = 4` and every odd `k ≥ 1` (so `k + n / 2`
is odd), `R(C_4^k) ≥ 2 * k + 4 > 2 * k + 4 - 1`. -/
theorem pendantCycle_four_ramsey_ge_of_odd {k : ℕ} (hodd : Odd k) :
    2 * k + 4 ≤ diagonalRamsey (pendantCycle 4 k) := by
  obtain ⟨r, rfl⟩ := hodd; let G := balancedCirculant (r + 1)
  have hno : ¬ HasMonochromaticCopy (pendantCycle 4 (2 * r + 1)) G := by
    classical
    have hhub : ∀ (H : SimpleGraph (Fin (4 * (r + 1) + 1))) [DecidableRel H.Adj],
        (∀ x, (Finset.univ.filter (H.Adj x)).card = 2 * (r + 1)) →
        ¬ HasSubgraphCopy (pendantCycle 4 (2 * r + 1)) H := by
      intro H _ hH ⟨f, hf⟩; let u₀ : Fin 4 ⊕ Fin (2 * r + 1) := Sum.inl ⟨0, by omega⟩
      let u₁ : Fin 4 ⊕ Fin (2 * r + 1) := Sum.inl ⟨1, by omega⟩
      let u₃ : Fin 4 ⊕ Fin (2 * r + 1) := Sum.inl ⟨3, by omega⟩
      let S : Finset (Fin 4 ⊕ Fin (2 * r + 1)) :=
        insert u₁ (insert u₃ (Finset.univ.map Function.Embedding.inr))
      have hSc : S.card = 2 * r + 3 := by
        rw [Finset.card_insert_of_notMem (by simp [u₁, u₃]),
          Finset.card_insert_of_notMem (by simp [u₃]), Finset.card_map, Finset.card_fin]
      have hsub : S.map f ⊆ Finset.univ.filter (H.Adj (f u₀)) := by
        intro y hy; obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf u₀ w ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hw
        · simp [pendantCycle, SimpleGraph.fromRel_adj, u₀, u₁]
        · rcases Finset.mem_insert.mp hw with rfl | hw
          · simp [pendantCycle, SimpleGraph.fromRel_adj, u₀, u₃]
          · obtain ⟨l, _, rfl⟩ := Finset.mem_map.mp hw
            simp [pendantCycle, SimpleGraph.fromRel_adj, u₀]
      have hc := Finset.card_le_card hsub; rw [Finset.card_map, hSc, hH (f u₀)] at hc; omega
    rintro (h1 | h2)
    · exact hhub G (fun x => (balancedCirculant_degrees (r + 1) x).1) h1
    · exact hhub Gᶜ (fun x => (balancedCirculant_degrees (r + 1) x).2) h2
  obtain ⟨G', hG'⟩ := witness_cast (show 4 * (r + 1) + 1 = 2 * (2 * r + 1) + 3 by omega) hno
  have hge := diagonalRamsey_ge_of_witness (isRamseyUpper_nonempty _) ⟨G', hG'⟩; omega

private def antipodalCirculant (r : ℕ) : SimpleGraph (Fin (4 * r + 2)) :=
  let N := 4 * r + 2
  SimpleGraph.fromRel fun x y =>
    (1 ≤ (y.1 + N - x.1) % N ∧ (y.1 + N - x.1) % N ≤ r) ∨
      (y.1 + N - x.1) % N = 2 * r + 1

open Classical in
private lemma antipodalCirculant_degrees (r : ℕ) (x : Fin (4 * r + 2)) :
    ((Finset.univ : Finset (Fin (4 * r + 2))).filter ((antipodalCirculant r).Adj x)).card =
        2 * r + 1 ∧
      ((Finset.univ : Finset (Fin (4 * r + 2))).filter ((antipodalCirculant r)ᶜ.Adj x)).card =
        2 * r := by
  let N := 4 * r + 2
  let S : Finset ℕ := insert (2 * r + 1) (Finset.Icc 1 r ∪ Finset.Icc (3 * r + 2) (4 * r + 1))
  have hdisj : Disjoint (Finset.Icc 1 r) (Finset.Icc (3 * r + 2) (4 * r + 1)) := by
    rw [Finset.disjoint_left]; intro d h1 h2
    simp only [Finset.mem_Icc] at h1 h2; omega
  have hnot : 2 * r + 1 ∉ Finset.Icc 1 r ∪ Finset.Icc (3 * r + 2) (4 * r + 1) := by
    simp only [Finset.mem_union, Finset.mem_Icc]; omega
  have hSc : S.card = 2 * r + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_union_of_disjoint hdisj,
      Nat.card_Icc, Nat.card_Icc]; omega
  have heq : Finset.univ.filter ((antipodalCirculant r).Adj x) =
      Finset.univ.filter (fun y : Fin N => (y.1 + N - x.1) % N ∈ S) := by
    ext y; rw [Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, S, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc,
      antipodalCirculant, SimpleGraph.fromRel_adj, ne_eq]
    have hNdef : N = 4 * r + 2 := rfl; rcases eq_or_ne x y with rfl | hne
    · have hz : (x.1 + N - x.1) % N = 0 := by
        rw [show x.1 + N - x.1 = N by omega, Nat.mod_self]
      rw [hz]; exact ⟨fun ⟨h, _⟩ => (h rfl).elim, fun h => by omega⟩
    · have hsw : (x.1 + N - y.1) % N = N - (y.1 + N - x.1) % N :=
        circ_diff_swap x.2 y.2 (Fin.val_ne_of_ne hne)
      have hlt : (y.1 + N - x.1) % N < N := Nat.mod_lt _ (by omega); set d1 := (y.1 + N - x.1) % N
      set d2 := (x.1 + N - y.1) % N; have hsum : d2 = 4 * r + 2 - d1 := hsw
      have hd1lt : d1 < 4 * r + 2 := hlt
      exact ⟨fun ⟨_, h⟩ => by rcases h with (⟨_, _⟩ | _) | (⟨_, _⟩ | _) <;> omega,
        fun h => ⟨hne, by
          rcases h with _ | (⟨_, _⟩ | ⟨_, _⟩)
          · exact .inl (.inr (by omega))
          · exact .inl (.inl ⟨by omega, by omega⟩)
          · exact .inr (.inl ⟨by omega, by omega⟩)⟩⟩
  have hc1 : (Finset.univ.filter ((antipodalCirculant r).Adj x)).card = 2 * r + 1 := by
    rw [heq, circ_shift_card (by omega) x S (fun d hd => by
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc] at hd; omega), hSc]
  refine ⟨hc1, ?_⟩
  have heq2 : Finset.univ.filter ((antipodalCirculant r)ᶜ.Adj x) =
      (Finset.univ.erase x).filter (fun y => ¬ (antipodalCirculant r).Adj x y) := by
    ext y; simp [SimpleGraph.compl_adj, eq_comm]
  have heq1 : Finset.univ.filter ((antipodalCirculant r).Adj x) =
      (Finset.univ.erase x).filter ((antipodalCirculant r).Adj x) := by
    ext y; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
    exact ⟨fun h => ⟨((antipodalCirculant r).ne_of_adj h).symm, h⟩, And.right⟩
  have hsum := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin N)).erase x) ((antipodalCirculant r).Adj x)
  rw [← heq1, ← heq2, hc1, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_fin] at hsum
  omega

private lemma hasSubgraphCopy_star_iff {d N : ℕ} (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] :
    HasSubgraphCopy (starGraph d) G ↔ ∃ v : Fin N, d ≤ G.degree v := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f none, ?_⟩
    have hsub : (Finset.univ : Finset (Fin d)).map
        ((Function.Embedding.some).trans f) ⊆ G.neighborFinset (f none) := by
      intro y hy; obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hy
      exact (G.mem_neighborFinset _ _).mpr (hf none (some i) (by simp [starGraph,
        SimpleGraph.fromRel_adj]))
    simpa [SimpleGraph.card_neighborFinset_eq_degree] using Finset.card_le_card hsub
  · rintro ⟨v, hv⟩
    rw [← G.card_neighborFinset_eq_degree] at hv
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq hv
    let e : Fin d ≃ S := (Fintype.equivFinOfCardEq (by simp [hSc])).symm
    let g : Option (Fin d) → Fin N
      | none => v
      | some i => (e i).1
    have hginj : Function.Injective g := by
      intro x y h; rcases x with _ | i <;> rcases y with _ | j
      · rfl
      · exact (G.ne_of_adj ((G.mem_neighborFinset _ _).mp (hS (e j).2)) h).elim
      · exact (G.ne_of_adj ((G.mem_neighborFinset _ _).mp (hS (e i).2)) h.symm).elim
      · exact congrArg some (e.injective (Subtype.ext h))
    refine ⟨⟨g, hginj⟩, fun x y hxy => ?_⟩
    simp only [starGraph, SimpleGraph.fromRel_adj] at hxy
    rcases x with _ | i <;> rcases y with _ | j <;> simp only [or_self, or_false, false_or] at hxy
    · exact (hxy.1 rfl).elim
    · exact (G.mem_neighborFinset _ _).mp (hS (e j).2)
    · exact G.adj_symm ((G.mem_neighborFinset _ _).mp (hS (e i).2))
    · exact hxy.2.elim

private lemma deg_add_compl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] (v : V) :
    G.degree v + Gᶜ.degree v + 1 = Fintype.card V := by
  classical
  have e1 : G.neighborFinset v = (Finset.univ.erase v).filter (G.Adj v) := by
    ext u; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]; exact ⟨fun h => ⟨(G.ne_of_adj h).symm, h⟩, And.right⟩
  have e2 : Gᶜ.neighborFinset v = (Finset.univ.erase v).filter (fun u => ¬ G.Adj v u) := by
    ext u; simp [SimpleGraph.mem_neighborFinset, SimpleGraph.compl_adj, eq_comm]
  rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree, e1, e2,
    Finset.card_filter_add_card_filter_not, Finset.card_erase_of_mem (Finset.mem_univ v),
    Finset.card_univ]
  have := Fintype.card_pos_iff.mpr ⟨v⟩; omega

private lemma regular_or_high_degree {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel Gᶜ.Adj] {h : ℕ}
    (hcard : Fintype.card V = 2 * h + 1) :
    (Even h ∧ ∀ v : V, G.degree v = h ∧ Gᶜ.degree v = h) ∨
      (∃ v : V, h + 1 ≤ G.degree v) ∨ ∃ v : V, h + 1 ≤ Gᶜ.degree v := by
  have hsum_v : ∀ v : V, G.degree v + Gᶜ.degree v = 2 * h := fun v => by
    have := deg_add_compl G v; omega
  by_cases hhi : (∃ v : V, h + 1 ≤ G.degree v) ∨ ∃ v : V, h + 1 ≤ Gᶜ.degree v
  · exact .inr hhi
  · push Not at hhi
    have hreg : ∀ v : V, G.degree v = h ∧ Gᶜ.degree v = h := fun v => by
      have := hhi.1 v; have := hhi.2 v; have := hsum_v v; omega
    refine .inl ⟨?_, hreg⟩
    have hhs := G.sum_degrees_eq_twice_card_edges
    have hsc : ∑ v : V, G.degree v = (2 * h + 1) * h := by
      simp [fun v => (hreg v).1, hcard]
    rw [hsc] at hhs; rcases Nat.even_or_odd h with he | ⟨r, rfl⟩
    · exact he
    · obtain ⟨m, hm⟩ : Odd ((2 * (2 * r + 1) + 1) * (2 * r + 1)) :=
        Odd.mul ⟨2 * r + 1, by omega⟩ ⟨r, by omega⟩
      omega

/-- Harary's star Ramsey formula (1972): for every `d ≥ 1`,
`R(K_{1, d}) = 2 * d - 1` if `d` is even and `R(K_{1, d}) = 2 * d` if `d` is odd. -/
theorem starGraph_ramsey_eq {d : ℕ} (hd : 1 ≤ d) :
    diagonalRamsey (starGraph d) = if Even d then 2 * d - 1 else 2 * d := by
  by_cases he : Even d
  · rw [if_pos he]
    obtain ⟨r, rfl⟩ := he; have hr : 1 ≤ r := by omega
    have hup : IsRamseyUpper (starGraph (r + r)) (2 * (r + r) - 1) := by
      intro G; classical
      rcases regular_or_high_degree G (h := 2 * r - 1)
        (by rw [Fintype.card_fin]; omega) with ⟨hev, _⟩ | ⟨v, hv⟩ | ⟨v, hv⟩
      · exfalso; obtain ⟨t, ht⟩ := hev; omega
      · exact .inl ((hasSubgraphCopy_star_iff G).mpr ⟨v, by omega⟩)
      · exact .inr ((hasSubgraphCopy_star_iff Gᶜ).mpr ⟨v, by omega⟩)
    have hlo : ¬ HasMonochromaticCopy (starGraph (r + r)) (antipodalCirculant (r - 1)) := by
      classical
      have hd' := antipodalCirculant_degrees (r - 1)
      rintro (h1 | h2)
      · obtain ⟨v, hv⟩ := (hasSubgraphCopy_star_iff _).mp h1
        have hc : (antipodalCirculant (r - 1)).degree v = 2 * (r - 1) + 1 := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using (hd' v).1
        omega
      · obtain ⟨v, hv⟩ := (hasSubgraphCopy_star_iff _).mp h2
        have hc : (antipodalCirculant (r - 1))ᶜ.degree v = 2 * (r - 1) := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using (hd' v).2
        omega
    obtain ⟨G', hG'⟩ := witness_cast
      (show 4 * (r - 1) + 2 = 2 * (r + r) - 2 by omega) hlo
    rw [show 2 * (r + r) - 1 = (2 * (r + r) - 2) + 1 by omega] at hup ⊢
    exact diagonalRamsey_eq_of_bounds hup ⟨G', hG'⟩
  · rw [if_neg he]
    obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp he
    have hup : IsRamseyUpper (starGraph (2 * r + 1)) (2 * (2 * r + 1)) := by
      intro G; classical
      let v : Fin (2 * (2 * r + 1)) := ⟨0, by omega⟩
      have hdeg : G.degree v + Gᶜ.degree v = 4 * r + 1 := by
        have := deg_add_compl G v; rw [Fintype.card_fin] at this; omega
      by_cases hv : 2 * r + 1 ≤ G.degree v
      · exact .inl ((hasSubgraphCopy_star_iff G).mpr ⟨v, hv⟩)
      · exact .inr ((hasSubgraphCopy_star_iff Gᶜ).mpr ⟨v, by omega⟩)
    have hlo : ¬ HasMonochromaticCopy (starGraph (2 * r + 1)) (balancedCirculant r) := by
      classical
      have hd' := balancedCirculant_degrees r
      rintro (h1 | h2)
      · obtain ⟨v, hv⟩ := (hasSubgraphCopy_star_iff _).mp h1
        have hc : (balancedCirculant r).degree v = 2 * r := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using (hd' v).1
        omega
      · obtain ⟨v, hv⟩ := (hasSubgraphCopy_star_iff _).mp h2
        have hc : (balancedCirculant r)ᶜ.degree v = 2 * r := by
          simpa [SimpleGraph.degree, SimpleGraph.neighborFinset] using (hd' v).2
        omega
    obtain ⟨G', hG'⟩ := witness_cast
      (show 4 * r + 1 = 2 * (2 * r + 1) - 1 by omega) hlo
    rw [show 2 * (2 * r + 1) = (2 * (2 * r + 1) - 1) + 1 by omega] at hup ⊢
    exact diagonalRamsey_eq_of_bounds hup ⟨G', hG'⟩

private lemma anchored_of_cycle_list {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {n k r : ℕ} (hn : 3 ≤ n) {A : Finset V} (hA : ∀ a ∈ A, G.Adj v a)
    (hAc : k + r ≤ A.card) {L : List V} (hlen : L.length = n) (hnd : L.Nodup)
    (hhead : L[0]'(by omega) = v)
    (hadj : ∀ i : ℕ, (hi : i < n) →
      G.Adj (L[i]'(by omega)) (L[(i + 1) % n]'(hlen.symm ▸ Nat.mod_lt (i + 1) (by omega))))
    (hhit : (A ∩ L.toFinset).card ≤ r) :
    HasAnchoredPendantCycle G v n k := by
  have hrem : k ≤ (A \ L.toFinset).card := by
    have := Finset.card_sdiff_add_card_inter A L.toFinset; omega
  obtain ⟨P, hPsub, hPc⟩ := Finset.exists_subset_card_eq hrem
  let e : Fin k ≃ P := (Fintype.equivFinOfCardEq (by simp [hPc])).symm
  let g : Fin n ⊕ Fin k → V
    | Sum.inl i => L[i.1]'(by omega)
    | Sum.inr l => (e l).1
  have hginj : Function.Injective g := by
    intro x y h; rcases x with i | l <;> rcases y with j | l'
    · exact congrArg Sum.inl (Fin.ext (Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd) h)))
    · have hm : g (Sum.inl i) ∈ L := List.getElem_mem _
      rw [h] at hm; exact ((Finset.mem_sdiff.mp (hPsub (e l').2)).2 (List.mem_toFinset.mpr hm)).elim
    · have hm : g (Sum.inl j) ∈ L := List.getElem_mem _
      rw [← h] at hm; exact ((Finset.mem_sdiff.mp (hPsub (e l).2)).2 (List.mem_toFinset.mpr
        hm)).elim
    · exact congrArg Sum.inr (e.injective (Subtype.ext h))
  have lg : ∀ {a b : ℕ} (ha : a < L.length) (hb : b < L.length), a = b → L[a]'ha = L[b]'hb :=
    fun _ _ e => by subst e; rfl
  refine ⟨⟨g, hginj⟩, fun i hi => (lg _ _ hi).trans hhead, fun x y hxy => ?_⟩
  simp only [pendantCycle, SimpleGraph.fromRel_adj] at hxy
  rcases x with i | l <;> rcases y with j | l'
  · rcases hxy.2 with hij | hji
    · change G.Adj (L[i.1]'(by omega)) (L[j.1]'(by omega))
      rw [← lg (by omega) (by omega) hij]; exact hadj i.1 (hlen.symm ▸ i.2)
    · change G.Adj (L[i.1]'(by omega)) (L[j.1]'(by omega))
      rw [← lg (by omega) (by omega) hji]; exact G.adj_symm (hadj j.1 (hlen.symm ▸ j.2))
  · rcases hxy.2 with hi | hf
    · change G.Adj (L[i.1]'(by omega)) (e l').1
      rw [(lg (by omega) (by omega) hi).trans hhead]
      exact hA _ (Finset.mem_sdiff.mp (hPsub (e l').2)).1
    · exact hf.elim
  · rcases hxy.2 with hf | hj
    · exact hf.elim
    · change G.Adj (e l).1 (L[j.1]'(by omega))
      rw [(lg (by omega) (by omega) hj).trans hhead]
      exact G.adj_symm (hA _ (Finset.mem_sdiff.mp (hPsub (e l).2)).1)
  · exact (hxy.2.elim id id).elim

private lemma anchored_of_path_around {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {v : V} {n k r : ℕ} (hn : 3 ≤ n) {A : Finset V} (hA : ∀ a ∈ A, G.Adj v a)
    (hAc : k + r ≤ A.card) {M : List V} (hlen : M.length + 1 = n) (hnd : M.Nodup)
    (hvM : v ∉ M) (hch : M.IsChain G.Adj)
    (hfirst : G.Adj v (M[0]'(by omega)))
    (hlast : G.Adj (M[M.length - 1]'(by omega)) v)
    (hhit : (A ∩ M.toFinset).card ≤ r) :
    HasAnchoredPendantCycle G v n k := by
  have hvA : v ∉ A := fun hv => G.loopless.irrefl v (hA v hv)
  refine anchored_of_cycle_list hn hA hAc (L := v :: M) (by simp [hlen])
    (List.nodup_cons.mpr ⟨hvM, hnd⟩) rfl (fun i hi => ?_) ?_
  · have cg : ∀ {a b : ℕ} (ha : a < (v :: M).length) (hb : b < (v :: M).length), a = b →
        (v :: M)[a]'ha = (v :: M)[b]'hb := fun _ _ e => by subst e; rfl
    rcases i with _ | j
    · rw [cg (a := (0 + 1) % n) (b := 1) _ (by simp; omega) (Nat.mod_eq_of_lt (by omega))]
      exact hfirst
    · by_cases hlt : j + 2 < n
      · rw [cg (a := (j + 1 + 1) % n) (b := j + 2) _ (by simp; omega) (Nat.mod_eq_of_lt hlt)]
        exact List.isChain_iff_getElem.mp hch j (by omega)
      · obtain rfl : j = M.length - 1 := by omega
        rw [cg (a := (M.length - 1 + 1 + 1) % n) (b := 0) _ (by simp)
          (by rw [show M.length - 1 + 1 + 1 = n by omega, Nat.mod_self])]
        exact hlast
  · have : A ∩ (v :: M).toFinset = A ∩ M.toFinset := by
      ext x; simp only [List.toFinset_cons, Finset.mem_inter, Finset.mem_insert]
      exact ⟨fun ⟨hxA, h⟩ => ⟨hxA, h.resolve_left fun e => hvA (e ▸ hxA)⟩,
        fun ⟨hxA, h⟩ => ⟨hxA, .inr h⟩⟩
    rwa [this]

private lemma isChain_append_singleton {V : Type*} {R : V → V → Prop} {l : List V} {x : V}
    (hl : l.IsChain R)
    (hne : ∀ h : 0 < l.length, R (l[l.length - 1]'(Nat.sub_lt h Nat.one_pos)) x) :
    (l ++ [x]).IsChain R := by
  rw [List.isChain_append]
  refine ⟨hl, List.isChain_singleton x, fun a ha b hb => ?_⟩
  have hpos : 0 < l.length := List.length_pos_of_ne_nil fun e => by simp [e] at ha
  rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
  obtain rfl := Option.some.inj ha.symm; obtain rfl : b = x := Option.some.inj hb.symm
  exact hne hpos

private lemma isChain_two_append {V : Type*} {R : V → V → Prop} {l₁ l₂ : List V}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hlink : ∀ (p₁ : 0 < l₁.length) (p₂ : 0 < l₂.length),
      R (l₁[l₁.length - 1]'(Nat.sub_lt p₁ Nat.one_pos)) (l₂[0]'p₂)) :
    (l₁ ++ l₂).IsChain R := by
  rw [List.isChain_append]
  refine ⟨h₁, h₂, fun a ha b hb => ?_⟩
  have p₁ : 0 < l₁.length := List.length_pos_of_ne_nil fun e => by simp [e] at ha
  have p₂ : 0 < l₂.length := List.length_pos_of_ne_nil fun e => by simp [e] at hb
  rw [Option.mem_def, List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
  rw [Option.mem_def, List.head?_eq_getElem?, List.getElem?_eq_getElem p₂] at hb
  obtain rfl := Option.some.inj ha.symm; obtain rfl := Option.some.inj hb.symm
  exact hlink p₁ p₂

private lemma isChain_reverse_symm {V : Type*} {G : SimpleGraph V} {l : List V}
    (hl : l.IsChain G.Adj) : l.reverse.IsChain G.Adj := by
  rw [List.isChain_reverse]; exact hl.imp fun _ _ h => G.adj_symm h

private lemma isChain_take {V : Type*} {R : V → V → Prop} {l : List V}
    (hl : l.IsChain R) (k : ℕ) : (l.take k).IsChain R := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi; simp only [List.length_take] at hi
  simp only [List.getElem_take]; exact hl i (by omega)

private lemma isChain_drop {V : Type*} {R : V → V → Prop} {l : List V}
    (hl : l.IsChain R) (k : ℕ) : (l.drop k).IsChain R := by
  rw [List.isChain_iff_getElem] at hl ⊢
  intro i hi; simp only [List.length_drop] at hi
  simp only [List.getElem_drop]; exact hl (k + i) (by omega)

private lemma exists_max_path_in {V : Type*} (G : SimpleGraph V)
    {R : Finset V} (hR : R.Nonempty) :
    ∃ Q : List V, 0 < Q.length ∧ Q.Nodup ∧ (∀ x ∈ Q, x ∈ R) ∧ Q.IsChain G.Adj ∧
      ∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ R) → P.IsChain G.Adj → P.length ≤ Q.length := by
  classical
  have hbdd : ∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ R) → P.length ≤ R.card := fun P hnd hsub => by
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card fun x hx => hsub x (List.mem_toFinset.mp hx)
  let good (l : ℕ) : Prop :=
    ∃ Q : List V, Q.length = l ∧ Q.Nodup ∧ (∀ x ∈ Q, x ∈ R) ∧ Q.IsChain G.Adj
  have hfind : ∀ k : ℕ, (∃ l ≤ k, 1 ≤ l ∧ good l) →
      ∃ l ≤ k, 1 ≤ l ∧ good l ∧ ∀ m ≤ k, good m → m ≤ l := by
    intro k; induction k with
    | zero => rintro ⟨l, hl0, hl1, _⟩; omega
    | succ k ih =>
      intro hex; by_cases htop : good (k + 1)
      · exact ⟨k + 1, le_rfl, by omega, htop, fun m hm _ => hm⟩
      · obtain ⟨l, hlk, hl1, hgl⟩ := hex
        have hlk' : l ≤ k := by
          rcases eq_or_lt_of_le hlk with rfl | hlt
          · exact (htop hgl).elim
          · omega
        obtain ⟨l', hl'k, hl'1, hgl', hmax⟩ := ih ⟨l, hlk', hl1, hgl⟩
        refine ⟨l', by omega, hl'1, hgl', fun m hm hgm => ?_⟩
        rcases eq_or_lt_of_le hm with rfl | hlt
        · exact (htop hgm).elim
        · exact hmax m (by omega) hgm
  obtain ⟨x₀, hx₀⟩ := hR
  have hg1 : good 1 := ⟨[x₀], rfl, List.nodup_singleton x₀,
    fun _ h => (List.mem_singleton.mp h) ▸ hx₀, List.isChain_singleton x₀⟩
  obtain ⟨l, _, hl1, ⟨Q, hQl, hnd, hsub, hch⟩, hmax⟩ :=
    hfind R.card ⟨1, hbdd [x₀] (List.nodup_singleton x₀)
      (fun _ h => (List.mem_singleton.mp h) ▸ hx₀), le_rfl, hg1⟩
  exact ⟨Q, by omega, hnd, hsub, hch, fun P hp1 hp2 hp3 =>
    hQl ▸ hmax P.length (hbdd P hp1 hp2) ⟨P, rfl, hp1, hp2, hp3⟩⟩

private inductive IsGreedyPathDecomp {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    Finset V → List (List V) → Prop
  | nil : IsGreedyPathDecomp G ∅ []
  | cons {R : Finset V} {Q : List V} {Qs : List (List V)}
      (hpos : 0 < Q.length) (hnd : Q.Nodup) (hsub : ∀ x ∈ Q, x ∈ R) (hch : Q.IsChain G.Adj)
      (hmax : ∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ R) → P.IsChain G.Adj → P.length ≤ Q.length)
      (htail : IsGreedyPathDecomp G (R \ Q.toFinset) Qs) :
      IsGreedyPathDecomp G R (Q :: Qs)

private lemma exists_greedyPathDecomp {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (R : Finset V), R.card = n → ∃ Qs, IsGreedyPathDecomp G R Qs := by
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R hRn; rcases R.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], .nil⟩
    · obtain ⟨Q, hpos, hnd, hsub, hch, hmax⟩ := exists_max_path_in G hne
      have hlt : (R \ Q.toFinset).card < n := by
        have hmem : Q[0]'hpos ∈ R ∩ Q.toFinset :=
          Finset.mem_inter.mpr ⟨hsub _ (List.getElem_mem _),
            List.mem_toFinset.mpr (List.getElem_mem _)⟩
        have := Finset.card_pos.mpr ⟨_, hmem⟩; have := Finset.card_sdiff_add_card_inter R Q.toFinset
        omega
      obtain ⟨Qs, hQs⟩ := ih _ hlt (R \ Q.toFinset) rfl
      exact ⟨Q :: Qs, .cons hpos hnd hsub hch hmax hQs⟩

private lemma card_no_consec_interior : ∀ (p : ℕ) (S : Finset ℕ),
    (∀ i ∈ S, 1 ≤ i ∧ i + 1 < p) → (∀ i ∈ S, i + 1 ∉ S) → 2 * S.card ≤ p - 1
  | 0, S, hS, _ => by
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by have := hS i hi; omega
    simp [this]
  | 1, S, hS, _ => by
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by have := hS i hi; omega
    simp [this]
  | 2, S, hS, _ => by
    have : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi => by have := hS i hi; omega
    simp [this]
  | p + 3, S, hS, hnc => by
    by_cases hm : p + 1 ∈ S
    · have hnm : p ∉ S := fun hp => hnc p hp hm
      have hsub : ∀ i ∈ S.erase (p + 1), 1 ≤ i ∧ i + 1 < p + 1 := fun i hi => by
        obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
        have := hS i hiS; have : i ≠ p := fun e => hnm (e ▸ hiS); omega
      have ih := card_no_consec_interior (p + 1) (S.erase (p + 1)) hsub
        fun i hi h2 => hnc i (Finset.mem_of_mem_erase hi) (Finset.mem_of_mem_erase h2)
      rw [Finset.card_erase_of_mem hm] at ih; have := Finset.card_pos.mpr ⟨p + 1, hm⟩; omega
    · have hsub : ∀ i ∈ S, 1 ≤ i ∧ i + 1 < p + 2 := fun i hi => by
        have := hS i hi; have : i ≠ p + 1 := fun e => hm (e ▸ hi); omega
      have ih := card_no_consec_interior (p + 2) S hsub hnc; omega

private lemma max_path_off_deg {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} {Q : List V}
    (hpos : 0 < Q.length) (hnd : Q.Nodup) (hsub : ∀ x ∈ Q, x ∈ R) (hch : Q.IsChain G.Adj)
    (hmax : ∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ R) → P.IsChain G.Adj → P.length ≤ Q.length)
    {u : V} (huR : u ∈ R) (huQ : u ∉ Q) :
    ¬ G.Adj u (Q[0]'hpos) ∧ ¬ G.Adj u (Q[Q.length - 1]'(by omega)) ∧
      2 * (Q.toFinset.filter (G.Adj u)).card ≤ Q.length - 1 := by
  have hn0 : ¬ G.Adj u (Q[0]'hpos) := fun hadj => by
    have hle := hmax (u :: Q) (List.nodup_cons.mpr ⟨huQ, hnd⟩)
      (fun x hx => (List.mem_cons.mp hx).elim (· ▸ huR) (hsub x))
      (isChain_two_append (l₁ := [u]) (l₂ := Q) (List.isChain_singleton u) hch
        (fun _ _ => hadj))
    simp at hle
  have hnl : ¬ G.Adj u (Q[Q.length - 1]'(by omega)) := fun hadj => by
    have hle := hmax (Q ++ [u])
      (List.nodup_append.mpr ⟨hnd, List.nodup_singleton u,
        fun _ hx _ hy e => huQ ((e.trans (List.mem_singleton.mp hy)) ▸ hx)⟩)
      (fun x hx => (List.mem_append.mp hx).elim (hsub x)
        fun h => (List.mem_singleton.mp h) ▸ huR)
      (isChain_append_singleton hch fun _ => G.adj_symm hadj)
    simp at hle
  have hncons : ∀ i : ℕ, (hi : i + 1 < Q.length) →
      ¬ (G.Adj u (Q[i]'(by omega)) ∧ G.Adj u (Q[i + 1]'hi)) := by
    intro i hi ⟨h1, h2⟩; let P := Q.take (i + 1) ++ (u :: Q.drop (i + 1))
    have hsplit : Q.take (i + 1) ++ Q.drop (i + 1) = Q := List.take_append_drop (i + 1) Q
    have hnd12 : (Q.take (i + 1) ++ Q.drop (i + 1)).Nodup := hsplit.symm ▸ hnd
    obtain ⟨nd1, nd2, dj12⟩ := List.nodup_append.mp hnd12
    have hPnd : P.Nodup := List.nodup_append.mpr ⟨nd1,
      List.nodup_cons.mpr ⟨fun h => huQ (List.mem_of_mem_drop h), nd2⟩,
      fun x hx y hy e => (List.mem_cons.mp hy).elim
        (fun ey => huQ ((e.trans ey) ▸ List.mem_of_mem_take hx)) (fun hy2 => dj12 x hx y hy2 e)⟩
    have hPsub : ∀ x ∈ P, x ∈ R := fun x hx =>
      (List.mem_append.mp hx).elim (fun h => hsub x (List.mem_of_mem_take h))
        fun h => (List.mem_cons.mp h).elim (· ▸ huR) fun g => hsub x (List.mem_of_mem_drop g)
    have hch2 : (u :: Q.drop (i + 1)).IsChain G.Adj :=
      isChain_two_append (l₁ := [u]) (List.isChain_singleton u) (isChain_drop hch (i + 1))
        fun _ _ => by simpa using h2
    have hPch : P.IsChain G.Adj :=
      isChain_two_append (isChain_take hch (i + 1)) hch2 fun _ _ => by
        have : i + 1 ≤ Q.length := by omega
        simpa [List.length_take, Nat.min_eq_left this] using G.adj_symm h1
    have hle := hmax P hPnd hPsub hPch
    have : P.length = Q.length + 1 := by
      simp [P, List.length_take, List.length_drop]; omega
    omega
  refine ⟨hn0, hnl, ?_⟩
  let S : Finset ℕ := (Finset.range Q.length).filter
    (fun i => if hi : i < Q.length then G.Adj u (Q[i]'hi) else False)
  have hSc : (Q.toFinset.filter (G.Adj u)).card = S.card := by
    refine (Finset.card_bij (fun (i : ℕ) (hi : i ∈ S) =>
        Q[i]'(Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
      (fun i hi => by
        obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi
        have hlt := Finset.mem_range.mp hr; rw [dif_pos hlt] at hp
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hp⟩)
      (fun i hi j hj e => Fin.mk.inj ((List.nodup_iff_injective_get.mp hnd) e))
      (fun x hx => by
        obtain ⟨hxQ, hux⟩ := Finset.mem_filter.mp hx
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hxQ)
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, by rwa [dif_pos hi]⟩, rfl⟩)).symm
  rw [hSc]
  refine card_no_consec_interior Q.length S (fun i hi => ?_) (fun i hi hi1 => ?_)
  · obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi
    have hlt := Finset.mem_range.mp hr; rw [dif_pos hlt] at hp
    refine ⟨?_, ?_⟩
    · by_contra h0; exact hn0 (by convert hp using 2; omega)
    · by_contra he; exact hnl (by convert hp using 2; omega)
  · obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hr1, hp1⟩ := Finset.mem_filter.mp hi1
    have hlt := Finset.mem_range.mp hr; have hlt1 := Finset.mem_range.mp hr1
    rw [dif_pos hlt] at hp; rw [dif_pos hlt1] at hp1
    exact hncons i hlt1 ⟨hp, hp1⟩

private lemma max_path_tail_plus_off {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} {Q : List V}
    (hpos : 0 < Q.length) (hnd : Q.Nodup) (hsub : ∀ x ∈ Q, x ∈ R) (hch : Q.IsChain G.Adj)
    (hmax : ∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ R) → P.IsChain G.Adj → P.length ≤ Q.length)
    {y : V} (hyR : y ∈ R) (hyQ : y ∉ Q) :
    (∀ z ∈ R \ Q.toFinset, ¬ G.Adj (Q[Q.length - 1]'(by omega)) z) ∧
      (Q.toFinset.filter (G.Adj (Q[Q.length - 1]'(by omega)))).card +
        (Q.toFinset.filter (G.Adj y)).card ≤ Q.length - 1 := by
  set x := Q[Q.length - 1]'(by omega)
  have hnoR : ∀ z ∈ R \ Q.toFinset, ¬ G.Adj x z := fun z hz hadj => by
    obtain ⟨hzR, hzQ⟩ := Finset.mem_sdiff.mp hz
    exact (max_path_off_deg hpos hnd hsub hch hmax hzR (fun g => hzQ (List.mem_toFinset.mpr g))).2.1
      (G.adj_symm hadj)
  obtain ⟨hyn0, hynl, _⟩ := max_path_off_deg hpos hnd hsub hch hmax hyR hyQ
  let A : Finset ℕ := (Finset.range (Q.length - 1)).filter
    (fun q => if hq : q < Q.length then G.Adj x (Q[q]'hq) else False)
  let B : Finset ℕ := (Finset.range (Q.length - 1)).filter
    (fun q => if hq : q + 1 < Q.length then G.Adj y (Q[q + 1]'hq) else False)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]; intro q hqA hqB
    obtain ⟨hrA, hpA⟩ := Finset.mem_filter.mp hqA; obtain ⟨_, hpB⟩ := Finset.mem_filter.mp hqB
    have hlt : q + 1 < Q.length := by have := Finset.mem_range.mp hrA; omega
    rw [dif_pos (by omega)] at hpA; rw [dif_pos hlt] at hpB
    let P := (y :: Q.drop (q + 1)) ++ (Q.take (q + 1)).reverse
    have hnd12 : (Q.take (q + 1) ++ Q.drop (q + 1)).Nodup :=
      (List.take_append_drop (q + 1) Q).symm ▸ hnd
    obtain ⟨nd1, nd2, dj12⟩ := List.nodup_append.mp hnd12
    have hPnd : P.Nodup := List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨fun g => hyQ (List.mem_of_mem_drop g), nd2⟩,
       List.nodup_reverse.mpr nd1,
       fun a ha b hb e => (List.mem_cons.mp ha).elim
         (fun ea => hyQ (ea ▸ e ▸ List.mem_of_mem_take (List.mem_reverse.mp hb)))
         fun ha' => dj12 b (List.mem_reverse.mp hb) a ha' e.symm⟩
    have hPsub : ∀ z ∈ P, z ∈ R := fun z hz =>
      (List.mem_append.mp hz).elim
        (fun h => (List.mem_cons.mp h).elim (· ▸ hyR) fun g => hsub z (List.mem_of_mem_drop g))
        fun h => hsub z (List.mem_of_mem_take (List.mem_reverse.mp h))
    have hch1 : (y :: Q.drop (q + 1)).IsChain G.Adj :=
      isChain_two_append (l₁ := [y]) (List.isChain_singleton y) (isChain_drop hch (q + 1))
        fun _ _ => by simpa using hpB
    have hPch : P.IsChain G.Adj :=
      isChain_two_append hch1 (isChain_reverse_symm (isChain_take hch (q + 1))) fun p₁ p₂ => by
        have el : (y :: Q.drop (q + 1))[(y :: Q.drop (q + 1)).length - 1]'(
          by omega) = x := by
          have hposd : 0 < Q.length - (q + 1) := by omega
          have hk : (y :: Q.drop (q + 1)).length - 1 = Q.length - (q + 1) - 1 + 1 := by
            simp [List.length_drop]; omega
          simp only [hk, List.getElem_cons_succ, List.getElem_drop, x]; congr 1; omega
        have er : (Q.take (q + 1)).reverse[0]'p₂ = Q[q]'(by omega) := by
          rw [List.getElem_reverse]
          simp only [List.length_take, Nat.min_eq_left (show q + 1 ≤ Q.length by omega),
            Nat.sub_zero, Nat.add_sub_cancel, List.getElem_take]
        rw [el, er]; exact hpA
    have hle := hmax P hPnd hPsub hPch
    have hPlen : P.length = Q.length + 1 := by
      simp [P, List.length_drop, List.length_take]; omega
    omega
  have hcA : (Q.toFinset.filter (G.Adj x)).card = A.card := by
    refine (Finset.card_bij (fun (q : ℕ) (hq : q ∈ A) =>
        Q[q]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1; omega))
      (fun q hq => by
        obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hq
        have hlt : q < Q.length := by have := Finset.mem_range.mp hr; omega
        rw [dif_pos hlt] at hp
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hp⟩)
      (fun _ _ _ _ e => hnd.getElem_inj_iff.mp e)
      (fun z hz => by
        obtain ⟨hzQ, hxz⟩ := Finset.mem_filter.mp hz
        obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzQ)
        have hne : q ≠ Q.length - 1 := fun e => by subst e; exact G.loopless.irrefl x hxz
        exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by rwa [dif_pos hq]⟩, rfl⟩)).symm
  have hcB : (Q.toFinset.filter (G.Adj y)).card = B.card := by
    refine (Finset.card_bij (fun (q : ℕ) (hq : q ∈ B) =>
        Q[q + 1]'(by have := Finset.mem_range.mp (Finset.mem_filter.mp hq).1; omega))
      (fun q hq => by
        obtain ⟨hr, hp⟩ := Finset.mem_filter.mp hq
        have hlt : q + 1 < Q.length := by have := Finset.mem_range.mp hr; omega
        rw [dif_pos hlt] at hp
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem _), hp⟩)
      (fun _ _ _ _ e => Nat.succ.inj (hnd.getElem_inj_iff.mp e))
      (fun z hz => by
        obtain ⟨hzQ, hyz⟩ := Finset.mem_filter.mp hz
        obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hzQ)
        have hr0 : r ≠ 0 := fun e => by subst e; exact hyn0 hyz
        have hrl : r ≠ Q.length - 1 := fun e => by subst e; exact hynl hyz
        exact ⟨r - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
          have e1 : r - 1 + 1 = r := by omega
          simp only [e1, dif_pos hr]; exact hyz⟩, by congr 1; omega⟩)).symm
  refine ⟨hnoR, ?_⟩
  rw [hcA, hcB, ← Finset.card_union_of_disjoint hdisj]
  exact (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
    (Finset.filter_subset _ _))).trans (by rw [Finset.card_range])

private lemma greedyDecomp_deg_bounds {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] :
    ∀ {B : Finset V} {Qs : List (List V)}, IsGreedyPathDecomp G B Qs →
      (∀ Q ∈ Qs, 0 < Q.length ∧ Q.Nodup ∧ (∀ x ∈ Q, x ∈ B) ∧ Q.IsChain G.Adj) ∧
      (Qs.map List.length).sum = B.card ∧
      Qs.Pairwise (fun Q₁ Q₂ => Disjoint Q₁.toFinset Q₂.toFinset) ∧
      (∀ (i : ℕ) (hi : i + 1 < Qs.length) (p₁ : 0 < Qs[i].length) (p₂ : 0 < Qs[i + 1].length),
        (B.filter (G.Adj (Qs[i][Qs[i].length - 1]'(by omega)))).card +
          (B.filter (G.Adj (Qs[i + 1][0]'p₂))).card + (i + 2) ≤ B.card) ∧
      (∀ (t : ℕ) (ht : t < Qs.length), 1 ≤ t →
        (∀ h0 : 0 < Qs.length, 3 ≤ (Qs[0]'h0).length) →
        ∀ u ∈ Qs[t], (B.filter (G.Adj u)).card + (t + 2) ≤ B.card) := by
  intro B Qs hdec
  induction hdec with
  | nil => simp
  | @cons R Q Qs hpos hnd hsub hch hmax htail ih =>
    rcases ih with ⟨hprops, hsum, hpw, hrot, hend⟩
    have hQR : Q.toFinset ⊆ R := fun x hx => hsub x (List.mem_toFinset.mp hx)
    have hcardR : Q.length + (R \ Q.toFinset).card = R.card := by
      have := Finset.card_sdiff_add_card_inter R Q.toFinset
      rw [Finset.inter_eq_right.mpr hQR, List.toFinset_card_of_nodup hnd] at this; omega
    have hsplit : ∀ w : V, (R.filter (G.Adj w)).card =
        (Q.toFinset.filter (G.Adj w)).card + ((R \ Q.toFinset).filter (G.Adj w)).card := fun w => by
      rw [← Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
        ← Finset.filter_union, Finset.union_sdiff_of_subset hQR]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro P hP; rcases List.mem_cons.mp hP with rfl | hP
      · exact ⟨hpos, hnd, hsub, hch⟩
      · obtain ⟨a, b, c, d⟩ := hprops P hP
        exact ⟨a, b, fun x hx => (Finset.mem_sdiff.mp (c x hx)).1, d⟩
    · simp only [List.map_cons, List.sum_cons, hsum, hcardR]
    · refine List.pairwise_cons.mpr ⟨fun P hP => Finset.disjoint_left.mpr fun x hxQ hxP =>
        (Finset.mem_sdiff.mp ((hprops P hP).2.2.1 x (List.mem_toFinset.mp hxP))).2 hxQ, hpw⟩
    · intro i hi p₁ p₂
      rcases i with _ | i
      · have h0 : 0 < Qs.length := by simp at hi; omega
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at p₁ p₂ ⊢
        have hy_mem : (Qs[0]'h0)[0]'p₂ ∈ R \ Q.toFinset :=
          (hprops (Qs[0]'h0) (List.getElem_mem h0)).2.2.1 _ (List.getElem_mem p₂)
        obtain ⟨hyR, hyQ⟩ := Finset.mem_sdiff.mp hy_mem
        obtain ⟨hno, hpair⟩ := max_path_tail_plus_off hpos hnd hsub hch hmax hyR
          (fun g => hyQ (List.mem_toFinset.mpr g))
        have hx0 : ((R \ Q.toFinset).filter (G.Adj (Q[Q.length - 1]'(
          by omega)))).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
            hno z (Finset.mem_filter.mp hz).1 (Finset.mem_filter.mp hz).2)
        have hyle : ((R \ Q.toFinset).filter (G.Adj ((Qs[0]'h0)[0]'p₂))).card ≤
            (R \ Q.toFinset).card - 1 := by
          have : (R \ Q.toFinset).filter (G.Adj ((Qs[0]'h0)[0]'p₂)) ⊆
              (R \ Q.toFinset).erase ((Qs[0]'h0)[0]'p₂) := fun z hz =>
            Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm,
              (Finset.mem_filter.mp hz).1⟩
          exact (Finset.card_le_card this).trans (by rw [Finset.card_erase_of_mem hy_mem])
        have hRpos := Finset.card_pos.mpr ⟨_, hy_mem⟩; rw [hsplit, hsplit, hx0]; omega
      · simp only [List.length_cons] at hi
        simp only [List.getElem_cons_succ] at p₁ p₂ ⊢
        have hx_m : Qs[i][Qs[i].length - 1]'(by omega) ∈ R \ Q.toFinset :=
          (hprops Qs[i] (List.getElem_mem _)).2.2.1 _ (List.getElem_mem _)
        have hy_m : Qs[i + 1][0]'p₂ ∈ R \ Q.toFinset :=
          (hprops Qs[i + 1] (List.getElem_mem _)).2.2.1 _ (List.getElem_mem _)
        have hxQ := (max_path_off_deg hpos hnd hsub hch hmax (Finset.mem_sdiff.mp hx_m).1
          (fun g => (Finset.mem_sdiff.mp hx_m).2 (List.mem_toFinset.mpr g))).2.2
        have hyQ := (max_path_off_deg hpos hnd hsub hch hmax (Finset.mem_sdiff.mp hy_m).1
          (fun g => (Finset.mem_sdiff.mp hy_m).2 (List.mem_toFinset.mpr g))).2.2
        have hih := hrot i (by omega) p₁ p₂; rw [hsplit, hsplit]; omega
    · intro t ht ht1 hQ3 u hu
      have hQ3' : 3 ≤ Q.length := hQ3 (by simp); rcases t with _ | t
      · omega
      · simp only [List.length_cons] at ht
        simp only [List.getElem_cons_succ] at hu
        have hu_m : u ∈ R \ Q.toFinset :=
          (hprops Qs[t] (List.getElem_mem _)).2.2.1 u hu
        have huQ := (max_path_off_deg hpos hnd hsub hch hmax (Finset.mem_sdiff.mp hu_m).1
          (fun g => (Finset.mem_sdiff.mp hu_m).2 (List.mem_toFinset.mpr g))).2.2
        rw [hsplit]; rcases Nat.eq_zero_or_pos t with rfl | htpos
        · have hule : ((R \ Q.toFinset).filter (G.Adj u)).card ≤ (R \ Q.toFinset).card - 1 := by
            have : (R \ Q.toFinset).filter (G.Adj u) ⊆ (R \ Q.toFinset).erase u := fun z hz =>
              Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm,
                (Finset.mem_filter.mp hz).1⟩
            exact (Finset.card_le_card this).trans (by rw [Finset.card_erase_of_mem hu_m])
          have := Finset.card_pos.mpr ⟨u, hu_m⟩; omega
        · have hsub_ind : ∀ {B' : Finset V} {Ps : List (List V)}, IsGreedyPathDecomp G B' Ps →
              ∀ (j : ℕ) (hj : j < Ps.length) (w : V), w ∈ Ps[j] →
                (B'.filter (G.Adj w)).card + (j + 1) ≤ B'.card := by
            intro B' Ps hp; induction hp with
            | nil => intro j hj; simp at hj
            | @cons R' P Ps' hp' hnd' hsub' hch' hmax' htl' ih' =>
              intro j hj w hw
              have hPR' : P.toFinset ⊆ R' := fun z hz => hsub' z (List.mem_toFinset.mp hz)
              have hcR' : P.length + (R' \ P.toFinset).card = R'.card := by
                have := Finset.card_sdiff_add_card_inter R' P.toFinset
                rw [Finset.inter_eq_right.mpr hPR', List.toFinset_card_of_nodup hnd'] at this; omega
              have hsp' : (R'.filter (G.Adj w)).card =
                  (P.toFinset.filter (G.Adj w)).card +
                    ((R' \ P.toFinset).filter (G.Adj w)).card := by
                rw [← Finset.card_union_of_disjoint
                  (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
                  ← Finset.filter_union, Finset.union_sdiff_of_subset hPR']
              have hmem_of : ∀ {B'' : Finset V} {Ls : List (List V)},
                  IsGreedyPathDecomp G B'' Ls → ∀ L ∈ Ls, ∀ z ∈ L, z ∈ B'' := by
                intro B'' Ls hd''; induction hd'' with
                | nil => intro _ h; cases h
                | cons _ _ hsb _ _ _ ih'' =>
                  intro L hL z hz; rcases List.mem_cons.mp hL with rfl | hL
                  · exact hsb z hz
                  · exact (Finset.mem_sdiff.mp (ih'' L hL z hz)).1
              rcases j with _ | j
              · simp only [List.getElem_cons_zero] at hw
                have hwR' : w ∈ R' := hsub' w hw
                have : R'.filter (G.Adj w) ⊆ R'.erase w := fun z hz =>
                  Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm,
                    (Finset.mem_filter.mp hz).1⟩
                have hle := (Finset.card_le_card this).trans (by rw [Finset.card_erase_of_mem hwR'])
                have := Finset.card_pos.mpr ⟨w, hwR'⟩; omega
              · simp only [List.length_cons] at hj
                simp only [List.getElem_cons_succ] at hw
                have hwm : w ∈ R' \ P.toFinset := hmem_of htl' Ps'[j] (List.getElem_mem _) w hw
                have hwP := (max_path_off_deg hp' hnd' hsub' hch' hmax'
                  (Finset.mem_sdiff.mp hwm).1
                  (fun g => (Finset.mem_sdiff.mp hwm).2 (List.mem_toFinset.mpr g))).2.2
                have hi' := ih' j (by omega) w hw; rw [hsp']; omega
          have hrest := hsub_ind htail t (by omega) u hu; omega

private lemma exists_distinct_reps_list {V : Type*}
    (Fs : List (Finset V)) : (∀ (i : ℕ) (hi : i < Fs.length), i + 1 ≤ (Fs[i]'hi).card) →
    ∃ as : List V, ∃ hlen : as.length = Fs.length, as.Nodup ∧
      ∀ (i : ℕ) (hi : i < Fs.length), as[i]'(hlen ▸ hi) ∈ Fs[i]'hi := by
  classical
  induction Fs using List.reverseRecOn with
  | nil => exact fun _ => ⟨[], rfl, List.nodup_nil, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | append_singleton init last ih =>
    intro h
    obtain ⟨as, hlen, hnd, hmem⟩ := ih fun i hi => by
      have h' := h i (by simp; omega); rwa [List.getElem_append_left hi] at h'
    have hlast : init.length + 1 ≤ last.card := by simpa using h init.length (by simp)
    have hpos : 0 < (last \ as.toFinset).card := by
      have := Finset.card_sdiff_add_card_inter last as.toFinset
      have := (Finset.card_le_card (Finset.inter_subset_right (s₁ := last)
        (s₂ := as.toFinset))).trans (by rw [List.toFinset_card_of_nodup hnd, hlen])
      omega
    obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos; obtain ⟨hxl, hxas⟩ := Finset.mem_sdiff.mp hx
    refine ⟨as ++ [x], by simp [hlen],
      List.nodup_append.mpr ⟨hnd, List.nodup_singleton x, fun y hy z hz e =>
        hxas (List.mem_toFinset.mpr ((List.mem_singleton.mp hz ▸ e) ▸ hy))⟩, fun i hi => ?_⟩
    have hi' : i < init.length + 1 := by simpa using hi
    by_cases hlt : i < init.length
    · have e1 : (as ++ [x])[i]'(by simp [hlen]; omega) = as[i]'(by omega) :=
        List.getElem_append_left (by omega)
      have e2 : (init ++ [last])[i]'hi = init[i]'hlt := List.getElem_append_left hlt
      rw [e1, e2]; exact hmem i hlt
    · obtain rfl : i = init.length := by omega
      simpa [hlen] using hxl

private def concatBridged {V : Type*} : List V → List (List V) → List V
  | as, [] => as
  | [], _ => []
  | a :: as, P :: Ps => (a :: P) ++ concatBridged as Ps

private lemma concatBridged_props {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B : Finset V} (hAB : Disjoint A B) :
    ∀ (Ps : List (List V)) (as : List V),
      (hp : 0 < Ps.length) →
      (ha : as.length = Ps.length + 1) →
      as.Nodup →
      (∀ a ∈ as, a ∈ A) →
      (∀ P ∈ Ps, 0 < P.length ∧ P.Nodup ∧ (∀ x ∈ P, x ∈ B) ∧ P.IsChain G.Adj) →
      Ps.Pairwise (fun P₁ P₂ => Disjoint P₁.toFinset P₂.toFinset) →
      (∀ (p0 : 0 < Ps.length) (q0 : 0 < (Ps[0]'p0).length),
        G.Adj (as[0]'(by omega)) ((Ps[0]'p0)[0]'q0)) →
      (∀ (i : ℕ) (hi : i + 1 < Ps.length) (p₁ : 0 < Ps[i].length) (p₂ : 0 < Ps[i + 1].length),
        G.Adj (Ps[i][Ps[i].length - 1]'(by omega)) (as[i + 1]'(by omega)) ∧
          G.Adj (as[i + 1]'(by omega)) (Ps[i + 1][0]'p₂)) →
      (∀ (pl : 0 < (Ps[Ps.length - 1]'(by omega)).length),
        G.Adj ((Ps[Ps.length - 1]'(by omega))[(Ps[Ps.length - 1]'(by omega)).length - 1]'(
          by omega)) (as[Ps.length]'(by omega))) →
      let M := concatBridged as Ps
      M.length = as.length + (Ps.map List.length).sum ∧
        (∀ x, x ∈ M ↔ x ∈ as ∨ ∃ P ∈ Ps, x ∈ P) ∧
        M.Nodup ∧
        M.IsChain G.Adj ∧
        (∀ hm : 0 < M.length, M[0]'hm = as[0]'(by omega) ∧
          M[M.length - 1]'(by omega) = as[Ps.length]'(by omega)) ∧
        (A ∩ M.toFinset).card = as.length := by
  have hnotAB : ∀ x, x ∈ A → x ∈ B → False :=
    fun x hxA hxB => Finset.disjoint_left.mp hAB hxA hxB
  intro Ps; induction Ps with
  | nil => intro _ h; cases h
  | cons P Ps ih =>
    intro as _ haslen hasnd hasA hPs hpw h0 hmid hlast
    obtain ⟨hPpos, hPnd, hPB, hPch⟩ := hPs P List.mem_cons_self; rcases as with _ | ⟨a₀, as'⟩
    · simp at haslen
    obtain ⟨ha₀as, has'nd⟩ := List.nodup_cons.mp hasnd
    have ha₀A : a₀ ∈ A := hasA a₀ List.mem_cons_self
    obtain ⟨hPdj, hpw'⟩ := List.pairwise_cons.mp hpw
    have hch0 : (a₀ :: P).IsChain G.Adj :=
      isChain_two_append (l₁ := [a₀]) (List.isChain_singleton a₀) hPch
        fun _ _ => h0 (by simp) hPpos
    have hnd0 : (a₀ :: P).Nodup :=
      List.nodup_cons.mpr ⟨fun g => hnotAB a₀ ha₀A (hPB a₀ g), hPnd⟩
    rcases Ps with _ | ⟨P₂, Ps'⟩
    · rcases as' with _ | ⟨a₁, _ | _⟩ <;> simp at haslen
      have ha₁A : a₁ ∈ A := hasA a₁ (by simp)
      have ha₀1 : a₀ ≠ a₁ := fun e => ha₀as (e ▸ List.mem_singleton_self _)
      dsimp only [concatBridged]
      have hmem : ∀ x, x ∈ (a₀ :: P) ++ [a₁] ↔ x ∈ [a₀, a₁] ∨ ∃ Q ∈ [P], x ∈ Q := by
        intro x; simp only [List.mem_append, List.mem_cons, List.not_mem_nil,
          or_false, exists_eq_left]
        exact ⟨fun h => h.elim (fun g => g.elim (.inl ∘ .inl) .inr) (.inl ∘ .inr),
          fun h => h.elim (fun g => g.elim (.inl ∘ .inl) .inr) (.inl ∘ .inr)⟩
      have hMA : A ∩ ((a₀ :: P) ++ [a₁]).toFinset = {a₀, a₁} := by
        ext x; simp only [Finset.mem_inter, List.mem_toFinset, hmem, List.mem_cons,
          List.not_mem_nil, or_false, exists_eq_left, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun ⟨hxA, h⟩ => h.resolve_right fun g => hnotAB x hxA (hPB x g),
          fun h => ⟨h.elim (fun e => e ▸ ha₀A) (fun e => e ▸ ha₁A), .inl h⟩⟩
      refine ⟨by simp; omega, hmem,
        List.nodup_append.mpr ⟨hnd0, List.nodup_singleton a₁, fun x hx y hy e => by
          obtain rfl := List.mem_singleton.mp hy; rcases List.mem_cons.mp hx with rfl | hxP
          · exact ha₀1 e
          · exact hnotAB y ha₁A (e ▸ hPB x hxP)⟩,
        isChain_append_singleton hch0 fun _ => by
          have hk : (a₀ :: P).length - 1 = P.length - 1 + 1 := by simp; omega
          simp only [hk, List.getElem_cons_succ]; exact hlast hPpos,
        fun _ => ⟨rfl, by simp⟩,
        by rw [hMA, Finset.card_pair ha₀1]; rfl⟩
    · obtain ⟨hlen', hmem', hnd', hch', hends', _⟩ :=
        ih as' (by simp) (by simpa using haslen) has'nd
          (fun a ha => hasA a (List.mem_cons_of_mem _ ha))
          (fun Q hQ => hPs Q (List.mem_cons_of_mem _ hQ)) hpw'
          (fun _ q0 => (hmid 0 (by simp) hPpos q0).2)
          (fun i hi p₁ p₂ => hmid (i + 1) (by simpa using hi) p₁ p₂)
          (fun pl => by simpa using hlast pl)
      set M' := concatBridged as' (P₂ :: Ps')
      have hM'pos : 0 < M'.length := by rw [hlen']; simp at haslen; omega
      have hmem : ∀ x, x ∈ (a₀ :: P) ++ M' ↔
          x ∈ a₀ :: as' ∨ ∃ Q ∈ P :: P₂ :: Ps', x ∈ Q := by
        intro x; simp only [List.mem_append, List.mem_cons, hmem', exists_eq_or_imp]
        constructor
        · rintro ((rfl | hP) | (has | hQ))
          exacts [.inl (.inl rfl), .inr (.inl hP), .inl (.inr has), .inr (.inr hQ)]
        · rintro ((rfl | has) | (hP | hQ))
          exacts [.inl (.inl rfl), .inr (.inl has), .inl (.inr hP), .inr (.inr hQ)]
      have hMA : A ∩ ((a₀ :: P) ++ M').toFinset = (a₀ :: as').toFinset := by
        ext x; simp only [Finset.mem_inter, List.mem_toFinset, hmem]
        refine ⟨fun ⟨hxA, h⟩ => h.resolve_right fun ⟨Q, hQ, hxQ⟩ =>
            hnotAB x hxA ((hPs Q hQ).2.2.1 x hxQ),
          fun h => ⟨hasA x h, .inl h⟩⟩
      refine ⟨by
        dsimp only [concatBridged]; rw [List.length_append, List.length_cons, hlen']
        simp; omega, hmem,
        List.nodup_append.mpr ⟨hnd0, hnd', fun x hx y hy e => by
          subst e; rcases List.mem_cons.mp hx with rfl | hxP
          · rcases (hmem' x).mp hy with has | ⟨Q, hQ, hxQ⟩
            · exact ha₀as has
            · exact hnotAB x ha₀A ((hPs Q (List.mem_cons_of_mem _ hQ)).2.2.1 x hxQ)
          · rcases (hmem' x).mp hy with has | ⟨Q, hQ, hxQ⟩
            · exact hnotAB x (hasA x (List.mem_cons_of_mem _ has)) (hPB x hxP)
            · exact Finset.disjoint_left.mp (hPdj Q hQ)
                (List.mem_toFinset.mpr hxP) (List.mem_toFinset.mpr hxQ)⟩,
        isChain_two_append hch0 hch' fun _ p₂ => by
          rw [(hends' p₂).1]; have hk : (a₀ :: P).length - 1 = P.length - 1 + 1 := by simp; omega
          simp only [hk, List.getElem_cons_succ]
          exact (hmid 0 (by simp) hPpos (hPs P₂ (by simp)).1).1,
        fun _ => ⟨rfl, by
          refine (?_ : _ = M'[M'.length - 1]'(Nat.sub_lt hM'pos Nat.one_pos)).trans
            (hends' hM'pos).2
          dsimp only [concatBridged]
          have hle : (a₀ :: P).length ≤ ((a₀ :: P) ++ M').length - 1 := by simp; omega
          exact (List.getElem_append_right hle).trans (by congr 1; simp; omega)⟩,
        by dsimp only [concatBridged]; rw [hMA, List.toFinset_card_of_nodup hasnd]⟩

private lemma prefix_window_split {V : Type*} (Qs : List (List V))
    (hpos : ∀ Q ∈ Qs, 0 < Q.length) (L : ℕ)
    (h0 : ∀ p : 0 < Qs.length, (Qs[0]'p).length < L)
    (hL : L < (Qs.map List.length).sum) :
    (∃ (t r : ℕ) (ht : t < Qs.length), 1 ≤ t ∧ 1 ≤ r ∧ r ≤ (Qs[t]'ht).length ∧
      t + ((Qs.take t).map List.length).sum + r = L) ∨
      ∃ (t : ℕ), 1 ≤ t ∧ t < Qs.length ∧ t + ((Qs.take t).map List.length).sum = L := by
  let pref (t : ℕ) : ℕ := t + ((Qs.take t).map List.length).sum
  have hpref1 : 1 < Qs.length ∧ pref 1 ≤ L := by
    rcases Qs with _ | ⟨Q₀, _ | ⟨Q₁, rest⟩⟩
    · simp at hL
    · have := h0 (by simp); simp at hL this; omega
    · refine ⟨by simp, ?_⟩
      have := h0 (by simp); simp [pref] at this ⊢; omega
  have hpref_end : L < pref Qs.length := by
    have := hpref1.1; simp only [pref, List.take_length]; omega
  have hstep : ∀ k : ℕ, 1 ≤ k → k ≤ Qs.length → L < pref k →
      ∃ t, 1 ≤ t ∧ t < k ∧ pref t ≤ L ∧ L < pref (t + 1) := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro hk1 hkle hlt; rcases eq_or_lt_of_le hk1 with hkeq | hkgt
      · have ek : pref (k + 1) = pref 1 := congrArg pref (by omega)
        exact (not_lt_of_ge hpref1.2 (ek ▸ hlt)).elim
      · by_cases hpk : pref k ≤ L
        · exact ⟨k, by omega, by omega, hpk, hlt⟩
        · obtain ⟨t, ht1, htk, h1, h2⟩ := ih (by omega) (by omega) (by omega)
          exact ⟨t, ht1, by omega, h1, h2⟩
  obtain ⟨t, ht1, htk, hle, hlt⟩ := hstep Qs.length (by omega) le_rfl hpref_end
  have hsucc : pref (t + 1) = pref t + 1 + (Qs[t]'htk).length := by
    simp only [pref, List.take_succ_eq_append_getElem htk, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton]; omega
  rcases eq_or_lt_of_le hle with heq | hstrict
  · exact .inr ⟨t, ht1, htk, heq⟩
  · exact .inl ⟨t, L - pref t, htk, ht1, by omega, by omega,
      by dsimp only [pref] at hstrict ⊢; omega⟩

private lemma balanced_finish {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} (hm : 3 ≤ m) (hk : m - 1 ≤ k)
    (v : V) {B : Finset V}
    (hAc : (G.neighborFinset v).card = k + m - 1) (hBc : B.card = k + m - 1)
    (hAB : Disjoint (G.neighborFinset v) B)
    (hvA : v ∉ G.neighborFinset v) (hvB : v ∉ B)
    (hdegB : ∀ y ∈ B, (B.filter (G.Adj y)).card +
      ((G.neighborFinset v).filter (G.Adj y)).card = k + m - 1)
    (hC_pos : ∀ y ∈ B, 1 ≤ ((G.neighborFinset v).filter (G.Adj y)).card)
    (hbridge : ∀ x ∈ B, ∀ y ∈ B, ∀ s : ℕ,
      (B.filter (G.Adj x)).card + (B.filter (G.Adj y)).card + s ≤ k + m - 1 →
      s ≤ ((G.neighborFinset v).filter (G.Adj x) ∩ (G.neighborFinset v).filter (G.Adj y)).card)
    {Qs : List (List V)} (hQs_pos : 0 < Qs.length)
    (hprops : ∀ Q ∈ Qs, 0 < Q.length ∧ Q.Nodup ∧ (∀ x ∈ Q, x ∈ B) ∧ Q.IsChain G.Adj)
    (hpw : Qs.Pairwise (fun Q₁ Q₂ => Disjoint Q₁.toFinset Q₂.toFinset))
    (hrot : ∀ (i : ℕ) (hi : i + 1 < Qs.length)
      (p₁ : 0 < Qs[i].length) (p₂ : 0 < Qs[i + 1].length),
      (B.filter (G.Adj (Qs[i][Qs[i].length - 1]'(Nat.sub_lt p₁ Nat.one_pos)))).card +
        (B.filter (G.Adj (Qs[i + 1][0]'p₂))).card + (i + 2) ≤ B.card)
    (hend : ∀ (t : ℕ) (ht : t < Qs.length), 1 ≤ t →
      (∀ h0 : 0 < Qs.length, 3 ≤ (Qs[0]'h0).length) →
      ∀ u ∈ Qs[t], (B.filter (G.Adj u)).card + (t + 2) ≤ B.card)
    (hQ0_ge3 : 3 ≤ (Qs[0]'hQs_pos).length) :
    ∀ (t : ℕ) (ht : t < Qs.length), 1 ≤ t → t + 2 ≤ m - 1 →
      ∀ (P₀ Pt : List V) (hp0 : 0 < P₀.length) (hpt : 0 < Pt.length),
        P₀.Nodup → (∀ x ∈ P₀, x ∈ Qs[0]'hQs_pos) → P₀.IsChain G.Adj →
        P₀[P₀.length - 1]'(Nat.sub_lt hp0 Nat.one_pos) =
          (Qs[0]'hQs_pos)[(Qs[0]'hQs_pos).length - 1]'(
            Nat.sub_lt (hprops _ (List.getElem_mem hQs_pos)).1 Nat.one_pos) →
        Pt.Nodup → (∀ x ∈ Pt, x ∈ Qs[t]'ht) → Pt.IsChain G.Adj →
        Pt[0]'hpt = (Qs[t]'ht)[0]'((hprops _ (List.getElem_mem ht)).1) →
        t + (P₀.length + (((Qs.take t).drop 1).map List.length).sum + Pt.length) = 2 * m - 3 →
        HasAnchoredPendantCycle G v (2 * m) k := by
  have _ := hm; have _ := hk; set h := k + m - 1; set L := 2 * m - 3
  set A : Finset V := G.neighborFinset v; set C : V → Finset V := fun y => A.filter (G.Adj y)
  intro t ht ht1 htm P₀ Pt hp0 hpt nd0 sub0 ch0 end0 ndt subt cht beg_t hlen_eq
  let mid := (Qs.take t).drop 1; let Ps : List (List V) := (P₀ :: mid) ++ [Pt]
  have hPslen : Ps.length = t + 1 := by
    simp [Ps, mid, List.length_take]; omega
  have hPs_get : ∀ (i : ℕ) (hi : i < t + 1),
      Ps[i]'(by omega) =
        if i = 0 then P₀ else if h : i = t then Pt else Qs[i]'(by omega) := by
    intro i hi; rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp [Ps]
    · by_cases hit : i = t
      · simp only [hit, show t ≠ 0 by omega, ↓reduceIte, ↓reduceDIte, Ps]
        rw [List.getElem_append_right (by simp [mid]; omega)]
        exact (show [Pt][t - (P₀ :: mid).length]'(by simp [mid]; omega) =
          [Pt][0]'(by simp) by congr 1; simp [mid]; omega)
      · simp only [show i ≠ 0 by omega, hit, ↓reduceIte, ↓reduceDIte, Ps]
        rw [List.getElem_append_left (by simp [mid]; omega)]
        have hk : (P₀ :: mid)[i]'(by simp [mid]; omega) =
            mid[i - 1]'(by simp [mid]; omega) := by
          cases i with
          | zero => omega
          | succ j => simp
        rw [hk]; simp only [mid, List.getElem_drop, List.getElem_take]; congr 1; omega
  have hPs_sub : ∀ (i : ℕ) (hi : i < t + 1), ∀ x ∈ Ps[i]'(by omega),
      x ∈ Qs[i]'(by omega) := by
    intro i hi x hx; rw [hPs_get i hi] at hx
    split_ifs at hx with h0' hit
    · subst h0'; exact sub0 x hx
    · subst hit; exact subt x hx
    · exact hx
  have hPs_ok : ∀ P ∈ Ps, 0 < P.length ∧ P.Nodup ∧ (∀ x ∈ P, x ∈ B) ∧ P.IsChain G.Adj := by
    intro P hP; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hP
    rw [hPs_get i (by omega)]
    split_ifs with h0' hit
    · exact ⟨hp0, nd0, fun x hx => (hprops _ (List.getElem_mem _)).2.2.1 x (sub0 x hx), ch0⟩
    · exact ⟨hpt, ndt, fun x hx => (hprops _ (List.getElem_mem _)).2.2.1 x (subt x hx), cht⟩
    · exact hprops _ (List.getElem_mem _)
  have hPs_pw : Ps.Pairwise (fun P₁ P₂ => Disjoint P₁.toFinset P₂.toFinset) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    have hdj := (List.pairwise_iff_getElem.mp hpw) i j (by omega) (by omega) hij
    exact Finset.disjoint_left.mpr fun x hx1 hx2 =>
      Finset.disjoint_left.mp hdj
        (List.mem_toFinset.mpr (hPs_sub i (by omega) x (List.mem_toFinset.mp hx1)))
        (List.mem_toFinset.mpr (hPs_sub j (by omega) x (List.mem_toFinset.mp hx2)))
  have hPs_last : ∀ (i : ℕ) (hi : i < t) (pi : 0 < (Ps[i]'(by omega)).length),
      (Ps[i]'(by omega))[(Ps[i]'(by omega)).length - 1]'(by omega) =
        (Qs[i]'(by omega))[(Qs[i]'(by omega)).length - 1]'
          (Nat.sub_lt (hprops _ (List.getElem_mem _)).1 Nat.one_pos) := by
    intro i hi pi; have heq := hPs_get i (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | hipos
    · simp only [↓reduceIte] at heq; simp [heq, end0]
    · simp only [show i ≠ 0 by omega, show i ≠ t by omega, ↓reduceIte, ↓reduceDIte] at heq
      simp [heq]
  have hPs_first : ∀ (i : ℕ) (hi : i < t) (pi : 0 < (Ps[i + 1]'(by omega)).length),
      (Ps[i + 1]'(by omega))[0]'pi =
        (Qs[i + 1]'(by omega))[0]'((hprops _ (List.getElem_mem _)).1) := by
    intro i hi pi; have heq := hPs_get (i + 1) (by omega)
    by_cases hit : i + 1 = t
    · subst hit; simp [heq, beg_t]
    · simp only [show i + 1 ≠ 0 by omega, hit, ↓reduceIte, ↓reduceDIte] at heq
      simp [heq]
  let Fmid (i : ℕ) : Finset V :=
    if hi : i < t then
      C ((Qs[i]'(by omega))[(Qs[i]'(by omega)).length - 1]'
          (Nat.sub_lt (hprops _ (List.getElem_mem _)).1 Nat.one_pos)) ∩
        C ((Qs[i + 1]'(by omega))[0]'((hprops _ (List.getElem_mem _)).1))
    else ∅
  let Flast : Finset V := C (Pt[Pt.length - 1]'(by omega))
  let Fs : List (Finset V) := C (P₀[0]'hp0) :: (((List.range t).map Fmid) ++ [Flast])
  have hFslen : Fs.length = t + 2 := by simp [Fs]
  have hFs_mid : ∀ (i : ℕ) (hi : i < t),
      Fs[i + 1]'(by rw [hFslen]; omega) = Fmid i := fun i hi => by
    simp only [Fs, List.getElem_cons_succ]
    rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hi),
      List.getElem_map, List.getElem_range]
  have hFs_end : ∀ (i : ℕ) (hi : i < Fs.length), i = t + 1 → Fs[i]'hi = Flast := by
    rintro _ hi rfl; simp only [Fs, List.getElem_cons_succ]
    rw [List.getElem_append_right (by simp)]; simp
  have hFs_card : ∀ (idx : ℕ) (hidx : idx < Fs.length),
      idx + 1 ≤ (Fs[idx]'hidx).card := by
    intro idx hidx; rcases idx with _ | idx
    · exact hC_pos _ ((hprops _ (List.getElem_mem _)).2.2.1 _ (sub0 _ (List.getElem_mem _)))
    · by_cases hlt : idx < t
      · rw [hFs_mid idx hlt]; simp only [Fmid, dif_pos hlt]
        exact hbridge _ ((hprops _ (List.getElem_mem _)).2.2.1 _ (List.getElem_mem _))
          _ ((hprops _ (List.getElem_mem _)).2.2.1 _ (List.getElem_mem _)) (idx + 2)
          (hBc ▸ hrot idx (by omega) ((hprops _ (List.getElem_mem _)).1)
            ((hprops _ (List.getElem_mem _)).1))
      · rw [hFs_end (idx + 1) hidx (by rw [hFslen] at hidx; omega)]; dsimp only [Flast, C]
        set ut := Pt[Pt.length - 1]'(by omega)
        have hut : ut ∈ Qs[t]'ht := subt ut (List.getElem_mem _)
        have hdb := hend t ht ht1 (fun _ => hQ0_ge3) ut hut; have hBc' : B.card = k + m - 1 := hBc
        rw [hBc'] at hdb; have hdg := hdegB ut ((hprops _ (List.getElem_mem _)).2.2.1 ut hut)
        have : idx = t := by rw [hFslen] at hidx; omega
        omega
  obtain ⟨as, haslen, hasnd, hasmem⟩ := exists_distinct_reps_list Fs hFs_card
  have hasA : ∀ a ∈ as, a ∈ A := by
    intro a ha; obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem ha
    have hm' := hasmem idx (haslen ▸ hidx); rcases idx with _ | idx
    · exact (Finset.mem_filter.mp hm').1
    · by_cases hlt : idx < t
      · rw [hFs_mid idx hlt] at hm'; simp only [Fmid, dif_pos hlt] at hm'
        exact (Finset.mem_filter.mp (Finset.mem_inter.mp hm').1).1
      · rw [hFs_end (idx + 1) (haslen ▸ hidx) (by rw [haslen, hFslen] at hidx; omega)] at hm'
        exact (Finset.mem_filter.mp hm').1
  obtain ⟨hMlen, hMmem, hMnd, hMch, hMends, hMhit⟩ :=
    concatBridged_props hAB Ps as (by omega) (by omega) hasnd hasA hPs_ok hPs_pw
      (fun p0 q0 => by
        have hm0 := hasmem 0 (by omega); have he0 : (Ps[0]'p0)[0]'q0 = P₀[0]'hp0 := by simp [Ps]
        rw [he0]; exact G.adj_symm (Finset.mem_filter.mp hm0).2)
      (fun i hi p₁ p₂ => by
        have hit' : i < t := by omega
        have hmi := hasmem (i + 1) (by omega)
        rw [hFs_mid i hit'] at hmi; simp only [Fmid, dif_pos hit'] at hmi
        obtain ⟨hl, hr⟩ := Finset.mem_inter.mp hmi; rw [hPs_last i hit' p₁, hPs_first i hit' p₂]
        exact ⟨(Finset.mem_filter.mp hl).2, G.adj_symm (Finset.mem_filter.mp hr).2⟩)
      (fun pl => by
        have hmt := hasmem (t + 1) (by omega)
        rw [hFs_end (t + 1) (by rw [hFslen]; omega) rfl] at hmt
        have hePt : Ps[Ps.length - 1]'(by omega) = Pt := by
          have h := hPs_get t (by omega)
          simp only [show t ≠ 0 by omega, ↓reduceIte, ↓reduceDIte] at h
          exact (show Ps[Ps.length - 1]'(by omega) = Ps[t]'(by omega) by congr 1; omega).trans h
        have hlast_eq : (Ps[Ps.length - 1]'(by omega))[(Ps[Ps.length - 1]'(by omega)).length -
            1]'(Nat.sub_lt pl Nat.one_pos) = Pt[Pt.length - 1]'(by omega) := by simp [hePt]
        rw [hlast_eq]; convert (Finset.mem_filter.mp hmt).2 using 2)
  set M := concatBridged as Ps; have hMpos : 0 < M.length := by rw [hMlen]; omega
  have hMtot : M.length + 1 = 2 * m := by
    have hPssum : (Ps.map List.length).sum =
        P₀.length + (((Qs.take t).drop 1).map List.length).sum + Pt.length := by
      simp [Ps, mid]; omega
    rw [hMlen, hPssum, haslen, hFslen]; omega
  exact anchored_of_path_around (r := m - 1) (by omega)
    (fun a ha => (G.mem_neighborFinset _ _).mp ha) (by rw [hAc]; omega)
    (M := M) hMtot hMnd
    (fun hvM => by
      rcases (hMmem v).mp hvM with ha | ⟨Q, hQ, hvQ⟩
      · exact hvA (hasA v ha)
      · exact hvB ((hPs_ok Q hQ).2.2.1 v hvQ))
    hMch
    (by rw [(hMends hMpos).1]; exact (G.mem_neighborFinset _ _).mp (hasA _
      (List.getElem_mem _)))
    (by rw [(hMends hMpos).2]
        exact G.adj_symm ((G.mem_neighborFinset _ _).mp (hasA _ (List.getElem_mem _))))
    (by rw [hMhit, haslen, hFslen]; exact htm)

private lemma balanced_one_color {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} (hm : 3 ≤ m) (hk : m - 1 ≤ k)
    (v : V) (hcard : Fintype.card V = 2 * (k + m - 1) + 1)
    (hreg : ∀ x : V, G.degree x = k + m - 1)
    (hdense : (k + m - 1) ^ 2 ≤
      2 * ∑ y ∈ (Finset.univ.erase v).filter (fun y => ¬ G.Adj v y),
        (((Finset.univ.erase v).filter (fun z => ¬ G.Adj v z)).filter (G.Adj y)).card) :
    HasAnchoredPendantCycle G v (2 * m) k := by
  set h := k + m - 1; have hh : 2 * m - 2 ≤ h := by omega
  set A : Finset V := G.neighborFinset v
  set B : Finset V := (Finset.univ.erase v).filter (fun y => ¬ G.Adj v y)
  have hAc : A.card = h := by rw [G.card_neighborFinset_eq_degree, hreg v]
  have hAeq : A = (Finset.univ.erase v).filter (G.Adj v) := by
    ext x; simp only [A, SimpleGraph.mem_neighborFinset, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, and_true]
    exact ⟨fun hx => ⟨(G.ne_of_adj hx).symm, hx⟩, And.right⟩
  have hBc : B.card = h := by
    have htot := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (G.Adj v)
    change ((Finset.univ.erase v).filter (G.Adj v)).card + B.card = _ at htot
    rw [← hAeq, hAc, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at htot
    omega
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun x hxA hxB =>
    (Finset.mem_filter.mp hxB).2 ((G.mem_neighborFinset _ _).mp hxA)
  have hvA : v ∉ A := fun g => G.loopless.irrefl v ((G.mem_neighborFinset _ _).mp g)
  have hvB : v ∉ B := fun g => (Finset.mem_erase.mp (Finset.mem_filter.mp g).1).1 rfl
  set C : V → Finset V := fun y => A.filter (G.Adj y)
  set dB : V → ℕ := fun y => (B.filter (G.Adj y)).card
  have hdegB : ∀ y ∈ B, dB y + (C y).card = h := fun y hy => by
    have hunion : B.filter (G.Adj y) ∪ A.filter (G.Adj y) = G.neighborFinset y := by
      ext z; simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset]
      refine ⟨fun g => g.elim And.right And.right, fun hyz => ?_⟩
      by_cases hvz : G.Adj v z
      · exact .inr ⟨(G.mem_neighborFinset _ _).mpr hvz, hyz⟩
      · have hne : z ≠ v := fun e => by subst e; exact (Finset.mem_filter.mp hy).2 (G.adj_symm hyz)
        exact .inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, Finset.mem_univ z⟩, hvz⟩, hyz⟩
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB.symm), hunion,
      G.card_neighborFinset_eq_degree, hreg y]
  have hdB_le : ∀ y ∈ B, dB y ≤ h - 1 := fun y hy => by
    have : B.filter (G.Adj y) ⊆ B.erase y := fun z hz =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm,
        (Finset.mem_filter.mp hz).1⟩
    exact (Finset.card_le_card this).trans (by rw [Finset.card_erase_of_mem hy, hBc])
  have hC_pos : ∀ y ∈ B, 1 ≤ (C y).card := fun y hy => by
    have := hdegB y hy; have := hdB_le y hy; omega
  have hbridge : ∀ x ∈ B, ∀ y ∈ B, ∀ s : ℕ, dB x + dB y + s ≤ h → s ≤ (C x ∩ C y).card := by
    intro x hx y hy s hs; have hcx := hdegB x hx; have hcy := hdegB y hy
    have hu : (C x ∪ C y).card ≤ h :=
      (Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
        (Finset.filter_subset _ _))).trans hAc.le
    have hiu := Finset.card_union_add_card_inter (C x) (C y); omega
  have hfull_adj : ∀ x ∈ B, dB x = h - 1 → ∀ y ∈ B, y ≠ x → G.Adj x y := by
    intro x hx hdx y hy hne
    have hsub : B.filter (G.Adj x) ⊆ B.erase x := fun z hz =>
      Finset.mem_erase.mpr ⟨(G.ne_of_adj (Finset.mem_filter.mp hz).2).symm,
        (Finset.mem_filter.mp hz).1⟩
    have heq := Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_erase_of_mem hx, hBc]; exact hdx.symm.le)
    exact (Finset.mem_filter.mp (heq ▸ Finset.mem_erase.mpr ⟨hne, hy⟩)).2
  have htwo_end : ∀ P : List V, ∀ hPl : P.length = 2 * m - 3, P.Nodup → (∀ y ∈ P, y ∈ B) →
      P.IsChain G.Adj →
      (2 ≤ (C (P[0]'(by omega))).card ∨ 2 ≤ (C (P[P.length - 1]'(by omega))).card) →
      HasAnchoredPendantCycle G v (2 * m) k := by
    intro P hPl hPnd hPB hPch hends
    have h2 : ∃ a₀ a₁ : V, a₀ ∈ C (P[0]'(by omega)) ∧ a₁ ∈ C (P[P.length - 1]'(by omega)) ∧
        a₀ ≠ a₁ := by
      rcases hends with hl2 | hr2
      · obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp (hC_pos _ (hPB _ (List.getElem_mem _)))
        have : 0 < ((C (P[0]'(by omega))).erase a₁).card := by
          by_cases hm' : a₁ ∈ C (P[0]'(by omega))
          · rw [Finset.card_erase_of_mem hm']; omega
          · rw [Finset.erase_eq_of_notMem hm']; omega
        obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp this
        exact ⟨a₀, a₁, Finset.mem_of_mem_erase ha₀, ha₁, (Finset.mem_erase.mp ha₀).1⟩
      · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hC_pos _ (hPB _ (List.getElem_mem _)))
        have : 0 < ((C (P[P.length - 1]'(by omega))).erase a₀).card := by
          by_cases hm' : a₀ ∈ C (P[P.length - 1]'(by omega))
          · rw [Finset.card_erase_of_mem hm']; omega
          · rw [Finset.erase_eq_of_notMem hm']; omega
        obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp this
        exact ⟨a₀, a₁, ha₀, Finset.mem_of_mem_erase ha₁, (Finset.mem_erase.mp ha₁).1.symm⟩
    obtain ⟨a₀, a₁, ha₀, ha₁, hne⟩ := h2; obtain ⟨ha₀A, ha₀P⟩ := Finset.mem_filter.mp ha₀
    obtain ⟨ha₁A, ha₁P⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨hlen, hmem, hnd, hch, hend, hhit⟩ :=
      concatBridged_props hAB [P] [a₀, a₁] (by simp) (by simp)
        (by simp [hne]) (fun a ha => by
          rcases by simpa using ha with rfl | rfl; exacts [ha₀A, ha₁A])
        (fun Q hQ => by obtain rfl := List.mem_singleton.mp hQ
                        exact ⟨by omega, hPnd, hPB, hPch⟩)
        (List.pairwise_singleton _ _)
        (fun _ _ => G.adj_symm ha₀P) (fun _ hi => by simp at hi) (fun _ => ha₁P)
    set M := concatBridged [a₀, a₁] [P]; have hMpos : 0 < M.length := by rw [hlen]; simp
    refine anchored_of_path_around (r := m - 1) (by omega)
      (fun a ha => (G.mem_neighborFinset _ _).mp ha) (by rw [hAc]; omega)
      (M := M) (by rw [hlen]; simp [hPl]; omega) hnd
      (fun hvM => by
        rcases (hmem v).mp hvM with ha | ⟨Q, hQ, hvQ⟩
        · rcases by simpa using ha with rfl | rfl; exacts [hvA ha₀A, hvA ha₁A]
        · obtain rfl := List.mem_singleton.mp hQ; exact hvB (hPB v hvQ))
      hch (by rw [(hend hMpos).1]; exact (G.mem_neighborFinset _ _).mp ha₀A)
      (by rw [(hend hMpos).2]; exact G.adj_symm ((G.mem_neighborFinset _ _).mp ha₁A))
      (by rw [hhit]; simp; omega)
  by_cases hclique : ∀ y ∈ B, dB y = h - 1
  · obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp (show 0 < B.card by rw [hBc]; omega)
    obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (hC_pos y₀ hy₀)
    have ha₀A : a₀ ∈ A := (Finset.mem_filter.mp ha₀).1
    have hdiff : ∃ z ∈ B, z ≠ y₀ ∧ ∃ a₁ ∈ C z, a₁ ≠ a₀ := by
      by_contra hall; push Not at hall
      have hsub : insert v B ⊆ G.neighborFinset a₀ := by
        intro z hz; rcases Finset.mem_insert.mp hz with rfl | hzB
        · exact (G.mem_neighborFinset _ _).mpr (G.adj_symm ((G.mem_neighborFinset _ _).mp ha₀A))
        · rcases eq_or_ne z y₀ with rfl | hne
          · exact (G.mem_neighborFinset _ _).mpr (G.adj_symm (Finset.mem_filter.mp ha₀).2)
          · obtain ⟨a', ha'⟩ := Finset.card_pos.mp (hC_pos z hzB)
            have ea := hall z hzB hne a' ha'
            subst ea; exact (G.mem_neighborFinset _ _).mpr (G.adj_symm (Finset.mem_filter.mp
              ha').2)
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hvB, hBc, G.card_neighborFinset_eq_degree, hreg a₀] at hc
      omega
    obtain ⟨z₀, hz₀, hzy, a₁, ha₁, ha₁0⟩ := hdiff
    have hmidc : 2 * m - 5 ≤ ((B.erase y₀).erase z₀).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hzy, hz₀⟩),
        Finset.card_erase_of_mem hy₀, hBc]; omega
    obtain ⟨S, hSsub, hSc⟩ := Finset.exists_subset_card_eq hmidc; let Lmid := S.toList
    let P := (y₀ :: Lmid) ++ [z₀]
    have hPB : ∀ w ∈ P, w ∈ B := fun w hw => by
      simp only [P, Lmid, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        Finset.mem_toList] at hw
      rcases hw with (rfl | hwS) | rfl
      · exact hy₀
      · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hSsub hwS))
      · exact hz₀
    have hPnd : P.Nodup := List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨fun g => (Finset.mem_erase.mp (Finset.mem_of_mem_erase
          (hSsub (Finset.mem_toList.mp g)))).1 rfl, S.nodup_toList⟩,
       List.nodup_singleton z₀,
       fun x hx y hy e => by
         obtain rfl := List.mem_singleton.mp hy; subst e
         rcases List.mem_cons.mp hx with rfl | hxS
         · exact hzy.symm rfl
         · exact (Finset.mem_erase.mp (hSsub (Finset.mem_toList.mp hxS))).1 rfl⟩
    have hPch : P.IsChain G.Adj := by
      rw [List.isChain_iff_getElem]; intro i hi
      exact hfull_adj _ (hPB _ (List.getElem_mem _)) (hclique _ (hPB _ (List.getElem_mem _)))
        _ (hPB _ (List.getElem_mem _))
        (fun e => absurd (hPnd.getElem_inj_iff.mp e) (by omega))
    have hPl : P.length = 2 * m - 3 := by simp [P, Lmid, hSc]; omega
    obtain ⟨ha₀A', ha₀y⟩ := Finset.mem_filter.mp ha₀
    obtain ⟨ha₁A', ha₁z⟩ := Finset.mem_filter.mp ha₁
    obtain ⟨hlen, hmem, hnd, hch, hend, hhit⟩ :=
      concatBridged_props hAB [P] [a₀, a₁] (by simp) (by simp)
        (by simp [ha₁0.symm]) (fun a ha => by
          rcases by simpa using ha with rfl | rfl; exacts [ha₀A', ha₁A'])
        (fun Q hQ => by obtain rfl := List.mem_singleton.mp hQ
                        exact ⟨by omega, hPnd, hPB, hPch⟩)
        (List.pairwise_singleton _ _)
        (fun _ _ => G.adj_symm ha₀y) (fun _ hi => by simp at hi)
        (fun _ => by simpa [P] using ha₁z)
    set M := concatBridged [a₀, a₁] [P]; have hMpos : 0 < M.length := by rw [hlen]; simp
    exact anchored_of_path_around (r := m - 1) (by omega)
      (fun a ha => (G.mem_neighborFinset _ _).mp ha) (by rw [hAc]; omega)
      (M := M) (by rw [hlen]; simp [hPl]; omega) hnd
      (fun hvM => by
        rcases (hmem v).mp hvM with ha | ⟨Q, hQ, hvQ⟩
        · rcases by simpa using ha with rfl | rfl; exacts [hvA ha₀A', hvA ha₁A']
        · obtain rfl := List.mem_singleton.mp hQ; exact hvB (hPB v hvQ))
      hch (by rw [(hend hMpos).1]; exact (G.mem_neighborFinset _ _).mp ha₀A')
      (by rw [(hend hMpos).2]; exact G.adj_symm ((G.mem_neighborFinset _ _).mp ha₁A'))
      (by rw [hhit]; simp; omega)
  · push Not at hclique
    obtain ⟨u0, hu0B, hu0ne⟩ := hclique
    have hu0C : 2 ≤ (C u0).card := by
      have := hdegB u0 hu0B; have := hdB_le u0 hu0B; omega
    obtain ⟨Qs, hdec⟩ := exists_greedyPathDecomp G h B hBc
    obtain ⟨hprops, hsum, hpw, hrot, hend⟩ := greedyDecomp_deg_bounds hdec
    have hQs_pos : 0 < Qs.length := by
      rcases Qs with _ | _
      · simp [hBc] at hsum; omega
      · simp
    set L := 2 * m - 3; by_cases hlong : L ≤ (Qs[0]'hQs_pos).length
    · set Q₀ := Qs[0]'hQs_pos
      obtain ⟨_, hQ0nd, hQ0B, hQ0ch⟩ := hprops Q₀ (List.getElem_mem _); let P := Q₀.take L
      have hPl : P.length = L := List.length_take_of_le hlong
      have hPnd : P.Nodup := hQ0nd.sublist (List.take_sublist L Q₀)
      have hPB : ∀ y ∈ P, y ∈ B := fun y hy => hQ0B y (List.mem_of_mem_take hy)
      have hPch : P.IsChain G.Adj := isChain_take hQ0ch L
      by_cases hend2 : 2 ≤ (C (P[0]'(by omega))).card ∨ 2 ≤ (C (P[P.length - 1]'(by omega))).card
      · exact htwo_end P hPl hPnd hPB hPch hend2
      · push Not at hend2
        have hd0 : dB (P[0]'(by omega)) = h - 1 := by
          have h1 := hdegB (P[0]'(by omega)) (hPB _ (List.getElem_mem _))
          have h2 := hC_pos (P[0]'(by omega)) (hPB _ (List.getElem_mem _)); omega
        have hdl : dB (P[P.length - 1]'(by omega)) = h - 1 := by
          have h1 := hdegB (P[P.length - 1]'(by omega)) (hPB _ (List.getElem_mem _))
          have h2 := hC_pos (P[P.length - 1]'(by omega)) (hPB _ (List.getElem_mem _)); omega
        by_cases huP : u0 ∈ P
        · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem huP
          have hj0 : 0 < j := by
            by_contra h0
            have ej : P[j]'hj = P[0]'(by omega) := by congr 1; omega
            rw [ej] at hu0C; have := hdegB (P[0]'(by omega)) (hPB _ (List.getElem_mem _)); omega
          have hjl : j < P.length - 1 := by
            by_contra hl
            have ej : P[j]'hj = P[P.length - 1]'(by omega) := by congr 1; omega
            rw [ej] at hu0C
            have := hdegB (P[P.length - 1]'(by omega)) (hPB _ (List.getElem_mem _)); omega
          let P' := P.drop j ++ P.take j
          have hnd12 : (P.take j ++ P.drop j).Nodup := (List.take_append_drop j P).symm ▸ hPnd
          obtain ⟨nd1, nd2, dj12⟩ := List.nodup_append.mp hnd12
          have hP'nd : P'.Nodup := List.nodup_append.mpr
            ⟨nd2, nd1, fun a ha b hb e => dj12 b hb a ha e.symm⟩
          have hP'l : P'.length = L := by
            simp only [P', List.length_append, List.length_drop, List.length_take]; omega
          have hP'B : ∀ y ∈ P', y ∈ B := fun y hy =>
            (List.mem_append.mp hy).elim (fun g => hPB y (List.mem_of_mem_drop g))
              fun g => hPB y (List.mem_of_mem_take g)
          have hP'ch : P'.IsChain G.Adj :=
            isChain_two_append (isChain_drop hPch j) (isChain_take hPch j) fun p₁ p₂ => by
              have el : (P.drop j)[(P.drop j).length - 1]'(
                by omega) = P[P.length - 1]'(by omega) := by
                simp only [List.length_drop, List.getElem_drop]; congr 1; omega
              have er : (P.take j)[0]'p₂ = P[0]'(by omega) := List.getElem_take; rw [el, er]
              exact hfull_adj _ (hPB _ (List.getElem_mem _)) hdl _ (hPB _ (List.getElem_mem _))
                (fun e => absurd (hPnd.getElem_inj_iff.mp e) (by omega))
          refine htwo_end P' hP'l hP'nd hP'B hP'ch (.inl ?_)
          have e0 : P'[0]'(by omega) = P[j]'hj := by
            rw [List.getElem_append_left (by simp [List.length_drop]; omega), List.getElem_drop]
            simp
          rwa [e0]
        · let P' := u0 :: P.take (L - 1)
          have hP'l : P'.length = L := by simp [P', List.length_take, hPl]; omega
          have hP'nd : P'.Nodup := List.nodup_cons.mpr
            ⟨fun g => huP (List.mem_of_mem_take g), hPnd.sublist (List.take_sublist _ P)⟩
          have hP'B : ∀ y ∈ P', y ∈ B := fun y hy =>
            (List.mem_cons.mp hy).elim (· ▸ hu0B) fun g => hPB y (List.mem_of_mem_take g)
          have hP'ch : P'.IsChain G.Adj :=
            isChain_two_append (l₁ := [u0]) (List.isChain_singleton u0)
              (isChain_take hPch (L - 1)) fun _ p₂ => by
                simp only [List.getElem_take]
                exact G.adj_symm (hfull_adj _ (hPB _ (List.getElem_mem _)) hd0 u0 hu0B
                  (fun e => huP (e ▸ List.getElem_mem _)))
          exact htwo_end P' hP'l hP'nd hP'B hP'ch (.inl hu0C)
    · have hQ0lt : (Qs[0]'hQs_pos).length < L := by omega
      have gUncons : ∀ {R' : Finset V} {Ps : List (List V)}, IsGreedyPathDecomp G R' Ps →
          ∀ hp : 0 < Ps.length,
            0 < (Ps[0]'hp).length ∧ (Ps[0]'hp).Nodup ∧ (∀ x ∈ Ps[0]'hp, x ∈ R') ∧
              (Ps[0]'hp).IsChain G.Adj ∧
              (∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ R') → P.IsChain G.Adj →
                P.length ≤ (Ps[0]'hp).length) ∧
              IsGreedyPathDecomp G (R' \ (Ps[0]'hp).toFinset) (Ps.drop 1) := by
        intro R' Ps hg hp; cases hg with
        | nil => simp at hp
        | cons h1 h2 h3 h4 h5 h6 => exact ⟨h1, h2, h3, h4, h5, h6⟩
      have hQ0_max : ∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ B) → P.IsChain G.Adj →
          P.length ≤ (Qs[0]'hQs_pos).length := (gUncons hdec hQs_pos).2.2.2.2.1
      have hQ0_ge3 : 3 ≤ (Qs[0]'hQs_pos).length := by
        by_contra hlt3
        have hdle1 : ∀ y ∈ B, dB y ≤ 1 := by
          intro y hy; by_contra hgt
          obtain ⟨z₁, hz₁, z₂, hz₂, hne⟩ :=
            Finset.one_lt_card.mp (show 1 < dB y by omega)
          obtain ⟨hz₁B, hyz₁⟩ := Finset.mem_filter.mp hz₁
          obtain ⟨hz₂B, hyz₂⟩ := Finset.mem_filter.mp hz₂
          have hle := hQ0_max [z₁, y, z₂]
            (by simp [hne, (G.ne_of_adj hyz₁).symm, G.ne_of_adj hyz₂])
            (fun w hw => by rcases by simpa using hw with rfl | rfl | rfl; exacts [hz₁B, hy, hz₂B])
            (by simp [G.adj_symm hyz₁, hyz₂])
          simp at hle; omega
        have hsum_le : ∑ y ∈ B, dB y ≤ h :=
          (Finset.sum_le_sum fun y hy => hdle1 y hy).trans (by simp [hBc])
        have : h ^ 2 ≤ 2 * h := hdense.trans (Nat.mul_le_mul_left 2 hsum_le)
        have : 4 ≤ h := by omega
        have : 4 * h ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right h (by omega)
        omega
      have hm4 : 4 ≤ m := by omega
      have hh6 : 6 ≤ h := by omega
      have hQ01 : 4 ≤ (Qs[0]'hQs_pos).length ∨
          ∀ h1 : 1 < Qs.length, 2 ≤ (Qs[1]'h1).length := by
        by_cases h4 : 4 ≤ (Qs[0]'hQs_pos).length
        · exact .inl h4
        · right; intro h1; by_contra hlt2
          have hQ0_eq3 : (Qs[0]'hQs_pos).length = 3 := by omega
          obtain ⟨hp0, hnd0, hsub0, hch0, hmax0, htl0⟩ := gUncons hdec hQs_pos
          set Q₀ := Qs[0]'hQs_pos; set Qs' := Qs.drop 1
          have h1' : 0 < Qs'.length := by simp [Qs']; omega
          have hQ1_eq1 : (Qs'[0]'h1').length = 1 := by
            have hq1p := (gUncons htl0 h1').1; have he1 : Qs'[0]'h1' = Qs[1]'h1 := by simp [Qs']
            rw [he1] at hq1p ⊢; omega
          have hQ1_max : ∀ P : List V, P.Nodup → (∀ x ∈ P, x ∈ B \ Q₀.toFinset) →
              P.IsChain G.Adj → P.length ≤ 1 := fun P a b c =>
            ((gUncons htl0 h1').2.2.2.2.1 P a b c).trans hQ1_eq1.le
          cases (rfl : Q₀ = Q₀) with
          | refl =>
            have hoff1 : ∀ y ∈ B \ Q₀.toFinset, dB y ≤ 1 := by
              intro y hy; obtain ⟨hyB, hyQ⟩ := Finset.mem_sdiff.mp hy
              have hq1 := (max_path_off_deg hp0 hnd0 hsub0 hch0 hmax0 hyB
                (fun g => hyQ (List.mem_toFinset.mpr g))).2.2
              have hr0 : ((B \ Q₀.toFinset).filter (G.Adj y)).card = 0 := by
                refine Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun z hz =>
                  ?_)
                obtain ⟨hzR, hyz⟩ := Finset.mem_filter.mp hz
                have hle := hQ1_max [y, z] (by simp [G.ne_of_adj hyz])
                  (fun w hw => by rcases by simpa using hw with rfl | rfl; exacts [hy, hzR])
                  (by simp [hyz])
                simp at hle
              have hQR : Q₀.toFinset ⊆ B := fun w hw => hsub0 w (List.mem_toFinset.mp hw)
              have hsp : dB y = (Q₀.toFinset.filter (G.Adj y)).card +
                  ((B \ Q₀.toFinset).filter (G.Adj y)).card := by
                rw [← Finset.card_union_of_disjoint
                  (Finset.disjoint_filter_filter disjoint_sdiff_self_right),
                  ← Finset.filter_union, Finset.union_sdiff_of_subset hQR]
              omega
            have hQR : Q₀.toFinset ⊆ B := fun w hw => hsub0 w (List.mem_toFinset.mp hw)
            have hQ0c : Q₀.toFinset.card = 3 := by
              rw [List.toFinset_card_of_nodup hnd0]; simpa using hQ0_eq3
            have hends0 : ∀ e ∈ ({Q₀[0]'hp0, Q₀[2]'(by omega)} : Finset V),
                dB e ≤ 2 := by
              intro e he
              have hno : ∀ z ∈ B \ Q₀.toFinset, ¬ G.Adj e z := fun z hz hez => by
                obtain ⟨hzB, hzQ⟩ := Finset.mem_sdiff.mp hz
                obtain ⟨hn0, hnl, _⟩ := max_path_off_deg hp0 hnd0 hsub0 hch0 hmax0 hzB
                  (fun g => hzQ (List.mem_toFinset.mpr g))
                rcases by simpa using he with rfl | rfl
                · exact hn0 (G.adj_symm hez)
                · exact hnl (by convert G.adj_symm hez using 2; omega)
              have hsub' : B.filter (G.Adj e) ⊆ Q₀.toFinset.erase e := by
                intro z hz; obtain ⟨hzB, hez⟩ := Finset.mem_filter.mp hz
                refine Finset.mem_erase.mpr ⟨(G.ne_of_adj hez).symm, ?_⟩
                by_contra hzQ; exact hno z (Finset.mem_sdiff.mpr ⟨hzB, hzQ⟩) hez
              have heQ : e ∈ Q₀.toFinset := by
                rcases by simpa using he with rfl | rfl <;>
                  exact List.mem_toFinset.mpr (List.getElem_mem _)
              exact (Finset.card_le_card hsub').trans
                (by rw [Finset.card_erase_of_mem heQ, hQ0c])
            have hsumQ : ∑ y ∈ Q₀.toFinset, dB y ≤ 2 + 2 + (h - 1) := by
              have hQeq : Q₀.toFinset = {Q₀[0]'hp0, Q₀[1]'(by omega),
                  Q₀[2]'(by omega)} := by
                ext w; simp only [List.mem_toFinset, List.mem_iff_getElem, Finset.mem_insert,
                  Finset.mem_singleton]
                exact ⟨fun ⟨i, hi, e⟩ => by
                    rcases i with _ | _ | _ | i
                    · exact .inl e.symm
                    · exact .inr (.inl e.symm)
                    · exact .inr (.inr e.symm)
                    · omega,
                  fun g => g.elim (fun e => ⟨0, by omega, e.symm⟩)
                    (·.elim (fun e => ⟨1, by omega, e.symm⟩) fun e => ⟨2, by omega, e.symm⟩)⟩
              have hn01 : Q₀[0]'hp0 ≠ Q₀[1]'(by omega) := fun e =>
                absurd (hnd0.getElem_inj_iff.mp e) (by omega)
              have hn02 : Q₀[0]'hp0 ≠ Q₀[2]'(by omega) := fun e =>
                absurd (hnd0.getElem_inj_iff.mp e) (by omega)
              have hn12 : Q₀[1]'(by omega) ≠
                  Q₀[2]'(by omega) := fun e =>
                absurd (hnd0.getElem_inj_iff.mp e) (by omega)
              rw [hQeq, Finset.sum_insert (by simp [hn01, hn02]),
                Finset.sum_insert (by simp [hn12]), Finset.sum_singleton]
              have h0le := hends0 (Q₀[0]'hp0) (by simp)
              have h2le := hends0 (Q₀[2]'(by omega)) (by simp)
              have h1le := hdB_le (Q₀[1]'(by omega))
                (hsub0 _ (List.getElem_mem _))
              omega
            have hsumR : ∑ y ∈ B \ Q₀.toFinset, dB y ≤ h - 3 :=
              (Finset.sum_le_sum fun y hy => hoff1 y hy).trans (by
                have := Finset.card_sdiff_add_card_inter B Q₀.toFinset
                rw [Finset.inter_eq_right.mpr hQR, hQ0c, hBc] at this; simp; omega)
            have htot : ∑ y ∈ B, dB y ≤ 2 * h := by
              rw [← Finset.union_sdiff_of_subset hQR,
                Finset.sum_union disjoint_sdiff_self_right]
              omega
            have : h ^ 2 ≤ 4 * h := hdense.trans ((Nat.mul_le_mul_left 2 htot).trans (by omega))
            have : 6 * h ≤ h ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right h hh6
            omega
      have hfinish := balanced_finish hm hk v hAc hBc hAB hvA hvB hdegB hC_pos hbridge hQs_pos
        hprops hpw hrot hend hQ0_ge3
      have hmid_ge : ∀ t : ℕ, t ≤ Qs.length →
          t - 1 ≤ (((Qs.take t).drop 1).map List.length).sum := by
        intro t ht
        have hall1 : ∀ x ∈ ((Qs.take t).drop 1).map List.length, 1 ≤ x := by
          intro x hx; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
          exact (hprops Q (List.mem_of_mem_take (List.mem_of_mem_drop hQ))).1
        have hle := List.length_le_sum_of_one_le _ hall1
        simp only [List.length_map, List.length_drop, List.length_take, Nat.min_eq_left ht] at hle
        exact hle
      have htake_split : ∀ t : ℕ, 1 ≤ t → t ≤ Qs.length →
          ((Qs.take t).map List.length).sum =
            (Qs[0]'hQs_pos).length + (((Qs.take t).drop 1).map List.length).sum := by
        intro t ht1 htle; rcases Qs with _ | ⟨Q₀, rest⟩
        · cases hQs_pos
        · rcases t with _ | t
          · omega
          · simp
      rcases prefix_window_split Qs (fun Q hQ => (hprops Q hQ).1) L (fun _ => hQ0lt)
        (by rw [hsum]; omega) with ⟨t, r, ht, ht1, hr1, hrle, heq⟩ | ⟨t, ht1, ht, heq⟩
      · have hsp := htake_split t ht1 (by omega)
        have hmg := hmid_ge t (by omega); have htm : t + 2 ≤ m - 1 := by omega
        obtain ⟨hQtpos, hQtnd, _, hQtch⟩ := hprops (Qs[t]'ht) (List.getElem_mem _)
        obtain ⟨_, hQ0nd, _, hQ0ch⟩ := hprops (Qs[0]'hQs_pos) (List.getElem_mem _)
        exact hfinish t ht ht1 htm (Qs[0]'hQs_pos) ((Qs[t]'ht).take r) (by omega)
          (by rw [List.length_take]; omega) hQ0nd (fun _ hx => hx) hQ0ch rfl
          (hQtnd.sublist (List.take_sublist _ _)) (fun _ hx => List.mem_of_mem_take hx)
          (isChain_take hQtch r) List.getElem_take
          (by rw [List.length_take_of_le hrle]; omega)
      · have hsp := htake_split t ht1 (by omega)
        have htm : t + 2 ≤ m - 1 := by
          rcases eq_or_lt_of_le ht1 with rfl | ht2
          · omega
          · rcases hQ01 with h4 | h12
            · have := hmid_ge t (by omega); omega
            · have h1lt : 1 < Qs.length := by omega
              have h2 := h12 h1lt
              have hge2 : t ≤ (((Qs.take t).drop 1).map List.length).sum := by
                rcases Qs with _ | ⟨Q₀, _ | ⟨Q₁, rest⟩⟩
                · simp at h1lt
                · simp at h1lt
                · obtain ⟨_ | _ | u, rfl⟩ : ∃ u, t = u := ⟨t, rfl⟩
                  · omega
                  · omega
                  · simp only [List.take_succ_cons, List.drop_succ_cons, List.drop_zero,
                      List.map_cons, List.sum_cons]
                    simp only [List.getElem_cons_succ, List.getElem_cons_zero] at h2
                    have hall1 : ∀ x ∈ ((rest.take u).map List.length), 1 ≤ x := by
                      intro x hx; obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hx
                      exact (hprops Q (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                        (List.mem_of_mem_take hQ)))).1
                    have := List.length_le_sum_of_one_le _ hall1
                    simp only [List.length_map, List.length_take] at this
                    simp only [List.length_cons] at ht; omega
              omega
        obtain ⟨hQtpos, _, _, _⟩ := hprops (Qs[t]'ht) (List.getElem_mem _)
        obtain ⟨_, hQ0nd, _, hQ0ch⟩ := hprops (Qs[0]'hQs_pos) (List.getElem_mem _)
        exact hfinish t ht ht1 htm ((Qs[0]'hQs_pos).drop 1) [(Qs[t]'ht)[0]'hQtpos]
          (by simp; omega) (by simp)
          (hQ0nd.sublist (List.drop_sublist _ _)) (fun _ hx => List.mem_of_mem_drop hx)
          (isChain_drop hQ0ch 1)
          (by simp only [List.length_drop, List.getElem_drop]; congr 1; omega)
          (List.nodup_singleton _) (fun _ hx => (List.mem_singleton.mp hx) ▸ List.getElem_mem _)
          (List.isChain_singleton _) rfl
          (by have := (hprops (Qs[0]'hQs_pos) (List.getElem_mem _)).1
              simp only [List.length_drop, List.length_singleton]; omega)

/-- **Balanced Every-Vertex Theorem (Pillar 1)**: for every `m ≥ 3` and `k ≥ m - 1`, in every
`(k + m - 1)`-regular simple graph `G` on `2 * (k + m - 1) + 1` vertices, every vertex `v` is the
pendant hub of a monochromatic copy of `C_{2m}^k` (either in `G` or in `Gᶜ`). -/
theorem pendantCycle_balanced_anchored {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m k : ℕ}
    (hm : 3 ≤ m) (hk : m - 1 ≤ k) (hcard : Fintype.card V = 2 * (k + m - 1) + 1)
    (hreg : ∀ x : V, G.degree x = k + m - 1) (v : V) :
    HasAnchoredPendantCycle G v (2 * m) k ∨ HasAnchoredPendantCycle Gᶜ v (2 * m) k := by
  suffices ∀ [DecidableEq V],
      HasAnchoredPendantCycle G v (2 * m) k ∨ HasAnchoredPendantCycle Gᶜ v (2 * m) k from
    @this (Classical.typeDecidableEq V)
  intro _
  set h := k + m - 1
  have hregC : ∀ x : V, Gᶜ.degree x = h := fun x => by
    have := deg_add_compl G x; have := hreg x; omega
  let A : Finset V := (Finset.univ.erase v).filter (G.Adj v)
  let B : Finset V := (Finset.univ.erase v).filter (fun y => ¬ G.Adj v y)
  have hAeq : A = G.neighborFinset v := by
    ext x; simp only [A, Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      SimpleGraph.mem_neighborFinset]
    exact ⟨And.right, fun hx => ⟨(G.ne_of_adj hx).symm, hx⟩⟩
  have hAc : A.card = h := by rw [hAeq, G.card_neighborFinset_eq_degree, hreg v]
  have hBc : B.card = h := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ.erase v) (G.Adj v)
    change A.card + B.card = _ at this
    rw [hAc, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, hcard] at this; omega
  have hAB : Disjoint A B := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
  have hcross : (∑ y ∈ B, (A.filter (G.Adj y)).card) +
      (∑ x ∈ A, (B.filter (Gᶜ.Adj x)).card) = h ^ 2 := by
    have he1 : ∑ y ∈ B, (A.filter (G.Adj y)).card =
        ((A ×ˢ B).filter (fun p => G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product_right]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun x _ => by
        by_cases hxy : G.Adj x y
        · simp [hxy, G.adj_symm hxy]
        · have : ¬ G.Adj y x := fun g => hxy (G.adj_symm g)
          simp [hxy, this]
    have he2 : ∑ x ∈ A, (B.filter (Gᶜ.Adj x)).card =
        ((A ×ˢ B).filter (fun p => ¬ G.Adj p.1 p.2)).card := by
      rw [Finset.card_filter, Finset.sum_product]
      refine Finset.sum_congr rfl fun x hxA => ?_
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun y hyB => ?_
      have hne : x ≠ y := fun e => Finset.disjoint_left.mp hAB hxA (e ▸ hyB)
      simp [SimpleGraph.compl_adj, hne]
    rw [he1, he2, Finset.card_filter_add_card_filter_not, Finset.card_product,
      hAc, hBc, sq]
  have hsumB : (∑ y ∈ B, (B.filter (G.Adj y)).card) +
      (∑ y ∈ B, (A.filter (G.Adj y)).card) = h ^ 2 := by
    rw [← Finset.sum_add_distrib, show ∑ y ∈ B, ((B.filter (G.Adj y)).card +
        (A.filter (G.Adj y)).card) = ∑ _y ∈ B, h from Finset.sum_congr rfl fun y hy => by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB.symm),
        show B.filter (G.Adj y) ∪ A.filter (G.Adj y) = G.neighborFinset y by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset, A, B]
          refine ⟨fun g => g.elim And.right And.right, fun hyz => ?_⟩
          by_cases hvz : G.Adj v z
          · exact .inr ⟨⟨(G.ne_of_adj hvz).symm, hvz⟩, hyz⟩
          · exact .inl ⟨⟨fun e => (Finset.mem_filter.mp hy).2 (e ▸ G.adj_symm hyz), hvz⟩, hyz⟩,
        G.card_neighborFinset_eq_degree, hreg y],
      Finset.sum_const, hBc, smul_eq_mul, sq]
  have hsumA : (∑ x ∈ A, (A.filter (Gᶜ.Adj x)).card) +
      (∑ x ∈ A, (B.filter (Gᶜ.Adj x)).card) = h ^ 2 := by
    rw [← Finset.sum_add_distrib, show ∑ x ∈ A, ((A.filter (Gᶜ.Adj x)).card +
        (B.filter (Gᶜ.Adj x)).card) = ∑ _x ∈ A, h from Finset.sum_congr rfl fun x hx => by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hAB),
        show A.filter (Gᶜ.Adj x) ∪ B.filter (Gᶜ.Adj x) = Gᶜ.neighborFinset x by
          ext z; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
            Finset.mem_univ, and_true, SimpleGraph.mem_neighborFinset, A, B]
          refine ⟨fun g => g.elim And.right And.right, fun hxz => ?_⟩
          by_cases hvz : G.Adj v z
          · exact .inl ⟨⟨(G.ne_of_adj hvz).symm, hvz⟩, hxz⟩
          · have hzv : z ≠ v := fun e => by
              subst e; exact ((SimpleGraph.compl_adj _ _ _).mp hxz).2 (G.adj_symm
                (Finset.mem_filter.mp hx).2)
            exact .inr ⟨⟨hzv, hvz⟩, hxz⟩,
        Gᶜ.card_neighborFinset_eq_degree, hregC x],
      Finset.sum_const, hAc, smul_eq_mul, sq]
  have htot : (∑ y ∈ B, (B.filter (G.Adj y)).card) +
      (∑ x ∈ A, (A.filter (Gᶜ.Adj x)).card) = h ^ 2 := by omega
  by_cases hB : h ^ 2 ≤ 2 * ∑ y ∈ B, (B.filter (G.Adj y)).card
  · exact .inl (balanced_one_color hm hk v hcard hreg hB)
  · have hA_eq_compl : (Finset.univ.erase v).filter (fun y => ¬ Gᶜ.Adj v y) = A := by
      ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
        SimpleGraph.compl_adj, A]
      exact ⟨fun ⟨hne, h⟩ => ⟨hne, Classical.not_not.mp (fun g => h ⟨hne.symm, g⟩)⟩,
        fun ⟨hne, h⟩ => ⟨hne, fun ⟨_, g⟩ => g h⟩⟩
    refine .inr (balanced_one_color (G := Gᶜ) hm hk v hcard hregC ?_)
    have heq' : ∑ y ∈ (Finset.univ.erase v).filter (fun y => ¬ Gᶜ.Adj v y),
        (((Finset.univ.erase v).filter (fun z => ¬ Gᶜ.Adj v z)).filter (Gᶜ.Adj y)).card =
        ∑ x ∈ A, (A.filter (Gᶜ.Adj x)).card := by rw [hA_eq_compl]
    change h ^ 2 ≤ 2 * _; rw [heq']; omega

private lemma leftPath_of_lists {V : Type*} {G : SimpleGraph V} {L M : Finset V} {m : ℕ}
    {as bs : List V} (ha : m ≤ as.length) (hb : m - 1 ≤ bs.length)
    (hand : as.Nodup) (hbnd : bs.Nodup)
    (haL : ∀ x ∈ as, x ∈ L) (hbM : ∀ y ∈ bs, y ∈ M)
    (hadj1 : ∀ (j : ℕ) (hj : j < m - 1), G.Adj (as[j]'(by omega)) (bs[j]'(by omega)))
    (hadj2 : ∀ (j : ℕ) (hj : j < m - 1), G.Adj (bs[j]'(by omega)) (as[j + 1]'(by omega))) :
    HasBipartiteLeftPath G L M m :=
  ⟨⟨fun i => as[i.1]'(by omega),
      fun i j e => Fin.ext (hand.getElem_inj_iff.mp e)⟩,
   ⟨fun j => bs[j.1]'(by omega),
      fun i j e => Fin.ext (hbnd.getElem_inj_iff.mp e)⟩,
   fun i => haL _ (List.getElem_mem _),
   fun j => hbM _ (List.getElem_mem _),
   fun i j hij => by
     change G.Adj (as[i.1]'(by omega)) (bs[j.1]'(by omega)); rcases hij with h1 | h2
     · convert hadj1 j.1 j.2 using 2
     · convert G.adj_symm (hadj2 j.1 j.2) using 2⟩

private lemma evenCycle_of_lists {V : Type*} {H : SimpleGraph V} {L M : Finset V} {m : ℕ}
    (hm : 1 ≤ m) {as bs : List V} (ha : as.length = m) (hb : bs.length = m)
    (hand : as.Nodup) (hbnd : bs.Nodup)
    (haL : ∀ x ∈ as, x ∈ L) (hbM : ∀ y ∈ bs, y ∈ M)
    (hadj1 : ∀ (j : ℕ) (hj : j < m), H.Adj (as[j]'(by omega)) (bs[j]'(by omega)))
    (hadj2 : ∀ (j : ℕ) (hj : j < m),
      H.Adj (bs[j]'(by omega)) (as[(j + 1) % m]'(by have := Nat.mod_lt (j + 1) hm; omega))) :
    HasBipartiteEvenCycle H L M m :=
  ⟨⟨fun i => as[i.1]'(by omega),
      fun i j e => Fin.ext (hand.getElem_inj_iff.mp e)⟩,
   ⟨fun j => bs[j.1]'(by omega),
      fun i j e => Fin.ext (hbnd.getElem_inj_iff.mp e)⟩,
   fun i => haL _ (List.getElem_mem _),
   fun j => hbM _ (List.getElem_mem _),
   fun i j hij => by
     change H.Adj (as[i.1]'(by omega)) (bs[j.1]'(by omega)); rcases hij with h1 | h2
     · convert hadj1 j.1 j.2 using 2; exact h1.symm
     · convert H.adj_symm (hadj2 j.1 j.2) using 2; exact h2.symm⟩

private lemma leftPath_of_biclique {V : Type*} {G : SimpleGraph V} {L M A B : Finset V} {m : ℕ}
    (hAL : A ⊆ L) (hBM : B ⊆ M) (hAc : m ≤ A.card) (hBc : m - 1 ≤ B.card)
    (hadj : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b) :
    HasBipartiteLeftPath G L M m :=
  leftPath_of_lists (as := A.toList) (bs := B.toList)
    (by simpa using hAc) (by simpa using hBc) A.nodup_toList B.nodup_toList
    (fun _ h => hAL (Finset.mem_toList.mp h)) (fun _ h => hBM (Finset.mem_toList.mp h))
    (fun _ _ => hadj _ (Finset.mem_toList.mp (List.getElem_mem _))
      _ (Finset.mem_toList.mp (List.getElem_mem _)))
    (fun _ _ => G.adj_symm (hadj _ (Finset.mem_toList.mp (List.getElem_mem _))
      _ (Finset.mem_toList.mp (List.getElem_mem _))))

private lemma evenCycle_of_almost_biclique {V : Type*} {H : SimpleGraph V}
    {L M A A₀ B B' : Finset V} {m : ℕ} (hm : 2 ≤ m)
    (hAL : A ⊆ L) (hA₀ : A₀ ⊆ A) (hBM : B ⊆ M) (hB' : B' ⊆ B)
    (hAc : m ≤ A.card) (hA₀c : 2 ≤ A₀.card) (hB'c : m - 1 ≤ B'.card) (hBc : m ≤ B.card)
    (hadj1 : ∀ a ∈ A, ∀ b ∈ B', H.Adj a b)
    (hadj2 : ∀ a ∈ A₀, ∀ b ∈ B, H.Adj a b) :
    HasBipartiteEvenCycle H L M m := by
  classical
  by_cases hfull : m ≤ B'.card
  · obtain ⟨As, hAs, hAsc⟩ := Finset.exists_subset_card_eq hAc
    obtain ⟨Bs, hBs, hBsc⟩ := Finset.exists_subset_card_eq hfull
    exact evenCycle_of_lists (by omega) (as := As.toList) (bs := Bs.toList)
      (by simp [hAsc]) (by simp [hBsc]) As.nodup_toList Bs.nodup_toList
      (fun _ h => hAL (hAs (Finset.mem_toList.mp h)))
      (fun _ h => hBM (hB' (hBs (Finset.mem_toList.mp h))))
      (fun _ _ => hadj1 _ (hAs (Finset.mem_toList.mp (List.getElem_mem _)))
        _ (hBs (Finset.mem_toList.mp (List.getElem_mem _))))
      (fun j hj => H.adj_symm (hadj1 (As.toList[(j + 1) % m]'(by
          have := Nat.mod_lt (j + 1) (show 0 < m by omega); simp [hAsc]; omega))
        (hAs (Finset.mem_toList.mp (List.getElem_mem _)))
        (Bs.toList[j]'(by simp [hBsc]; omega))
        (hBs (Finset.mem_toList.mp (List.getElem_mem _)))))
  · have hB'eq : B'.card = m - 1 := by omega
    obtain ⟨y, hy⟩ := Finset.card_pos.mp (show 0 < (B \ B').card by
      have := Finset.card_sdiff_add_card_inter B B'
      rw [Finset.inter_eq_right.mpr hB', hB'eq] at this; omega)
    obtain ⟨hyB, hyB'⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨x₀, hx₀, x₁, hx₁, hxne⟩ := Finset.one_lt_card.mp (by omega : 1 < A₀.card)
    have hrem : m - 2 ≤ ((A.erase x₀).erase x₁).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxne.symm, hA₀ hx₁⟩),
        Finset.card_erase_of_mem (hA₀ hx₀)]; omega
    obtain ⟨Ar, hAr, hArc⟩ := Finset.exists_subset_card_eq hrem
    let as : List V := x₀ :: x₁ :: Ar.toList; let bs : List V := y :: B'.toList
    have haslen : as.length = m := by simp [as, hArc]; omega
    have hbslen : bs.length = m := by simp [bs, hB'eq]; omega
    have hasnd : as.Nodup := List.nodup_cons.mpr
      ⟨fun g => by rcases List.mem_cons.mp g with h | h
                   · exact hxne h
                   · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase
                       (hAr (Finset.mem_toList.mp h)))).1 rfl,
       List.nodup_cons.mpr
         ⟨fun g => (Finset.mem_erase.mp (hAr (Finset.mem_toList.mp g))).1 rfl, Ar.nodup_toList⟩⟩
    have hbsnd : bs.Nodup := List.nodup_cons.mpr
      ⟨fun g => hyB' (Finset.mem_toList.mp g), B'.nodup_toList⟩
    have hasA : ∀ z ∈ as, z ∈ A := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hA₀ hx₀
      · rcases List.mem_cons.mp hz with rfl | hz
        · exact hA₀ hx₁
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hAr (Finset.mem_toList.mp hz)))
    refine evenCycle_of_lists (by omega) haslen hbslen hasnd hbsnd
      (fun z hz => hAL (hasA z hz))
      (fun w hw => (List.mem_cons.mp hw).elim (· ▸ hBM hyB)
        fun g => hBM (hB' (Finset.mem_toList.mp g)))
      (fun j hj => ?_) (fun j hj => ?_)
    · rcases j with _ | j
      · exact hadj2 x₀ hx₀ y hyB
      · exact hadj1 _ (hasA _ (List.getElem_mem _))
          _ (Finset.mem_toList.mp (List.getElem_mem (by simp [hB'eq]; omega)))
    · rcases j with _ | j
      · have ea : as[(0 + 1) % m]'(by
            have := Nat.mod_lt 1 (show 0 < m by omega); rw [haslen]; omega) =
              as[1]'(by rw [haslen]; omega) := by
          congr 1; exact Nat.mod_eq_of_lt (by omega)
        rw [ea]; exact H.adj_symm (hadj2 x₁ hx₁ y hyB)
      · exact H.adj_symm (hadj1 _ (hasA _ (List.getElem_mem _))
          _ (Finset.mem_toList.mp (List.getElem_mem (by simp [hB'eq]; omega))))

private lemma evenCycle_symm {V : Type*} {H : SimpleGraph V} {L M : Finset V} {m : ℕ}
    (hm : 1 ≤ m) (h : HasBipartiteEvenCycle H M L m) : HasBipartiteEvenCycle H L M m := by
  obtain ⟨b, a, hbM, haL, hadj⟩ := h
  let rev : Fin m ↪ Fin m := ⟨fun i => ⟨m - 1 - i.1, by omega⟩, fun i j e => Fin.ext (by
    have hfe := Fin.mk.inj e; omega)⟩
  refine ⟨rev.trans a, rev.trans b, fun _ => haL _, fun _ => hbM _, fun i j hij => H.adj_symm ?_⟩
  refine hadj (rev j) (rev i) ?_
  rcases hij with h1 | h2
  · left; exact congrArg (m - 1 - ·) h1.symm
  · right; change (m - 1 - i.1 + 1) % m = m - 1 - j.1
    have hjlt := j.2; rw [← h2]
    by_cases hlt : j.1 + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, show m - 1 - (j.1 + 1) + 1 = m - 1 - j.1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    · rw [show j.1 + 1 = m by omega, Nat.mod_self, show m - 1 - 0 + 1 = m by omega, Nat.mod_self]
      omega

private lemma evenCycle_of_two_biclique_bridges {V : Type*} {H : SimpleGraph V}
    {L M A₁ A₂ B₁ B₂ : Finset V} {m r s : ℕ} (hr : 1 ≤ r) (hs : 1 ≤ s) (hrs : r + s = m)
    (hA₁ : A₁ ⊆ L) (hA₂ : A₂ ⊆ L) (hAd : Disjoint A₁ A₂)
    (hB₁ : B₁ ⊆ M) (hB₂ : B₂ ⊆ M) (hBd : Disjoint B₁ B₂)
    (hc1 : r ≤ A₁.card ∧ r ≤ B₁.card) (hc2 : s ≤ A₂.card ∧ s ≤ B₂.card)
    (hadj1 : ∀ a ∈ A₁, ∀ b ∈ B₁, H.Adj a b) (hadj2 : ∀ a ∈ A₂, ∀ b ∈ B₂, H.Adj a b)
    {x₁ y₁ x₂ y₂ : V} (hx₁ : x₁ ∈ A₁) (hy₁ : y₁ ∈ B₁) (hx₂ : x₂ ∈ A₂) (hy₂ : y₂ ∈ B₂)
    (hbr1 : H.Adj x₁ y₂) (hbr2 : H.Adj x₂ y₁) :
    HasBipartiteEvenCycle H L M m := by
  classical
  obtain ⟨Ar₁, hAr₁, hAr₁c⟩ := Finset.exists_subset_card_eq
    (show r - 1 ≤ (A₁.erase x₁).card by rw [Finset.card_erase_of_mem hx₁]; omega)
  obtain ⟨Br₁, hBr₁, hBr₁c⟩ := Finset.exists_subset_card_eq
    (show r - 1 ≤ (B₁.erase y₁).card by rw [Finset.card_erase_of_mem hy₁]; omega)
  obtain ⟨Ar₂, hAr₂, hAr₂c⟩ := Finset.exists_subset_card_eq
    (show s - 1 ≤ (A₂.erase x₂).card by rw [Finset.card_erase_of_mem hx₂]; omega)
  obtain ⟨Br₂, hBr₂, hBr₂c⟩ := Finset.exists_subset_card_eq
    (show s - 1 ≤ (B₂.erase y₂).card by rw [Finset.card_erase_of_mem hy₂]; omega)
  let as₁ := x₁ :: Ar₁.toList; let bs₁ := Br₁.toList ++ [y₁]
  let as₂ := x₂ :: Ar₂.toList; let bs₂ := Br₂.toList ++ [y₂]
  have ha₁l : as₁.length = r := by simp [as₁, hAr₁c]; omega
  have hb₁l : bs₁.length = r := by simp [bs₁, hBr₁c]; omega
  have ha₂l : as₂.length = s := by simp [as₂, hAr₂c]; omega
  have hb₂l : bs₂.length = s := by simp [bs₂, hBr₂c]; omega
  have ha₁m : ∀ a ∈ as₁, a ∈ A₁ := fun a ha => (List.mem_cons.mp ha).elim (· ▸ hx₁)
    fun g => Finset.mem_of_mem_erase (hAr₁ (Finset.mem_toList.mp g))
  have hb₁m : ∀ b ∈ bs₁, b ∈ B₁ := fun b hb => (List.mem_append.mp hb).elim
    (fun g => Finset.mem_of_mem_erase (hBr₁ (Finset.mem_toList.mp g)))
    fun g => (List.mem_singleton.mp g) ▸ hy₁
  have ha₂m : ∀ a ∈ as₂, a ∈ A₂ := fun a ha => (List.mem_cons.mp ha).elim (· ▸ hx₂)
    fun g => Finset.mem_of_mem_erase (hAr₂ (Finset.mem_toList.mp g))
  have hb₂m : ∀ b ∈ bs₂, b ∈ B₂ := fun b hb => (List.mem_append.mp hb).elim
    (fun g => Finset.mem_of_mem_erase (hBr₂ (Finset.mem_toList.mp g)))
    fun g => (List.mem_singleton.mp g) ▸ hy₂
  have hand : (as₁ ++ as₂).Nodup := List.nodup_append.mpr
    ⟨List.nodup_cons.mpr ⟨fun g => (Finset.mem_erase.mp (hAr₁ (Finset.mem_toList.mp g))).1 rfl,
       Ar₁.nodup_toList⟩,
     List.nodup_cons.mpr ⟨fun g => (Finset.mem_erase.mp (hAr₂ (Finset.mem_toList.mp g))).1 rfl,
       Ar₂.nodup_toList⟩,
     fun a ha b hb e => Finset.disjoint_left.mp hAd (ha₁m a ha) (e ▸ ha₂m b hb)⟩
  have hbnd : (bs₁ ++ bs₂).Nodup := List.nodup_append.mpr
    ⟨List.nodup_append.mpr ⟨Br₁.nodup_toList, List.nodup_singleton y₁, fun a ha b hb e =>
       (Finset.mem_erase.mp (hBr₁ (Finset.mem_toList.mp ha))).1 (e.trans (List.mem_singleton.mp
         hb))⟩,
     List.nodup_append.mpr ⟨Br₂.nodup_toList, List.nodup_singleton y₂, fun a ha b hb e =>
       (Finset.mem_erase.mp (hBr₂ (Finset.mem_toList.mp ha))).1 (e.trans (List.mem_singleton.mp
         hb))⟩,
     fun a ha b hb e => Finset.disjoint_left.mp hBd (hb₁m a ha) (e ▸ hb₂m b hb)⟩
  refine evenCycle_of_lists (by omega) (as := as₁ ++ as₂) (bs := bs₁ ++ bs₂)
    (by simp [ha₁l, ha₂l, hrs]) (by simp [hb₁l, hb₂l, hrs]) hand hbnd
    (fun a ha => (List.mem_append.mp ha).elim (fun g => hA₁ (ha₁m a g)) fun g => hA₂ (ha₂m a g))
    (fun b hb => (List.mem_append.mp hb).elim (fun g => hB₁ (hb₁m b g)) fun g => hB₂ (hb₂m b g))
    (fun j hj => ?_) (fun j hj => ?_)
  · by_cases hlt : j < r
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)]
      exact hadj1 _ (ha₁m _ (List.getElem_mem _)) _ (hb₁m _ (List.getElem_mem _))
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      exact hadj2 _ (ha₂m _ (List.getElem_mem _)) _ (hb₂m _ (List.getElem_mem _))
  · have hal : (as₁ ++ as₂).length = m := by simp [ha₁l, ha₂l, hrs]
    have gmod : ∀ k (hk : k < m), (j + 1) % m = k →
        (as₁ ++ as₂)[(j + 1) % m]'(by have := Nat.mod_lt (j + 1) (show 0 < m by omega); omega) =
          (as₁ ++ as₂)[k]'(by omega) := fun _ _ e => by congr 1
    have gbL : ∀ (k : ℕ) (h : k < r) (hk : k < (bs₁ ++ bs₂).length),
        (bs₁ ++ bs₂)[k]'hk = bs₁[k]'(hb₁l ▸ h) := fun _ h _ => List.getElem_append_left (hb₁l ▸ h)
    have gbR : ∀ (k : ℕ) (h : r ≤ k) (hk : k < (bs₁ ++ bs₂).length),
        (bs₁ ++ bs₂)[k]'hk = bs₂[k - bs₁.length]'(by simp [hb₁l] at hk ⊢; omega) :=
      fun _ h _ => List.getElem_append_right (hb₁l ▸ h)
    have gaL : ∀ (k : ℕ) (h : k < r) (hk : k < (as₁ ++ as₂).length),
        (as₁ ++ as₂)[k]'hk = as₁[k]'(ha₁l ▸ h) := fun _ h _ => List.getElem_append_left (ha₁l ▸ h)
    have gaR : ∀ (k : ℕ) (h : r ≤ k) (hk : k < (as₁ ++ as₂).length),
        (as₁ ++ as₂)[k]'hk = as₂[k - as₁.length]'(by simp [ha₁l] at hk ⊢; omega) :=
      fun _ h _ => List.getElem_append_right (ha₁l ▸ h)
    by_cases hlt : j + 1 < r
    · rw [gmod (j + 1) (by omega) (Nat.mod_eq_of_lt (by omega)),
        gbL j (by omega), gaL (j + 1) hlt]
      exact H.adj_symm (hadj1 _ (ha₁m _ (List.getElem_mem _)) _ (hb₁m _ (List.getElem_mem _)))
    · by_cases heq : j + 1 = r
      · rw [gmod r (by omega) (heq ▸ Nat.mod_eq_of_lt (by omega)),
          gbL j (by omega), gaR r le_rfl]
        have eb : bs₁[j]'(hb₁l ▸ by omega) = y₁ := by simp [bs₁, hBr₁c, show j = r - 1 by omega]
        have ea : as₂[r - as₁.length]'(by omega) = x₂ := by
          simp [as₂, show r - as₁.length = 0 by omega]
        rw [eb, ea]; exact H.adj_symm hbr2
      · by_cases hlt2 : j + 1 < m
        · rw [gmod (j + 1) hlt2 (Nat.mod_eq_of_lt hlt2),
            gbR j (by omega), gaR (j + 1) (by omega)]
          exact H.adj_symm (hadj2 _ (ha₂m _ (List.getElem_mem _)) _ (hb₂m _ (List.getElem_mem _)))
        · rw [gmod 0 (by omega) (by rw [show j + 1 = m by omega, Nat.mod_self]),
            gbR j (by omega), gaL 0 (by omega)]
          have eb : bs₂[j - bs₁.length]'(by omega) = y₂ := by
            simp [bs₂, hBr₂c, show j - bs₁.length = s - 1 by omega]
          rw [eb]; exact H.adj_symm hbr1

private lemma no_two_matching_cover {V : Type*} {H : SimpleGraph V} {A B : Finset V}
    (hno : ¬ ∃ x₁ ∈ A, ∃ y₁ ∈ B, ∃ x₂ ∈ A, ∃ y₂ ∈ B,
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ H.Adj x₁ y₁ ∧ H.Adj x₂ y₂) :
    (∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y) ∨
      (∃ x₀ ∈ A, ∀ x ∈ A, ∀ y ∈ B, x ≠ x₀ → ¬ H.Adj x y) ∨
      ∃ y₀ ∈ B, ∀ x ∈ A, ∀ y ∈ B, y ≠ y₀ → ¬ H.Adj x y := by
  by_cases hemp : ∀ x ∈ A, ∀ y ∈ B, ¬ H.Adj x y
  · exact .inl hemp
  · push Not at hemp
    obtain ⟨x₀, hx₀, y₀, hy₀, h0⟩ := hemp
    right
    by_cases hx : ∀ x ∈ A, ∀ y ∈ B, x ≠ x₀ → ¬ H.Adj x y
    · exact .inl ⟨x₀, hx₀, hx⟩
    · push Not at hx
      obtain ⟨x₁, hx₁, y₁, hy₁, hxx, h1⟩ := hx
      have hy10 : y₁ = y₀ := by
        by_contra hne
        exact hno ⟨x₀, hx₀, y₀, hy₀, x₁, hx₁, y₁, hy₁, Ne.symm hxx, Ne.symm hne, h0, h1⟩
      rw [hy10] at h1
      refine .inr ⟨y₀, hy₀, fun x hxA y hyB hyy hadj => ?_⟩
      by_cases hxx0 : x = x₀
      · rw [hxx0] at hadj
        exact hno ⟨x₀, hx₀, y, hyB, x₁, hx₁, y₀, hy₀, Ne.symm hxx, hyy, hadj, h1⟩
      · exact hno ⟨x₀, hx₀, y₀, hy₀, x, hxA, y, hyB, Ne.symm hxx0, Ne.symm hyy, h0, hadj⟩

private structure BipDfsState {V : Type*} [DecidableEq V] (G : SimpleGraph V) (L M : Finset V) where
  Ld : Finset V
  Md : Finset V
  pL : List V
  pM : List V
  hLd : Ld ⊆ L
  hMd : Md ⊆ M
  hpL_nd : pL.Nodup
  hpM_nd : pM.Nodup
  hpL_sub : ∀ x ∈ pL, x ∈ L ∧ x ∉ Ld
  hpM_sub : ∀ y ∈ pM, y ∈ M ∧ y ∉ Md
  hshape : pL.length = pM.length ∨ pL.length = pM.length + 1
  hadj1 : ∀ (j : ℕ) (hj : j < pM.length),
    G.Adj (pL[j]'(hshape.elim (· ▸ hj) (· ▸ Nat.lt_succ_of_lt hj))) (pM[j]'hj)
  hadj2 : ∀ (j : ℕ) (hj : j + 1 < pL.length),
    G.Adj (pM[j]'(hshape.elim (· ▸ Nat.lt_of_succ_lt hj)
      fun e => Nat.lt_of_add_lt_add_right (e ▸ hj))) (pL[j + 1]'hj)
  hno_LM : ∀ a ∈ Ld, ∀ b ∈ M, b ∉ Md → b ∉ pM → ¬ G.Adj a b
  hno_ML : ∀ a ∈ L, a ∉ Ld → a ∉ pL → ∀ b ∈ Md, ¬ G.Adj a b

private lemma bipDfs_reach {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    {L M : Finset V} {m : ℕ} (hm : 3 ≤ m) (hLc : L.card = 2 * m + 1) (hMc : M.card = 2 * m - 1)
    (hnoP : ¬ HasBipartiteLeftPath G L M m) :
    ∃ st : BipDfsState G L M,
      st.Ld.card + st.Md.card = m + 1 ∧
      st.pL.length ≤ m - 1 ∧
      st.pM.length ≤ m - 2 ∧
      (st.pL.length = st.pM.length → ∀ hm' : 0 < st.pM.length,
        ∃ a₀ ∈ st.Ld, G.Adj (st.pM[st.pM.length - 1]'(by omega)) a₀) ∧
      (∀ hs : st.pL.length = st.pM.length + 1,
        ∃ b₀ ∈ st.Md, G.Adj (st.pL[st.pL.length - 1]'(by omega)) b₀) := by
  let fuel (st : BipDfsState G L M) : ℕ :=
    2 * ((L \ (st.Ld ∪ st.pL.toFinset)).card + (M \ (st.Md ∪ st.pM.toFinset)).card) +
      st.pL.length + st.pM.length
  have hfreeL : ∀ st : BipDfsState G L M,
      (L \ (st.Ld ∪ st.pL.toFinset)).card + st.Ld.card + st.pL.length = 2 * m + 1 := fun st => by
    have hsub : st.Ld ∪ st.pL.toFinset ⊆ L := Finset.union_subset st.hLd
      fun x hx => (st.hpL_sub x (List.mem_toFinset.mp hx)).1
    have hdj : Disjoint st.Ld st.pL.toFinset := Finset.disjoint_left.mpr fun x hx1 hx2 =>
      (st.hpL_sub x (List.mem_toFinset.mp hx2)).2 hx1
    have := Finset.card_sdiff_add_card_inter L (st.Ld ∪ st.pL.toFinset)
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_union_of_disjoint hdj,
      List.toFinset_card_of_nodup st.hpL_nd, hLc] at this; omega
  have hfreeM : ∀ st : BipDfsState G L M,
      (M \ (st.Md ∪ st.pM.toFinset)).card + st.Md.card + st.pM.length = 2 * m - 1 := fun st => by
    have hsub : st.Md ∪ st.pM.toFinset ⊆ M := Finset.union_subset st.hMd
      fun y hy => (st.hpM_sub y (List.mem_toFinset.mp hy)).1
    have hdj : Disjoint st.Md st.pM.toFinset := Finset.disjoint_left.mpr fun y hy1 hy2 =>
      (st.hpM_sub y (List.mem_toFinset.mp hy2)).2 hy1
    have := Finset.card_sdiff_add_card_inter M (st.Md ∪ st.pM.toFinset)
    rw [Finset.inter_eq_right.mpr hsub, Finset.card_union_of_disjoint hdj,
      List.toFinset_card_of_nodup st.hpM_nd, hMc] at this; omega
  have hpL_bd : ∀ st : BipDfsState G L M, st.pL.length ≤ m - 1 := fun st => by
    by_contra hgt
    have := st.hshape
    exact hnoP (leftPath_of_lists (as := st.pL) (bs := st.pM) (by omega)
      (by omega) st.hpL_nd st.hpM_nd
      (fun x hx => (st.hpL_sub x hx).1) (fun y hy => (st.hpM_sub y hy).1)
      (fun j hj => st.hadj1 j (by omega))
      (fun j hj => st.hadj2 j (by omega)))
  have hgo : ∀ (k : ℕ) (st : BipDfsState G L M), fuel st = k → st.Ld.card + st.Md.card ≤ m →
      ∃ st' : BipDfsState G L M,
        st'.Ld.card + st'.Md.card = m + 1 ∧
        (st'.pL.length = st'.pM.length → ∀ hm' : 0 < st'.pM.length,
          ∃ a₀ ∈ st'.Ld, G.Adj (st'.pM[st'.pM.length - 1]'(by omega)) a₀) ∧
        (∀ hs : st'.pL.length = st'.pM.length + 1,
          ∃ b₀ ∈ st'.Md, G.Adj (st'.pL[st'.pL.length - 1]'(by omega)) b₀) := by
    intro k; induction k using Nat.strong_induction_on with
    | h k ih =>
      intro st hfk hdm; have hfLc := hfreeL st; have hfMc := hfreeM st
      rcases st.hshape with heq | hsucc
      · rcases Nat.eq_zero_or_pos st.pM.length with hpm0 | hpmpos
        · have hpl_nil : st.pL = [] := List.eq_nil_of_length_eq_zero (by omega)
          have hpm_nil : st.pM = [] := List.eq_nil_of_length_eq_zero hpm0
          obtain ⟨a, ha⟩ := Finset.card_pos.mp
            (show 0 < (L \ (st.Ld ∪ st.pL.toFinset)).card by omega)
          obtain ⟨haL, haU⟩ := Finset.mem_sdiff.mp ha
          have haLd : a ∉ st.Ld := fun g => haU (Finset.mem_union_left _ g)
          let st' : BipDfsState G L M :=
            { Ld := st.Ld, Md := st.Md, pL := [a], pM := [],
              hLd := st.hLd, hMd := st.hMd,
              hpL_nd := List.nodup_singleton a, hpM_nd := List.nodup_nil,
              hpL_sub := fun x hx => (List.mem_singleton.mp hx) ▸ ⟨haL, haLd⟩,
              hpM_sub := fun _ h => (List.not_mem_nil h).elim,
              hshape := .inr rfl,
              hadj1 := fun _ h => (Nat.not_lt_zero _ h).elim,
              hadj2 := fun _ h => by simp at h,
              hno_LM := fun x hx y hy h1 _ => st.hno_LM x hx y hy h1 (by simp [hpm_nil]),
              hno_ML := fun x hx h1 _ => st.hno_ML x hx h1 (by simp [hpl_nil]) }
          have h1 := hfreeL st'; have h2 := hfreeM st'
          exact ih (fuel st') (by dsimp [fuel, st'] at h1 h2 hfk ⊢; simp at h1 h2 ⊢; omega)
            st' rfl hdm
        · set b := st.pM[st.pM.length - 1]'(by omega)
          by_cases hex : ∃ a ∈ L \ (st.Ld ∪ st.pL.toFinset), G.Adj b a
          · obtain ⟨a, ha, hba⟩ := hex
            obtain ⟨haL, haU⟩ := Finset.mem_sdiff.mp ha
            have haLd : a ∉ st.Ld := fun g => haU (Finset.mem_union_left _ g)
            have hapL : a ∉ st.pL := fun g =>
              haU (Finset.mem_union_right _ (List.mem_toFinset.mpr g))
            let st' : BipDfsState G L M :=
              { Ld := st.Ld, Md := st.Md, pL := st.pL ++ [a], pM := st.pM,
                hLd := st.hLd, hMd := st.hMd,
                hpL_nd := List.nodup_append.mpr ⟨st.hpL_nd, List.nodup_singleton a,
                  fun x hx y hy e => hapL ((List.mem_singleton.mp hy ▸ e) ▸ hx)⟩,
                hpM_nd := st.hpM_nd,
                hpL_sub := fun x hx => (List.mem_append.mp hx).elim (st.hpL_sub x)
                  fun g => (List.mem_singleton.mp g) ▸ ⟨haL, haLd⟩,
                hpM_sub := st.hpM_sub,
                hshape := .inr (by simp [heq]),
                hadj1 := fun j hj => by
                  rw [List.getElem_append_left (by omega)]; exact st.hadj1 j hj,
                hadj2 := fun j hj => by
                  simp only [List.length_append, List.length_singleton] at hj
                  by_cases hlt : j + 1 < st.pL.length
                  · rw [List.getElem_append_left hlt]; exact st.hadj2 j hlt
                  · have ej : j = st.pM.length - 1 := by omega
                    have er : (st.pL ++ [a])[j + 1]'(by simp; omega) = a := by
                      rw [List.getElem_append_right (by omega)]
                      simp [show j + 1 - st.pL.length = 0 by omega]
                    rw [er]; simpa [ej] using hba,
                hno_LM := st.hno_LM,
                hno_ML := fun x hx h1 h2 =>
                  st.hno_ML x hx h1 (fun g => h2 (List.mem_append_left _ g)) }
            have h1 := hfreeL st'; have h2 := hfreeM st'
            exact ih (fuel st') (by dsimp [fuel, st'] at h1 h2 hfk ⊢; simp at h1 h2 ⊢; omega)
              st' rfl hdm
          · push Not at hex
            obtain ⟨hbM, hbMd⟩ := st.hpM_sub b (List.getElem_mem _)
            have hdrop : st.pM.take (st.pM.length - 1) ++ [b] = st.pM := by
              dsimp only [b]; rw [List.take_append_getElem]
              exact (show st.pM.length - 1 + 1 = st.pM.length by omega).symm ▸ List.take_length
            have hnd12 : (st.pM.take (st.pM.length - 1) ++ [b]).Nodup := hdrop.symm ▸ st.hpM_nd
            let st' : BipDfsState G L M :=
              { Ld := st.Ld, Md := insert b st.Md, pL := st.pL,
                pM := st.pM.take (st.pM.length - 1),
                hLd := st.hLd, hMd := Finset.insert_subset_iff.mpr ⟨hbM, st.hMd⟩,
                hpL_nd := st.hpL_nd, hpM_nd := (List.nodup_append.mp hnd12).1,
                hpL_sub := st.hpL_sub,
                hpM_sub := fun y hy => by
                  have hne : y ≠ b := fun e =>
                    (List.nodup_append.mp hnd12).2.2 y hy b (List.mem_singleton_self b) e
                  obtain ⟨h1, h2⟩ := st.hpM_sub y (List.mem_of_mem_take hy)
                  exact ⟨h1, by simp [hne, h2]⟩,
                hshape := .inr (by rw [List.length_take]; omega),
                hadj1 := fun j hj => by
                  simp only [List.length_take] at hj
                  rw [List.getElem_take]; exact st.hadj1 j (by omega),
                hadj2 := fun j hj => by rw [List.getElem_take]; exact st.hadj2 j hj,
                hno_LM := fun x hx y hy h1 h2 => st.hno_LM x hx y hy
                  (fun g => h1 (Finset.mem_insert_of_mem g))
                  (fun g => by
                    rw [← hdrop] at g; rcases List.mem_append.mp g with gt | gb
                    · exact h2 gt
                    · obtain rfl := List.mem_singleton.mp gb
                      exact h1 (Finset.mem_insert_self _ _)),
                hno_ML := fun x hx h1 h2 y hy => by
                  rcases Finset.mem_insert.mp hy with rfl | hy'
                  · exact fun g => hex x (Finset.mem_sdiff.mpr ⟨hx, fun u =>
                      (Finset.mem_union.mp u).elim h1 fun p => h2 (List.mem_toFinset.mp p)⟩)
                      (G.adj_symm g)
                  · exact st.hno_ML x hx h1 h2 y hy' }
            rcases eq_or_lt_of_le hdm with heqm | hltm
            · refine ⟨st', ?_, fun h => by dsimp [st'] at h; simp [List.length_take] at h; omega,
                fun _ => ⟨b, Finset.mem_insert_self b _, ?_⟩⟩
              · dsimp [st']; rw [Finset.card_insert_of_notMem hbMd]; omega
              · have := st.hadj1 (st.pM.length - 1) (by omega)
                simpa [st', b, show st.pL.length - 1 = st.pM.length - 1 by omega] using this
            · have h1 := hfreeL st'; have h2 := hfreeM st'
              exact ih (fuel st')
                (by dsimp [fuel, st'] at h1 h2 hfk ⊢
                    rw [Finset.card_insert_of_notMem hbMd] at h2
                    simp [List.length_take] at h1 h2 ⊢; omega)
                st' rfl (by dsimp [st']; rw [Finset.card_insert_of_notMem hbMd]; omega)
      · have hplpos : 0 < st.pL.length := by omega
        set a := st.pL[st.pL.length - 1]'(by omega)
        by_cases hex : ∃ b ∈ M \ (st.Md ∪ st.pM.toFinset), G.Adj a b
        · obtain ⟨b, hb, hab⟩ := hex
          obtain ⟨hbM, hbU⟩ := Finset.mem_sdiff.mp hb
          have hbMd : b ∉ st.Md := fun g => hbU (Finset.mem_union_left _ g)
          have hbpM : b ∉ st.pM := fun g =>
            hbU (Finset.mem_union_right _ (List.mem_toFinset.mpr g))
          let st' : BipDfsState G L M :=
            { Ld := st.Ld, Md := st.Md, pL := st.pL, pM := st.pM ++ [b],
              hLd := st.hLd, hMd := st.hMd,
              hpL_nd := st.hpL_nd,
              hpM_nd := List.nodup_append.mpr ⟨st.hpM_nd, List.nodup_singleton b,
                fun x hx y hy e => hbpM ((List.mem_singleton.mp hy ▸ e) ▸ hx)⟩,
              hpL_sub := st.hpL_sub,
              hpM_sub := fun y hy => (List.mem_append.mp hy).elim (st.hpM_sub y)
                fun g => (List.mem_singleton.mp g) ▸ ⟨hbM, hbMd⟩,
              hshape := .inl (by simp [hsucc]),
              hadj1 := fun j hj => by
                simp only [List.length_append, List.length_singleton] at hj
                by_cases hlt : j < st.pM.length
                · rw [List.getElem_append_left hlt]; exact st.hadj1 j hlt
                · have ej : j = st.pM.length := by omega
                  have er : (st.pM ++ [b])[j]'(by simp; omega) = b := by
                    rw [List.getElem_append_right (by omega)]; simp [ej]
                  rw [er]; simpa [a, ej, hsucc] using hab,
              hadj2 := fun j hj => by
                rw [List.getElem_append_left (by omega)]; exact st.hadj2 j hj,
              hno_LM := fun x hx y hy h1 h2 =>
                st.hno_LM x hx y hy h1 (fun g => h2 (List.mem_append_left _ g)),
              hno_ML := st.hno_ML }
          have h1 := hfreeL st'; have h2 := hfreeM st'
          exact ih (fuel st') (by dsimp [fuel, st'] at h1 h2 hfk ⊢; simp at h1 h2 ⊢; omega)
            st' rfl hdm
        · push Not at hex
          obtain ⟨haL, haLd⟩ := st.hpL_sub a (List.getElem_mem _)
          have hdrop : st.pL.take (st.pL.length - 1) ++ [a] = st.pL := by
            dsimp only [a]; rw [List.take_append_getElem]
            exact (show st.pL.length - 1 + 1 = st.pL.length by omega).symm ▸ List.take_length
          have hnd12 : (st.pL.take (st.pL.length - 1) ++ [a]).Nodup := hdrop.symm ▸ st.hpL_nd
          let st' : BipDfsState G L M :=
            { Ld := insert a st.Ld, Md := st.Md,
              pL := st.pL.take (st.pL.length - 1), pM := st.pM,
              hLd := Finset.insert_subset_iff.mpr ⟨haL, st.hLd⟩, hMd := st.hMd,
              hpL_nd := (List.nodup_append.mp hnd12).1, hpM_nd := st.hpM_nd,
              hpL_sub := fun x hx => by
                have hne : x ≠ a := fun e =>
                  (List.nodup_append.mp hnd12).2.2 x hx a (List.mem_singleton_self a) e
                obtain ⟨h1, h2⟩ := st.hpL_sub x (List.mem_of_mem_take hx)
                exact ⟨h1, by simp [hne, h2]⟩,
              hpM_sub := st.hpM_sub,
              hshape := .inl (by rw [List.length_take]; omega),
              hadj1 := fun j hj => by
                rw [List.getElem_take]; exact st.hadj1 j hj,
              hadj2 := fun j hj => by
                simp only [List.length_take] at hj
                rw [List.getElem_take]; exact st.hadj2 j (by omega),
              hno_LM := fun x hx y hy h1 h2 => by
                rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact fun g => hex y (Finset.mem_sdiff.mpr ⟨hy, fun u =>
                    (Finset.mem_union.mp u).elim h1 fun p => h2 (List.mem_toFinset.mp p)⟩) g
                · exact st.hno_LM x hx' y hy h1 h2,
              hno_ML := fun x hx h1 h2 => st.hno_ML x hx
                (fun g => h1 (Finset.mem_insert_of_mem g))
                (fun g => by
                  rw [← hdrop] at g; rcases List.mem_append.mp g with gt | ga
                  · exact h2 gt
                  · obtain rfl := List.mem_singleton.mp ga
                    exact h1 (Finset.mem_insert_self _ _)) }
          rcases eq_or_lt_of_le hdm with heqm | hltm
          · refine ⟨st', ?_, fun _ hm' => ⟨a, Finset.mem_insert_self a _, ?_⟩,
              fun h => by dsimp [st'] at h; simp [List.length_take] at h; omega⟩
            · dsimp [st']; rw [Finset.card_insert_of_notMem haLd]; omega
            · dsimp [st'] at hm'
              have := st.hadj2 (st.pM.length - 1) (by omega)
              simpa [st', a, show st.pM.length - 1 + 1 = st.pL.length - 1 by omega] using this
          · have h1 := hfreeL st'; have h2 := hfreeM st'
            exact ih (fuel st')
              (by dsimp [fuel, st'] at h1 h2 hfk ⊢
                  rw [Finset.card_insert_of_notMem haLd] at h1
                  simp [List.length_take] at h1 h2 ⊢; omega)
              st' rfl (by dsimp [st']; rw [Finset.card_insert_of_notMem haLd]; omega)
  let init : BipDfsState G L M :=
    { Ld := ∅, Md := ∅, pL := [], pM := [],
      hLd := Finset.empty_subset L, hMd := Finset.empty_subset M,
      hpL_nd := List.nodup_nil, hpM_nd := List.nodup_nil,
      hpL_sub := fun _ h => (List.not_mem_nil h).elim,
      hpM_sub := fun _ h => (List.not_mem_nil h).elim,
      hshape := .inl rfl,
      hadj1 := fun _ h => (Nat.not_lt_zero _ h).elim,
      hadj2 := fun _ h => (Nat.not_lt_zero _ h).elim,
      hno_LM := fun _ h => (Finset.notMem_empty _ h).elim,
      hno_ML := fun _ _ _ _ _ h => (Finset.notMem_empty _ h).elim }
  obtain ⟨st, hcard, hpeq, hpsucc⟩ := hgo (fuel init) init rfl (by simp [init])
  have hL := hpL_bd st
  have hM : st.pM.length ≤ m - 2 := by
    rcases st.hshape with heq | hsucc
    · by_contra hgt
      obtain ⟨a₀, ha₀Ld, hadj0⟩ := hpeq heq (by omega)
      have ha₀pL : a₀ ∉ st.pL := fun g => (st.hpL_sub a₀ g).2 ha₀Ld
      exact hnoP (leftPath_of_lists (as := st.pL ++ [a₀]) (bs := st.pM)
        (by simp; omega) (by omega)
        (List.nodup_append.mpr ⟨st.hpL_nd, List.nodup_singleton a₀,
          fun x hx y hy e => ha₀pL ((List.mem_singleton.mp hy ▸ e) ▸ hx)⟩)
        st.hpM_nd
        (fun x hx => (List.mem_append.mp hx).elim (fun g => (st.hpL_sub x g).1)
          fun g => st.hLd ((List.mem_singleton.mp g) ▸ ha₀Ld))
        (fun y hy => (st.hpM_sub y hy).1)
        (fun j hj => by rw [List.getElem_append_left (by omega)]; exact st.hadj1 j (by omega))
        (fun j hj => by
          by_cases hlt : j + 1 < st.pL.length
          · rw [List.getElem_append_left hlt]; exact st.hadj2 j hlt
          · have ej : j = st.pM.length - 1 := by omega
            have er : (st.pL ++ [a₀])[j + 1]'(by simp; omega) = a₀ := by
              rw [List.getElem_append_right (by omega)]
              simp [show j + 1 - st.pL.length = 0 by omega]
            rw [er]; simpa [ej] using hadj0))
    · omega
  have _ := hm; exact ⟨st, hcard, hL, hM, hpeq, hpsucc⟩

private lemma leftPath_stack_into_L {V : Type*} {G : SimpleGraph V}
    {L M A B : Finset V} {m : ℕ} {as bs : List V} (heq : as.length = bs.length)
    (hand : as.Nodup) (hbnd : bs.Nodup)
    (haL : ∀ x ∈ as, x ∈ L ∧ x ∉ A) (hbM : ∀ y ∈ bs, y ∈ M ∧ y ∉ B)
    (hAL : A ⊆ L) (hBM : B ⊆ M) (habic : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (h1 : ∀ j : ℕ, (hj : j < bs.length) → G.Adj (as[j]'(by omega)) (bs[j]'hj))
    (h2 : ∀ j : ℕ, (hj : j + 1 < as.length) → G.Adj (bs[j]'(by omega)) (as[j + 1]'hj))
    {a₀ : V} (ha₀ : a₀ ∈ A)
    (hlink : ∀ hp : 0 < bs.length, G.Adj (bs[bs.length - 1]'(by omega)) a₀)
    (hlong : m ≤ as.length + min A.card (B.card + 1)) :
    HasBipartiteLeftPath G L M m := by
  classical
  let t := min A.card (B.card + 1)
  have ht1 : 1 ≤ t := by have := Finset.card_pos.mpr ⟨a₀, ha₀⟩; omega
  obtain ⟨Ar, hAr, hArc⟩ := Finset.exists_subset_card_eq
    (show t - 1 ≤ (A.erase a₀).card by rw [Finset.card_erase_of_mem ha₀]; omega)
  obtain ⟨Br, hBr, hBrc⟩ := Finset.exists_subset_card_eq (show t - 1 ≤ B.card by omega)
  let as' := as ++ (a₀ :: Ar.toList); let bs' := bs ++ Br.toList
  have ha'A : ∀ x ∈ a₀ :: Ar.toList, x ∈ A := fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha₀)
    fun g => Finset.mem_of_mem_erase (hAr (Finset.mem_toList.mp g))
  have hb'B : ∀ y ∈ Br.toList, y ∈ B := fun y hy => hBr (Finset.mem_toList.mp hy)
  refine leftPath_of_lists (as := as') (bs := bs')
    (by simp [as', hArc]; omega) (by simp [bs', hBrc]; omega)
    (List.nodup_append.mpr ⟨hand, List.nodup_cons.mpr
      ⟨fun g => (Finset.mem_erase.mp (hAr (Finset.mem_toList.mp g))).1 rfl, Ar.nodup_toList⟩,
      fun x hx y hy e => (haL x hx).2 (e ▸ ha'A y hy)⟩)
    (List.nodup_append.mpr ⟨hbnd, Br.nodup_toList,
      fun x hx y hy e => (hbM x hx).2 (e ▸ hb'B y hy)⟩)
    (fun x hx => (List.mem_append.mp hx).elim (fun g => (haL x g).1) fun g => hAL (ha'A x g))
    (fun y hy => (List.mem_append.mp hy).elim (fun g => (hbM y g).1) fun g => hBM (hb'B y g))
    (fun j hj => ?_) (fun j hj => ?_)
  · by_cases hlt : j < bs.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact h1 j hlt
    · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      exact habic _ (ha'A _ (List.getElem_mem _)) _ (hb'B _ (List.getElem_mem _))
  · by_cases hlt : j + 1 < as.length
    · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact h2 j hlt
    · by_cases heqj : j + 1 = as.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        have er : (a₀ :: Ar.toList)[j + 1 - as.length]'(by simp [hArc]; omega) = a₀ := by
          simp [show j + 1 - as.length = 0 by omega]
        rw [er]; simpa [show j = bs.length - 1 by omega] using hlink (by omega)
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        exact G.adj_symm (habic _ (ha'A _ (List.getElem_mem _)) _ (hb'B _ (List.getElem_mem _)))

private lemma leftPath_stack_into_M {V : Type*} {G : SimpleGraph V}
    {L M A B : Finset V} {m : ℕ} {as bs : List V} (hsucc : as.length = bs.length + 1)
    (hand : as.Nodup) (hbnd : bs.Nodup)
    (haL : ∀ x ∈ as, x ∈ L ∧ x ∉ A) (hbM : ∀ y ∈ bs, y ∈ M ∧ y ∉ B)
    (hAL : A ⊆ L) (hBM : B ⊆ M) (habic : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b)
    (h1 : ∀ j : ℕ, (hj : j < bs.length) → G.Adj (as[j]'(by omega)) (bs[j]'hj))
    (h2 : ∀ j : ℕ, (hj : j + 1 < as.length) → G.Adj (bs[j]'(by omega)) (as[j + 1]'hj))
    {b₀ : V} (hb₀ : b₀ ∈ B) (hlink : G.Adj (as[as.length - 1]'(by omega)) b₀)
    (hlong : m ≤ as.length + min A.card B.card) :
    HasBipartiteLeftPath G L M m := by
  classical
  let t := min A.card B.card
  rcases Nat.eq_zero_or_pos t with ht0 | htpos
  · exact leftPath_of_lists (as := as) (bs := bs) (by omega) (by omega) hand hbnd
      (fun x hx => (haL x hx).1) (fun y hy => (hbM y hy).1)
      (fun j hj => h1 j (by omega)) (fun j hj => h2 j (by omega))
  · obtain ⟨Ar, hAr, hArc⟩ := Finset.exists_subset_card_eq (show t ≤ A.card by omega)
    obtain ⟨Br, hBr, hBrc⟩ := Finset.exists_subset_card_eq
      (show t - 1 ≤ (B.erase b₀).card by rw [Finset.card_erase_of_mem hb₀]; omega)
    let as' := as ++ Ar.toList; let bs' := bs ++ (b₀ :: Br.toList)
    have ha'A : ∀ x ∈ Ar.toList, x ∈ A := fun x hx => hAr (Finset.mem_toList.mp hx)
    have hb'B : ∀ y ∈ b₀ :: Br.toList, y ∈ B := fun y hy => (List.mem_cons.mp hy).elim (· ▸ hb₀)
      fun g => Finset.mem_of_mem_erase (hBr (Finset.mem_toList.mp g))
    refine leftPath_of_lists (as := as') (bs := bs')
      (by simp [as', hArc]; omega) (by simp [bs', hBrc]; omega)
      (List.nodup_append.mpr ⟨hand, Ar.nodup_toList,
        fun x hx y hy e => (haL x hx).2 (e ▸ ha'A y hy)⟩)
      (List.nodup_append.mpr ⟨hbnd, List.nodup_cons.mpr
        ⟨fun g => (Finset.mem_erase.mp (hBr (Finset.mem_toList.mp g))).1 rfl, Br.nodup_toList⟩,
        fun x hx y hy e => (hbM x hx).2 (e ▸ hb'B y hy)⟩)
      (fun x hx => (List.mem_append.mp hx).elim (fun g => (haL x g).1) fun g => hAL (ha'A x g))
      (fun y hy => (List.mem_append.mp hy).elim (fun g => (hbM y g).1) fun g => hBM (hb'B y g))
      (fun j hj => ?_) (fun j hj => ?_)
    · by_cases hlt : j < bs.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact h1 j hlt
      · by_cases heqj : j = bs.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          have er : (b₀ :: Br.toList)[j - bs.length]'(by simp [hBrc]; omega) = b₀ := by
            simp [heqj]
          rw [er]; simpa [show j = as.length - 1 by omega] using hlink
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          exact habic _ (ha'A _ (List.getElem_mem _)) _ (hb'B _ (List.getElem_mem _))
    · by_cases hlt : j + 1 < as.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]; exact h2 j hlt
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        exact G.adj_symm (habic _ (ha'A _ (List.getElem_mem _)) _ (hb'B _ (List.getElem_mem _)))

private lemma card_two_way_ge (n b K : ℕ) :
    min n ((n + 1 - K) + (n + b - K)) ≤
      ((Finset.range n).filter (fun j => K ≤ max (j + 1) (n - 1 - j + b))).card := by
  have hcompl : ((Finset.range n).filter (fun j => ¬ K ≤ max (j + 1) (n - 1 - j + b))).card ≤
      min n (K - 1) - (n + b - K) := by
    have hsub : (Finset.range n).filter (fun j => ¬ K ≤ max (j + 1) (n - 1 - j + b)) ⊆
        Finset.Ico (n + b - K) (min n (K - 1)) := by
      intro j hj; obtain ⟨hjr, hbad⟩ := Finset.mem_filter.mp hj
      have hjn := Finset.mem_range.mp hjr; rw [Finset.mem_Ico, Nat.lt_min]; omega
    exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Ico])
  have htot := Finset.card_filter_add_card_filter_not (s := Finset.range n)
    (fun j => K ≤ max (j + 1) (n - 1 - j + b))
  rw [Finset.card_range] at htot
  have hm1 : min n (K - 1) = n ∨ min n (K - 1) = K - 1 :=
    (min_cases n (K - 1)).imp And.left And.left
  rcases hm1 with e | e <;> rw [e] at hcompl <;> omega

private lemma bipartite_dead_ext {V : Type*} [DecidableEq V] {G : SimpleGraph V} {m : ℕ}
    (hm : 2 ≤ m) {L₀ M₀ : Finset V} (hP : ¬ HasBipartiteLeftPath G L₀ M₀ m)
    (st : BipDfsState G L₀ M₀)
    (hpeq : ∀ (_ : st.pL.length = st.pM.length) (hp : 0 < st.pM.length),
      ∃ a₀ ∈ st.Ld, G.Adj (st.pM[st.pM.length - 1]'(Nat.sub_lt hp Nat.one_pos)) a₀)
    (hpsucc : ∀ hs : st.pL.length = st.pM.length + 1,
      ∃ b₀ ∈ st.Md, G.Adj (st.pL[st.pL.length - 1]'(by omega)) b₀)
    (hw0 : 1 < st.Ld.card ∧ 1 < st.Md.card)
    {Lf' Mf' Ld' Md' : Finset V} {cL cM eL eM : ℕ}
    (hLf's : Lf' ⊆ L₀ \ (st.Ld ∪ st.pL.toFinset))
    (hMf's : Mf' ⊆ M₀ \ (st.Md ∪ st.pM.toFinset))
    (hredF : ∀ x ∈ Lf', ∀ y ∈ Mf', G.Adj x y)
    (hLd's : Ld' ⊆ st.Ld) (hMd's : Md' ⊆ st.Md)
    (hec : eL + eM + cL + cM ≤ 1)
    (hLd'c : Ld'.card = st.Ld.card - eL) (hMd'c : Md'.card = st.Md.card - eM)
    (hredD : ∀ x ∈ Ld', ∀ y ∈ Md', G.Adj x y) :
    ∃ (dt : ℕ) (allblue : Bool),
      (allblue = false →
        dt = if st.pL.length = st.pM.length then min Ld'.card (Md'.card + 1)
             else min Ld'.card Md'.card) ∧
      (allblue = true →
        (st.pL.length = st.pM.length ∧ eL = 1 ∧ eM = 0 ∧ cL = 0 ∧ cM = 0 ∧ dt = 1 ∧
          ∃ a₀ ∈ st.Ld, Ld' = st.Ld.erase a₀ ∧ ∀ y ∈ st.Md, ¬ G.Adj a₀ y) ∨
        (st.pL.length = st.pM.length + 1 ∧ eL = 0 ∧ eM = 1 ∧ cL = 0 ∧ cM = 0 ∧ dt = 0 ∧
          ∃ b₀ ∈ st.Md, Md' = st.Md.erase b₀ ∧ ∀ x ∈ st.Ld, ¬ G.Adj x b₀)) ∧
      (0 < st.pL.length → st.pL.length + dt < m) ∧
      (∀ (j : ℕ) (hj : j < st.pM.length),
        m ≤ (st.pL.length - 1 - j) + dt + min Lf'.card (Mf'.card + 1) →
        ∀ x ∈ Lf', ¬ G.Adj (st.pM[j]'hj) x) ∧
      (∀ (i : ℕ) (hi : i < st.pL.length),
        m ≤ (st.pL.length - i) + dt + min Lf'.card Mf'.card →
        ∀ y ∈ Mf', ¬ G.Adj (st.pL[i]'hi) y) := by
  have _ := hm; have _ := hw0
  set Ld := st.Ld; set Md := st.Md; set pL := st.pL; set pM := st.pM
  have hsh : pL.length = pM.length ∨ pL.length = pM.length + 1 := st.hshape
  set Lf : Finset V := L₀ \ (Ld ∪ pL.toFinset); set Mf : Finset V := M₀ \ (Md ∪ pM.toFinset)
  have hLf_sub : Lf ⊆ L₀ := Finset.sdiff_subset; have hMf_sub : Mf ⊆ M₀ := Finset.sdiff_subset
  have hLfd : Disjoint Ld Lf := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  have hMfd : Disjoint Md Mf := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  have htail : ∃ (dAs dBs : List V) (allblue : Bool),
      dAs.Nodup ∧ dBs.Nodup ∧ (∀ x ∈ dAs, x ∈ Ld) ∧ (∀ y ∈ dBs, y ∈ Md) ∧
      (pL.length = pM.length → ∀ (hppos : 0 < pM.length),
        ∃ (_ : dAs.length = dBs.length + 1),
        (∀ p : 0 < dAs.length, G.Adj (pM[pM.length - 1]'(by omega)) (dAs[0]'p)) ∧
        (∀ (q : ℕ) (hq : q < dBs.length),
          G.Adj (dAs[q]'(by omega)) (dBs[q]'hq) ∧ G.Adj (dBs[q]'hq) (dAs[q + 1]'(by omega)))) ∧
      (∀ (hsp : pL.length = pM.length + 1),
        ∃ (_ : dBs.length = dAs.length),
        (∀ p : 0 < dBs.length, G.Adj (pL[pL.length - 1]'(by omega)) (dBs[0]'p)) ∧
        (∀ (q : ℕ) (hq : q < dAs.length),
          G.Adj (dBs[q]'(by omega)) (dAs[q]'hq) ∧
            (∀ hq2 : q + 1 < dBs.length, G.Adj (dAs[q]'hq) (dBs[q + 1]'hq2)))) ∧
      (allblue = false →
        dAs.length = if pL.length = pM.length then
            (if pM.length = 0 then 0 else min Ld'.card (Md'.card + 1))
          else min Ld'.card Md'.card) ∧
      (allblue = true →
        (pL.length = pM.length ∧ 0 < pM.length ∧ eL = 1 ∧ eM = 0 ∧ cL = 0 ∧ cM = 0 ∧
          dAs.length = 1 ∧ ∃ a₀ ∈ Ld, Ld' = Ld.erase a₀ ∧ ∀ y ∈ Md, ¬ G.Adj a₀ y) ∨
        (pL.length = pM.length + 1 ∧ eL = 0 ∧ eM = 1 ∧ cL = 0 ∧ cM = 0 ∧
          dAs.length = 0 ∧ ∃ b₀ ∈ Md, Md' = Md.erase b₀ ∧ ∀ x ∈ Ld, ¬ G.Adj x b₀)) := by
    rcases hsh with heq | hsucc
    · rcases Nat.eq_zero_or_pos pM.length with h0 | hpos
      · exact ⟨[], [], false, .nil, .nil, by simp, by simp, fun _ h => by omega,
          fun h => by omega, fun _ => by rw [if_pos heq, if_pos h0]; rfl,
          fun h => Bool.noConfusion h⟩
      · obtain ⟨a₀, ha₀Ld, hadj0⟩ := hpeq heq hpos
        by_cases ha₀' : a₀ ∈ Ld'
        · set t := min Ld'.card (Md'.card + 1)
          have ht1 : 1 ≤ t := by have := Finset.card_pos.mpr ⟨a₀, ha₀'⟩; omega
          obtain ⟨Ar, hAr, hArc⟩ := Finset.exists_subset_card_eq
            (show t - 1 ≤ (Ld'.erase a₀).card by rw [Finset.card_erase_of_mem ha₀']; omega)
          obtain ⟨Br, hBr, hBrc⟩ := Finset.exists_subset_card_eq (show t - 1 ≤ Md'.card by omega)
          let dAs := a₀ :: Ar.toList; let dBs := Br.toList
          have ha' : ∀ x ∈ dAs, x ∈ Ld' := fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha₀')
            fun g => Finset.mem_of_mem_erase (hAr (Finset.mem_toList.mp g))
          have hb' : ∀ y ∈ dBs, y ∈ Md' := fun y hy => hBr (Finset.mem_toList.mp hy)
          exact ⟨dAs, dBs, false,
            List.nodup_cons.mpr ⟨fun g => (Finset.mem_erase.mp (hAr (Finset.mem_toList.mp g))).1
              rfl, Ar.nodup_toList⟩,
            Br.nodup_toList,
            fun x hx => hLd's (ha' x hx), fun y hy => hMd's (hb' y hy),
            fun _ _ => ⟨by simp [dAs, dBs, hArc, hBrc], fun _ => hadj0, fun q hq =>
              ⟨hredD _ (ha' _ (List.getElem_mem _)) _ (hb' _ (List.getElem_mem _)),
               G.adj_symm (hredD _ (ha' _ (List.getElem_mem _)) _ (hb' _ (List.getElem_mem
                 _)))⟩⟩,
            fun h => by omega,
            fun _ => by rw [if_pos heq, if_neg (by omega)]; simp [dAs, hArc]; omega,
            fun h => Bool.noConfusion h⟩
        · have heL1 : eL = 1 ∧ eM = 0 ∧ cL = 0 ∧ cM = 0 := by
            by_cases h0 : eL = 0
            · have := Finset.eq_of_subset_of_card_le hLd's (by rw [hLd'c, h0]; simp)
              exact (ha₀' (this ▸ ha₀Ld)).elim
            · omega
          have hLd'eq : Ld' = Ld.erase a₀ := Finset.eq_of_subset_of_card_le
            (fun x hx => Finset.mem_erase.mpr ⟨fun e => ha₀' (e ▸ hx), hLd's hx⟩)
            (by rw [Finset.card_erase_of_mem ha₀Ld, hLd'c, heL1.1])
          have hMd'eq : Md' = Md := Finset.eq_of_subset_of_card_le hMd's
            (by rw [hMd'c, heL1.2.1]; simp)
          by_cases hred0 : ∃ y₀ ∈ Md', G.Adj a₀ y₀
          · obtain ⟨y₀, hy₀, hay₀⟩ := hred0
            set t := min Ld'.card (Md'.card + 1); have ht1 : 1 ≤ t := by omega
            obtain ⟨Ar, hAr, hArc⟩ :=
              Finset.exists_subset_card_eq (show t - 1 ≤ Ld'.card by omega)
            obtain ⟨Br, hBr, hBrc⟩ := Finset.exists_subset_card_eq
              (show t - 2 ≤ (Md'.erase y₀).card by rw [Finset.card_erase_of_mem hy₀]; omega)
            rcases eq_or_lt_of_le ht1 with ht_eq | ht_gt
            · exact ⟨[a₀], [], false, List.nodup_singleton a₀, .nil,
                fun _ g => (List.mem_singleton.mp g) ▸ ha₀Ld, by simp,
                fun _ _ => ⟨rfl, fun _ => hadj0, fun _ g => (Nat.not_lt_zero _ g).elim⟩,
                fun h => by omega,
                fun _ => by rw [if_pos heq, if_neg (by omega)]; omega,
                fun h => Bool.noConfusion h⟩
            · let dAs := a₀ :: Ar.toList
              let dBs := y₀ :: Br.toList
              have hb' : ∀ y ∈ dBs, y ∈ Md' := fun y hy => (List.mem_cons.mp hy).elim (· ▸ hy₀)
                fun g => Finset.mem_of_mem_erase (hBr (Finset.mem_toList.mp g))
              exact ⟨dAs, dBs, false,
                List.nodup_cons.mpr ⟨fun g =>
                  ha₀' (hAr (Finset.mem_toList.mp g)), Ar.nodup_toList⟩,
                List.nodup_cons.mpr ⟨fun g =>
                  (Finset.mem_erase.mp (hBr (Finset.mem_toList.mp g))).1
                  rfl, Br.nodup_toList⟩,
                fun x hx => (List.mem_cons.mp hx).elim (· ▸ ha₀Ld)
                  fun g => hLd's (hAr (Finset.mem_toList.mp g)),
                fun y hy => hMd's (hb' y hy),
                fun _ _ => ⟨by simp [dAs, dBs, hArc, hBrc]; omega, fun _ => hadj0, fun q hq => by
                  have hqA : q < Ar.toList.length := by
                    simp [hArc]; simp [dBs, hBrc] at hq; omega
                  have hmemA : dAs[q + 1]'(Nat.succ_lt_succ hqA) ∈ Ar.toList :=
                    List.getElem_mem hqA
                  refine ⟨?_, G.adj_symm (hredD _ (hAr (Finset.mem_toList.mp hmemA))
                    _ (hb' _ (List.getElem_mem _)))⟩
                  rcases q with _ | q
                  · exact hay₀
                  · exact hredD _ (hAr (Finset.mem_toList.mp (List.getElem_mem _)))
                      _ (hb' _ (List.getElem_mem _))⟩,
                fun h => by omega,
                fun _ => by rw [if_pos heq, if_neg (by omega)]; simp [dAs, hArc]; omega,
                fun h => Bool.noConfusion h⟩
          · push Not at hred0
            exact ⟨[a₀], [], true, List.nodup_singleton a₀, .nil,
              fun _ g => (List.mem_singleton.mp g) ▸ ha₀Ld, by simp,
              fun _ _ => ⟨rfl, fun _ => hadj0, fun _ g => (Nat.not_lt_zero _ g).elim⟩,
              fun h => by omega, fun h => Bool.noConfusion h,
              fun _ => .inl ⟨heq, hpos, heL1.1, heL1.2.1, heL1.2.2.1, heL1.2.2.2, rfl,
                a₀, ha₀Ld, hLd'eq, hMd'eq ▸ hred0⟩⟩
    · obtain ⟨b₀, hb₀Md, hadj0⟩ := hpsucc hsucc
      by_cases hb₀' : b₀ ∈ Md'
      · set t := min Ld'.card Md'.card
        have ht1 : 1 ≤ t := by have := Finset.card_pos.mpr ⟨b₀, hb₀'⟩; omega
        obtain ⟨Ar, hAr, hArc⟩ := Finset.exists_subset_card_eq (show t ≤ Ld'.card by omega)
        obtain ⟨Br, hBr, hBrc⟩ := Finset.exists_subset_card_eq
          (show t - 1 ≤ (Md'.erase b₀).card by rw [Finset.card_erase_of_mem hb₀']; omega)
        let dAs := Ar.toList; let dBs := b₀ :: Br.toList
        have ha' : ∀ x ∈ dAs, x ∈ Ld' := fun x hx => hAr (Finset.mem_toList.mp hx)
        have hb' : ∀ y ∈ dBs, y ∈ Md' := fun y hy => (List.mem_cons.mp hy).elim (· ▸ hb₀')
          fun g => Finset.mem_of_mem_erase (hBr (Finset.mem_toList.mp g))
        exact ⟨dAs, dBs, false, Ar.nodup_toList,
          List.nodup_cons.mpr ⟨fun g => (Finset.mem_erase.mp (hBr (Finset.mem_toList.mp g))).1
            rfl, Br.nodup_toList⟩,
          fun x hx => hLd's (ha' x hx), fun y hy => hMd's (hb' y hy),
          fun h => by omega,
          fun _ => ⟨by simp [dAs, dBs, hArc, hBrc]; omega, fun _ => hadj0, fun q hq =>
            ⟨G.adj_symm (hredD _ (ha' _ (List.getElem_mem _)) _ (hb' _ (List.getElem_mem _))),
             fun _ => hredD _ (ha' _ (List.getElem_mem _)) _ (hb' _ (List.getElem_mem _))⟩⟩,
          fun _ => by rw [if_neg (by omega)]; simp [dAs, hArc],
          fun h => Bool.noConfusion h⟩
      · have heM1 : eL = 0 ∧ eM = 1 ∧ cL = 0 ∧ cM = 0 := by
          by_cases h0 : eM = 0
          · have := Finset.eq_of_subset_of_card_le hMd's (by rw [hMd'c, h0]; simp)
            exact (hb₀' (this ▸ hb₀Md)).elim
          · omega
        have hMd'eq : Md' = Md.erase b₀ := Finset.eq_of_subset_of_card_le
          (fun y hy => Finset.mem_erase.mpr ⟨fun e => hb₀' (e ▸ hy), hMd's hy⟩)
          (by rw [Finset.card_erase_of_mem hb₀Md, hMd'c, heM1.2.1])
        have hLd'eq : Ld' = Ld := Finset.eq_of_subset_of_card_le hLd's
          (by rw [hLd'c, heM1.1]; simp)
        by_cases hred0 : ∃ x₀ ∈ Ld', G.Adj x₀ b₀
        · obtain ⟨x₀, hx₀, hxb₀⟩ := hred0
          set t := min Ld'.card Md'.card; have ht1 : 1 ≤ t := by omega
          obtain ⟨Ar, hAr, hArc⟩ := Finset.exists_subset_card_eq
            (show t - 1 ≤ (Ld'.erase x₀).card by rw [Finset.card_erase_of_mem hx₀]; omega)
          obtain ⟨Br, hBr, hBrc⟩ := Finset.exists_subset_card_eq (show t - 1 ≤ Md'.card by omega)
          let dAs := x₀ :: Ar.toList; let dBs := b₀ :: Br.toList
          have ha' : ∀ x ∈ dAs, x ∈ Ld' := fun x hx => (List.mem_cons.mp hx).elim (· ▸ hx₀)
            fun g => Finset.mem_of_mem_erase (hAr (Finset.mem_toList.mp g))
          exact ⟨dAs, dBs, false,
            List.nodup_cons.mpr ⟨fun g => (Finset.mem_erase.mp (hAr (Finset.mem_toList.mp g))).1
              rfl, Ar.nodup_toList⟩,
            List.nodup_cons.mpr ⟨fun g => hb₀' (hBr (Finset.mem_toList.mp g)), Br.nodup_toList⟩,
            fun x hx => hLd's (ha' x hx),
            fun y hy => (List.mem_cons.mp hy).elim (· ▸ hb₀Md)
              fun g => hMd's (hBr (Finset.mem_toList.mp g)),
            fun h => by omega,
            fun _ => ⟨by simp [dAs, dBs, hArc, hBrc], fun _ => hadj0, fun q hq =>
              ⟨by rcases q with _ | q
                  · exact G.adj_symm hxb₀
                  · exact G.adj_symm (hredD _ (ha' _ (List.getElem_mem _))
                      _ (hBr (Finset.mem_toList.mp (List.getElem_mem _)))),
               fun hq2 => by
                 have hqB : q < Br.toList.length := by
                   simp [dBs, hBrc] at hq2; simp [hBrc]; omega
                 have hmemB : dBs[q + 1]'hq2 ∈ Br.toList := List.getElem_mem hqB
                 exact hredD _ (ha' _ (List.getElem_mem _))
                   _ (hBr (Finset.mem_toList.mp hmemB))⟩⟩,
            fun _ => by simp [show pL.length ≠ pM.length by omega, dAs, hArc]; omega,
            fun h => Bool.noConfusion h⟩
        · push Not at hred0
          exact ⟨[], [], true, .nil, .nil, by simp, by simp, fun h => by omega,
            fun _ => ⟨rfl, fun h => by simp at h, fun _ h => by simp at h⟩,
            fun h => Bool.noConfusion h,
            fun _ => .inr ⟨hsucc, heM1.1, heM1.2.1, heM1.2.2.1, heM1.2.2.2, rfl,
              b₀, hb₀Md, hMd'eq, hLd'eq ▸ hred0⟩⟩
  obtain ⟨dAs, dBs, ab, hdAnd, hdBnd, hdAL, hdBM, hteq, htsucc, habF, habT⟩ := htail
  have hcomb : 0 < pL.length →
      let uL := pL ++ dAs; let uM := pM ++ dBs
      ∃ (_ : uL.length = uM.length + 1), uL.Nodup ∧ uM.Nodup ∧
      (∀ x ∈ uL, x ∈ L₀ ∧ x ∉ Lf') ∧ (∀ y ∈ uM, y ∈ M₀ ∧ y ∉ Mf') ∧
      (∀ (q : ℕ) (hq : q < uM.length), G.Adj (uL[q]'(by omega)) (uM[q]'hq)) ∧
      (∀ (q : ℕ) (hq : q + 1 < uL.length), G.Adj (uM[q]'(by omega)) (uL[q + 1]'hq)) := by
    intro hplpos
    have huLnd : (pL ++ dAs).Nodup := List.nodup_append.mpr ⟨st.hpL_nd, hdAnd,
      fun x hx y hy e => (st.hpL_sub x hx).2 (e ▸ hdAL y hy)⟩
    have huMnd : (pM ++ dBs).Nodup := List.nodup_append.mpr ⟨st.hpM_nd, hdBnd,
      fun x hx y hy e => (st.hpM_sub x hx).2 (e ▸ hdBM y hy)⟩
    have huLm : ∀ x ∈ pL ++ dAs, x ∈ L₀ ∧ x ∉ Lf' := fun x hx =>
      (List.mem_append.mp hx).elim
        (fun g => ⟨(st.hpL_sub x g).1, fun u => (Finset.mem_sdiff.mp (hLf's u)).2
          (Finset.mem_union_right _ (List.mem_toFinset.mpr g))⟩)
        fun g => ⟨st.hLd (hdAL x g), fun u => Finset.disjoint_left.mp hLfd (hdAL x g) (hLf's u)⟩
    have huMm : ∀ y ∈ pM ++ dBs, y ∈ M₀ ∧ y ∉ Mf' := fun y hy =>
      (List.mem_append.mp hy).elim
        (fun g => ⟨(st.hpM_sub y g).1, fun u => (Finset.mem_sdiff.mp (hMf's u)).2
          (Finset.mem_union_right _ (List.mem_toFinset.mpr g))⟩)
        fun g => ⟨st.hMd (hdBM y g), fun u => Finset.disjoint_left.mp hMfd (hdBM y g) (hMf's u)⟩
    rcases hsh with heq | hsucc
    · obtain ⟨hdlen, hd0, hdstep⟩ := hteq heq (by omega)
      refine ⟨by rw [List.length_append, List.length_append, heq, hdlen, Nat.add_assoc],
        huLnd, huMnd, huLm, huMm, fun q hq => ?_, fun q hq => ?_⟩
      · by_cases hlt : q < pM.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact st.hadj1 q hlt
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          simp only [heq]; exact (hdstep (q - pM.length) (by simp at hq; omega)).1
      · by_cases hlt : q + 1 < pL.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact st.hadj2 q hlt
        · by_cases heqq : q + 1 = pL.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            have e1 : pM[q]'(by omega) = pM[pM.length - 1]'(by omega) := by congr 1; omega
            have e2 : dAs[q + 1 - pL.length]'(by omega) = dAs[0]'(by omega) := by
              congr 1; omega
            rw [e1, e2]; exact hd0 (by omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have := (hdstep (q - pM.length) (by simp at hq; omega)).2
            simpa [heq, show q + 1 - pM.length = q - pM.length + 1 by omega] using this
    · obtain ⟨hdlen, hd0, hdstep⟩ := htsucc hsucc
      refine ⟨by simp [hsucc, hdlen]; omega, huLnd, huMnd, huLm, huMm,
        fun q hq => ?_, fun q hq => ?_⟩
      · by_cases hlt : q < pM.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact st.hadj1 q hlt
        · by_cases heqq : q = pM.length
          · rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simpa [heqq, hsucc] using hd0 (by simp at hq; omega)
          · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
            have hlt' : q - pL.length < dAs.length := by simp at hq; omega
            have h2 := (hdstep (q - pL.length) hlt').2 (by simp at hq; omega)
            simpa [show q - pL.length + 1 = q - pM.length by omega] using h2
      · by_cases hlt : q + 1 < pL.length
        · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
          exact st.hadj2 q hlt
        · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
          have h1 := (hdstep (q - pM.length) (by simp at hq; omega)).1
          simpa [show q + 1 - pL.length = q - pM.length by omega] using h1
  let dt := if pL.length = 0 then min Ld'.card (Md'.card + 1) else dAs.length
  refine ⟨dt, ab, fun hf => ?_, fun ht => ?_, fun hpos => ?_,
    fun j hj hge x hx hgx => ?_, fun i hi hge y hy hgy => ?_⟩
  · rcases Nat.eq_zero_or_pos pL.length with h0 | hpos
    · have hpm0 : pM.length = 0 := by omega
      simp [dt, h0, hpm0]
    · have hpm_ne : pL.length = pM.length → pM.length ≠ 0 := by omega
      have he := habF hf; have hdt' : dt = dAs.length := if_neg (by omega)
      rw [hdt', he]; by_cases heq' : pL.length = pM.length
      · rw [if_pos heq', if_pos heq', if_neg (hpm_ne heq')]
      · rw [if_neg heq', if_neg heq']
  · rcases habT ht with ⟨h1, hp, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4, h5, h6, h7⟩
    · exact .inl ⟨h1, h2, h3, h4, h5, by simp [dt, show pL.length ≠ 0 by omega, h6], h7⟩
    · exact .inr ⟨h1, h2, h3, h4, h5, by simp [dt, show pL.length ≠ 0 by omega, h6], h7⟩
  · by_contra hge
    obtain ⟨hlen, hndL, hndM, hmL, hmM, ha1, ha2⟩ := hcomb hpos
    have hdt : dt = dAs.length := if_neg (by omega)
    have huLge : m ≤ (pL ++ dAs).length := by rw [List.length_append]; omega
    have huMge : m - 1 ≤ (pM ++ dBs).length := by omega
    exact hP (leftPath_of_lists (as := pL ++ dAs) (bs := pM ++ dBs) huLge huMge hndL hndM
      (fun z hz => (hmL z hz).1) (fun z hz => (hmM z hz).1)
      (fun q hq => ha1 q (by omega)) (fun q hq => ha2 q (by omega)))
  · have hpos : 0 < pL.length := by rcases hsh with e | e <;> omega
    have hdt : dt = dAs.length := if_neg (by omega)
    obtain ⟨hlen, hndL, hndM, hmL, hmM, ha1, ha2⟩ := hcomb hpos
    set uL := pL ++ dAs; set uM := pM ++ dBs
    set rL := (uL.drop (j + 1)).reverse; set rM := (uM.drop j).reverse
    have hrlen : rL.length = rM.length := by simp [rL, rM, List.length_drop]; omega
    have hrmpos : 0 < rM.length := by simp [rM, uM, List.length_drop]; omega
    exact hP (leftPath_stack_into_L (as := rL) (bs := rM) hrlen
      (List.nodup_reverse.mpr (hndL.sublist (List.drop_sublist _ _)))
      (List.nodup_reverse.mpr (hndM.sublist (List.drop_sublist _ _)))
      (fun z hz => hmL z (List.mem_of_mem_drop (List.mem_reverse.mp hz)))
      (fun z hz => hmM z (List.mem_of_mem_drop (List.mem_reverse.mp hz)))
      (hLf's.trans hLf_sub) (hMf's.trans hMf_sub) hredF
      (fun q hq => by
        simp only [rL, rM, List.getElem_reverse, List.length_drop, List.getElem_drop]
        simp only [rM, List.length_reverse, List.length_drop] at hq
        have hidx : j + (uM.length - j - 1 - q) + 1 =
            j + 1 + (uL.length - (j + 1) - 1 - q) := by omega
        exact G.adj_symm (by simpa [hidx] using ha2 (j + (uM.length - j - 1 - q)) (by omega)))
      (fun q hq => by
        simp only [rL, rM, List.getElem_reverse, List.length_drop, List.getElem_drop]
        simp only [rL, List.length_reverse, List.length_drop] at hq
        have hidx : j + 1 + (uL.length - (j + 1) - 1 - (q + 1)) =
            j + (uM.length - j - 1 - q) := by omega
        exact G.adj_symm (by simpa [hidx] using ha1 (j + (uM.length - j - 1 - q)) (by omega)))
      hx (fun _ => by
        have el : rM[rM.length - 1]'(by omega) = pM[j]'hj := by
          simp only [rM, List.getElem_reverse, List.length_reverse, List.length_drop,
            Nat.sub_self, List.getElem_drop, Nat.add_zero, uM]
          exact List.getElem_append_left hj
        rwa [el])
      (by simp [rL, uL, List.length_drop]; omega))
  · have hpos : 0 < pL.length := by omega
    have hdt : dt = dAs.length := if_neg (by omega)
    obtain ⟨hlen, hndL, hndM, hmL, hmM, ha1, ha2⟩ := hcomb hpos
    set uL := pL ++ dAs; set uM := pM ++ dBs
    set rL := (uL.drop i).reverse; set rM := (uM.drop i).reverse
    have hrlen : rL.length = rM.length + 1 := by
      have : i < uL.length := by simp only [uL, List.length_append]; omega
      simp only [rL, rM, List.length_reverse, List.length_drop]; omega
    exact hP (leftPath_stack_into_M (as := rL) (bs := rM) hrlen
      (List.nodup_reverse.mpr (hndL.sublist (List.drop_sublist _ _)))
      (List.nodup_reverse.mpr (hndM.sublist (List.drop_sublist _ _)))
      (fun z hz => hmL z (List.mem_of_mem_drop (List.mem_reverse.mp hz)))
      (fun z hz => hmM z (List.mem_of_mem_drop (List.mem_reverse.mp hz)))
      (hLf's.trans hLf_sub) (hMf's.trans hMf_sub) hredF
      (fun q hq => by
        simp only [rL, rM, List.getElem_reverse, List.length_drop, List.getElem_drop]
        simp only [rM, List.length_reverse, List.length_drop] at hq
        have hidx : i + (uM.length - i - 1 - q) + 1 =
            i + (uL.length - i - 1 - q) := by omega
        exact G.adj_symm (by simpa [hidx] using ha2 (i + (uM.length - i - 1 - q)) (by omega)))
      (fun q hq => by
        simp only [rL, rM, List.getElem_reverse, List.length_drop, List.getElem_drop]
        simp only [rL, List.length_reverse, List.length_drop] at hq
        have hidx : i + (uL.length - i - 1 - (q + 1)) =
            i + (uM.length - i - 1 - q) := by omega
        exact G.adj_symm (by simpa [hidx] using ha1 (i + (uM.length - i - 1 - q)) (by omega)))
      hy (by
        have el : rL[rL.length - 1]'(by omega) = pL[i]'hi := by
          simp only [rL, List.getElem_reverse, List.length_reverse, List.length_drop,
            Nat.sub_self, List.getElem_drop, Nat.add_zero, uL]
          exact List.getElem_append_left hi
        rwa [el])
      (by simp [rL, uL, List.length_drop]; omega))

private lemma min_eq_or {a b : ℕ} : (min a b = a ∧ a ≤ b) ∨ (min a b = b ∧ b < a) :=
  if h : a ≤ b then .inl ⟨Nat.min_eq_left h, h⟩
  else .inr ⟨Nat.min_eq_right (Nat.le_of_not_le h), Nat.lt_of_not_le h⟩

private lemma two_way_relax {n s k c : ℕ} (h : min n ((n + 1 - k) + (n + s - k)) ≤ c) :
    n ≤ c ∨ 2 * n + 1 + s ≤ c + 2 * k := by omega

private lemma le_add_min {m a b c d : ℕ} (h1 : m ≤ a + c) (h2 : m ≤ a + d)
    (h3 : m ≤ b + c) (h4 : m ≤ b + d) : m ≤ min a b + min c d := by
  rcases min_eq_or (a := a) (b := b) with ⟨e, _⟩ | ⟨e, _⟩ <;>
    rcases min_eq_or (a := c) (b := d) with ⟨f, _⟩ | ⟨f, _⟩ <;> (rw [e, f]; assumption)

private lemma split_rs {m a₁ b₁ a₂ b₂ : ℕ} (hm : 3 ≤ m) (ha : 0 < a₁) (hb : 0 < b₁)
    (hc : 0 < a₂) (hd : 0 < b₂) (hs : m ≤ min a₁ b₁ + min a₂ b₂) :
    ∃ r s, 1 ≤ r ∧ 1 ≤ s ∧ r + s = m ∧ (r ≤ a₁ ∧ r ≤ b₁) ∧ (s ≤ a₂ ∧ s ≤ b₂) :=
  ⟨min (min a₁ b₁) (m - 1), m - min (min a₁ b₁) (m - 1),
    by omega, by omega, by omega, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma pos_of_fx {m cLd cMd cLf cMf cLf' cMf' eL eM cL cM nL nM : ℕ}
    (hm : 3 ≤ m) (hL : cLf + cLd + nL = 2 * m + 1) (hM : cMf + cMd + nM = 2 * m - 1)
    (hsh : nL = nM ∨ nL = nM + 1) (hdm : cLd + cMd = m + 1) (hw0 : 2 ≤ cLd ∧ 2 ≤ cMd)
    (hec : eL + eM + cL + cM ≤ 1) (hLf' : cLf' = cLf - cL) (hMf' : cMf' = cMf - cM)
    (hfx : min cLf' (cMf' + 1) < m) : 0 < nL := by
  rcases min_lt_iff.mp hfx with _ | _ <;> rcases hsh with _ | _ <;> omega

private lemma bip_close_false {m cLd cMd cLf cMf cLf' cMf' eL eM cL cM nL nM dt cAM cAL : ℕ}
    (hm : 3 ≤ m) (hL : cLf + cLd + nL = 2 * m + 1) (hM : cMf + cMd + nM = 2 * m - 1)
    (hsh : nL = nM ∨ nL = nM + 1) (hdm : cLd + cMd = m + 1) (hw0 : 2 ≤ cLd ∧ 2 ≤ cMd)
    (hec : eL + eM + cL + cM ≤ 1) (hLf' : cLf' = cLf - cL) (hMf' : cMf' = cMf - cM)
    (hdt : dt = if nL = nM then min (cLd - eL) (cMd - eM + 1) else min (cLd - eL) (cMd - eM))
    (hfx : min cLf' (cMf' + 1) < m) (hpd : nL + dt < m)
    (hiM : min nM ((nM + 1 - (m - min cLf' (cMf' + 1))) +
      (nM + (nL - nM + dt) - (m - min cLf' (cMf' + 1)))) ≤ cAM)
    (hiL : min nL ((nL + 1 - (m - min cLf' cMf')) +
      (nL + (dt + 1) - (m - min cLf' cMf'))) ≤ cAL)
    (hnA : ¬ (m ≤ cMd + cAM ∧ m ≤ cLf ∧ m - 1 ≤ cLf')) :
    m ≤ cLd + cAL ∧ m ≤ cMf ∧ m - 1 ≤ cMf' := by
  have gM := two_way_relax hiM; have gL := two_way_relax hiL; clear hiM hiL
  have hd2 : (nL = nM ∧ ((dt = cLd - eL ∧ cLd - eL ≤ cMd - eM + 1) ∨
        (dt = cMd - eM + 1 ∧ cMd - eM + 1 < cLd - eL))) ∨
      (nL = nM + 1 ∧ ((dt = cLd - eL ∧ cLd - eL ≤ cMd - eM) ∨
        (dt = cMd - eM ∧ cMd - eM < cLd - eL))) := by
    clear gM gL hfx hnA; rcases hsh with hs | hs
    · rw [if_pos hs] at hdt
      exact .inl ⟨hs, (min_eq_or (a := cLd - eL) (b := cMd - eM + 1)).imp
        (fun h => ⟨hdt.trans h.1, h.2⟩) (fun h => ⟨hdt.trans h.1, h.2⟩)⟩
    · rw [if_neg (Nat.ne_of_gt (by omega))] at hdt
      exact .inr ⟨hs, (min_eq_or (a := cLd - eL) (b := cMd - eM)).imp
        (fun h => ⟨hdt.trans h.1, h.2⟩) (fun h => ⟨hdt.trans h.1, h.2⟩)⟩
  clear hdt hsh; by_cases hcmp : cMf' + 1 ≤ cLf'
  · rw [Nat.min_eq_right hcmp] at hfx gM; clear gL
    have hm1 : m ≤ cMd + nM := by clear hd2 gM hnA; omega
    have hdL : (nL = nM ∨ nL = nM + 1) ∧ dt = cLd - eL := by
      clear gM hnA; rcases hd2 with ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ | ⟨_, ⟨_, _⟩ | ⟨_, _⟩⟩ <;> omega
    clear hd2; exfalso; apply hnA
    refine ⟨?_, by clear gM hnA; omega, by clear gM hnA; omega⟩
    clear hnA; rcases gM with _ | _
    · omega
    · rcases hdL with ⟨_ | _, _⟩ <;> omega
  · have hlt : cLf' < cMf' + 1 := Nat.lt_of_not_le hcmp
    rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at hfx
    rw [Nat.min_eq_left (Nat.le_of_lt_succ hlt)] at gL; clear gM hnA hcmp hlt
    have hdn : m + 1 ≤ cLd + nL := by clear hd2 gL; omega
    have hdM : nL = nM ∧ dt = cMd - eM + 1 ∨ nL = nM + 1 ∧ dt = cMd - eM := by
      clear gL; rcases hd2 with ⟨s, ⟨e, _⟩ | ⟨e, _⟩⟩ | ⟨s, ⟨e, _⟩ | ⟨e, _⟩⟩ <;> omega
    clear hd2; have hm2 : cMd + nM + 2 ≤ m + eM := by rcases hdM with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    refine ⟨?_, by clear hdM gL; omega, by clear hdM gL; omega⟩
    rcases gL with _ | _
    · omega
    · rcases hdM with ⟨_, _⟩ | ⟨_, _⟩ <;> omega

private lemma bip_close_trueL {m cLd cMd cLf cMf nL dt cAM cAL : ℕ}
    (hm : 3 ≤ m) (hL : cLf + cLd + nL = 2 * m + 1) (hM : cMf + cMd + nL = 2 * m - 1)
    (hdm : cLd + cMd = m + 1) (hpos : 1 ≤ nL) (hcL : 2 ≤ cLd) (hdt : dt = 1)
    (hfx : min cLf (cMf + 1) < m) (hpd : nL + dt < m)
    (hiM : min nL ((nL + 1 - (m - min cLf (cMf + 1))) +
      (nL + (nL - nL + dt) - (m - min cLf (cMf + 1)))) ≤ cAM)
    (hiL : min nL ((nL + 1 - (m - min cLf cMf)) +
      (nL + (dt + 1) - (m - min cLf cMf))) ≤ cAL)
    (hnA : ¬ (m ≤ cMd + cAM ∧ m ≤ cLf)) (hnB : ¬ (m ≤ cLd + cAL ∧ m ≤ cMf)) :
    m ≤ nL + min cLf cMf ∧ 0 < cMf ∧ 0 < cMd ∧
      m ≤ min (cLd - 1 + cAL) cMf + min (cLf + 1) cMd ∧ m ≤ nL + min (cLd - 1) cMd := by
  have gM := two_way_relax hiM; have gL := two_way_relax hiL; clear hiM hiL
  have hcore : m ≤ nL + cLf ∧ m ≤ nL + cMf ∧ 0 < cMf ∧ 0 < cMd ∧
      m ≤ cLd - 1 + cAL + (cLf + 1) ∧ m ≤ cLd - 1 + cAL + cMd ∧
      m ≤ cMf + (cLf + 1) ∧ m ≤ cMf + cMd ∧ m ≤ nL + (cLd - 1) ∧ m ≤ nL + cMd := by
    by_cases hcmp : cMf + 1 ≤ cLf
    · rw [Nat.min_eq_right hcmp] at hfx gM
      rw [Nat.min_eq_right (Nat.le_trans (Nat.le_succ _) hcmp)] at gL
      rcases gM with _ | _ <;> rcases gL with _ | _ <;> omega
    · have hlt := Nat.lt_of_not_le hcmp; clear hcmp
      rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at hfx gM
      rw [Nat.min_eq_left (Nat.le_of_lt_succ hlt)] at gL
      rcases gM with _ | _ <;> rcases gL with _ | _ <;> omega
  rcases hcore with ⟨a1, a2, a3, a4, b1, b2, b3, b4, d1, d2⟩
  refine ⟨?_, a3, a4, le_add_min b1 b2 b3 b4, ?_⟩
  · rcases min_eq_or (a := cLf) (b := cMf) with ⟨e, _⟩ | ⟨e, _⟩ <;> (rw [e]; assumption)
  · rcases min_eq_or (a := cLd - 1) (b := cMd) with ⟨e, _⟩ | ⟨e, _⟩ <;> (rw [e]; assumption)

private lemma bip_close_trueM {m cLd cMd cLf cMf nM dt cAM cAL : ℕ}
    (hm : 3 ≤ m) (hL : cLf + cLd + (nM + 1) = 2 * m + 1) (hM : cMf + cMd + nM = 2 * m - 1)
    (hdm : cLd + cMd = m + 1) (hcM : 2 ≤ cMd) (hdt : dt = 0)
    (hfx : min cLf (cMf + 1) < m) (hpd : nM + 1 + dt < m)
    (hiM : min nM ((nM + 1 - (m - min cLf (cMf + 1))) +
      (nM + (nM + 1 - nM + dt) - (m - min cLf (cMf + 1)))) ≤ cAM)
    (hiL : min (nM + 1) ((nM + 1 + 1 - (m - min cLf cMf)) +
      (nM + 1 + (dt + 1) - (m - min cLf cMf))) ≤ cAL)
    (hnA : ¬ (m ≤ cMd + cAM ∧ m ≤ cLf)) (hnB : ¬ (m ≤ cLd + cAL ∧ m ≤ cMf)) :
    0 < nM ∧ m ≤ nM + min cLf (cMf + 1) ∧ 0 < cLf ∧ 0 < cLd ∧
      m ≤ min cLd (cMf + 1) + min cLf (cMd - 1 + cAM) ∧ m ≤ nM + min cLd cMd := by
  have gM := two_way_relax hiM; have gL := two_way_relax hiL; clear hiM hiL
  have hcore : 0 < nM ∧ m ≤ nM + cLf ∧ m ≤ nM + (cMf + 1) ∧ 0 < cLf ∧ 0 < cLd ∧
      m ≤ cLd + cLf ∧ m ≤ cLd + (cMd - 1 + cAM) ∧
      m ≤ cMf + 1 + cLf ∧ m ≤ cMf + 1 + (cMd - 1 + cAM) ∧ m ≤ nM + cLd ∧ m ≤ nM + cMd := by
    by_cases hcmp : cMf + 1 ≤ cLf
    · rw [Nat.min_eq_right hcmp] at hfx gM
      rw [Nat.min_eq_right (Nat.le_trans (Nat.le_succ _) hcmp)] at gL
      rcases gM with _ | _ <;> rcases gL with _ | _ <;> omega
    · have hlt := Nat.lt_of_not_le hcmp; clear hcmp
      rw [Nat.min_eq_left (Nat.le_of_lt hlt)] at hfx gM
      rw [Nat.min_eq_left (Nat.le_of_lt_succ hlt)] at gL
      rcases gM with _ | _ <;> rcases gL with _ | _ <;> omega
  rcases hcore with ⟨a0, a1, a2, a3, a4, b1, b2, b3, b4, d1, d2⟩
  refine ⟨a0, ?_, a3, a4, le_add_min b1 b2 b3 b4, ?_⟩
  · rcases min_eq_or (a := cLf) (b := cMf + 1) with ⟨e, _⟩ | ⟨e, _⟩ <;> (rw [e]; assumption)
  · rcases min_eq_or (a := cLd) (b := cMd) with ⟨e, _⟩ | ⟨e, _⟩ <;> (rw [e]; assumption)

private lemma bip_close_all {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {L₀ M₀ Lf Mf Lf' Mf' Ld' Md'
    abM abL : Finset V} {st : BipDfsState G L₀ M₀} {m eL eM cL cM dt : ℕ} {ab : Bool}
    (hm : 3 ≤ m) (hP : ¬ HasBipartiteLeftPath G L₀ M₀ m)
    (hblue : ∀ {x y : V}, x ∈ L₀ → y ∈ M₀ → ¬ G.Adj x y → Gᶜ.Adj x y)
    (hred_of : ∀ {x y : V}, x ∈ L₀ → y ∈ M₀ → ¬ Gᶜ.Adj x y → G.Adj x y)
    (hdm : st.Ld.card + st.Md.card = m + 1) (hw0 : 1 < st.Ld.card ∧ 1 < st.Md.card)
    (hLf_sub : Lf ⊆ L₀) (hMf_sub : Mf ⊆ M₀)
    (hLfd : Disjoint st.Ld Lf) (hMfd : Disjoint st.Md Mf)
    (hfLc : Lf.card + st.Ld.card + st.pL.length = 2 * m + 1)
    (hfMc : Mf.card + st.Md.card + st.pM.length = 2 * m - 1)
    (hLd_Mf : ∀ a ∈ st.Ld, ∀ b ∈ Mf, Gᶜ.Adj a b)
    (hLf_Md : ∀ a ∈ Lf, ∀ b ∈ st.Md, Gᶜ.Adj a b)
    (hLf's : Lf' ⊆ Lf) (hMf's : Mf' ⊆ Mf) (hLd's : Ld' ⊆ st.Ld) (hMd's : Md' ⊆ st.Md)
    (hec : eL + eM + cL + cM ≤ 1)
    (hLf'c : Lf'.card = Lf.card - cL) (hMf'c : Mf'.card = Mf.card - cM)
    (hLd'c : Ld'.card = st.Ld.card - eL) (hMd'c : Md'.card = st.Md.card - eM)
    (hredD : ∀ x ∈ Ld', ∀ y ∈ Md', G.Adj x y)
    (hfx_lt : min Lf'.card (Mf'.card + 1) < m)
    (habF : ab = false → dt = if st.pL.length = st.pM.length then min Ld'.card (Md'.card + 1)
      else min Ld'.card Md'.card)
    (habT : ab = true →
      (st.pL.length = st.pM.length ∧ eL = 1 ∧ eM = 0 ∧ cL = 0 ∧ cM = 0 ∧ dt = 1 ∧
        ∃ a₀ ∈ st.Ld, Ld' = st.Ld.erase a₀ ∧ ∀ y ∈ st.Md, ¬ G.Adj a₀ y) ∨
      (st.pL.length = st.pM.length + 1 ∧ eL = 0 ∧ eM = 1 ∧ cL = 0 ∧ cM = 0 ∧ dt = 0 ∧
        ∃ b₀ ∈ st.Md, Md' = st.Md.erase b₀ ∧ ∀ x ∈ st.Ld, ¬ G.Adj x b₀))
    (hdt_lt : 0 < st.pL.length → st.pL.length + dt < m)
    (habM_props : abM ⊆ M₀ ∧ Disjoint st.Md abM ∧ ∀ b ∈ abM, ∀ a ∈ Lf', Gᶜ.Adj a b)
    (habL_props : abL ⊆ L₀ ∧ Disjoint st.Ld abL ∧ ∀ a ∈ abL, ∀ b ∈ Mf', Gᶜ.Adj a b)
    (habM_mem : ∀ y ∈ abM, y ∉ Mf) (habL_mem : ∀ x ∈ abL, x ∉ Lf)
    (habM_last : m ≤ st.pM.length + min Lf'.card (Mf'.card + 1) → ∀ h : 0 < st.pM.length,
      st.pM[st.pM.length - 1]'(Nat.sub_lt h Nat.one_pos) ∈ abM)
    (habL_last : m ≤ st.pL.length + min Lf'.card Mf'.card → ∀ h : 0 < st.pL.length,
      st.pL[st.pL.length - 1]'(Nat.sub_lt h Nat.one_pos) ∈ abL)
    (hidxM_ge : min st.pM.length
      ((st.pM.length + 1 - (m - min Lf'.card (Mf'.card + 1))) +
        (st.pM.length + (st.pL.length - st.pM.length + dt) -
          (m - min Lf'.card (Mf'.card + 1)))) ≤ abM.card)
    (hidxL_ge : min st.pL.length
      ((st.pL.length + 1 - (m - min Lf'.card Mf'.card)) +
        (st.pL.length + (dt + 1) - (m - min Lf'.card Mf'.card))) ≤ abL.card) :
    HasBipartiteEvenCycle Gᶜ L₀ M₀ m := by
  have hsh := st.hshape
  have hpos : 0 < st.pL.length := pos_of_fx hm hfLc hfMc hsh hdm hw0 hec hLf'c hMf'c hfx_lt
  have hwayA : m ≤ st.Md.card + abM.card → m ≤ Lf.card → m - 1 ≤ Lf'.card →
      HasBipartiteEvenCycle Gᶜ L₀ M₀ m := fun h1 h2 h3 =>
    evenCycle_symm (Nat.le_of_succ_le (Nat.le_of_succ_le hm)) <| evenCycle_of_almost_biclique
      (Nat.le_of_succ_le hm) (Finset.union_subset st.hMd habM_props.1)
      Finset.subset_union_left hLf_sub hLf's
      (by rwa [Finset.card_union_of_disjoint habM_props.2.1]) hw0.2 h3 h2
      (fun b hb a ha => Gᶜ.adj_symm <|
        (Finset.mem_union.mp hb).elim (hLf_Md a (hLf's ha) b) (habM_props.2.2 b · a ha))
      (fun b hb a ha => Gᶜ.adj_symm (hLf_Md a ha b hb))
  have hwayB : m ≤ st.Ld.card + abL.card → m ≤ Mf.card → m - 1 ≤ Mf'.card →
      HasBipartiteEvenCycle Gᶜ L₀ M₀ m := fun h1 h2 h3 =>
    evenCycle_of_almost_biclique (Nat.le_of_succ_le hm)
      (Finset.union_subset st.hLd habL_props.1) Finset.subset_union_left hMf_sub hMf's
      (by rwa [Finset.card_union_of_disjoint habL_props.2.1]) hw0.1 h3 h2
      (fun a ha b hb =>
        (Finset.mem_union.mp ha).elim (hLd_Mf a · b (hMf's hb)) (habL_props.2.2 a · b hb)) hLd_Mf
  cases h_ab : ab
  · have hdt : dt = if st.pL.length = st.pM.length then min (st.Ld.card - eL) (st.Md.card - eM + 1)
        else min (st.Ld.card - eL) (st.Md.card - eM) := by
      rw [← hLd'c, ← hMd'c]; exact habF h_ab
    by_cases hA : m ≤ st.Md.card + abM.card ∧ m ≤ Lf.card ∧ m - 1 ≤ Lf'.card
    · exact hwayA hA.1 hA.2.1 hA.2.2
    · obtain ⟨b1, b2, b3⟩ := bip_close_false hm hfLc hfMc hsh hdm hw0 hec hLf'c hMf'c hdt
        hfx_lt (hdt_lt hpos) hidxM_ge hidxL_ge hA
      exact hwayB b1 b2 b3
  · rcases habT h_ab with
      ⟨heq, heL, heM, hcL, hcM, hdt, a₀, ha₀Ld, _, ha₀blue⟩ |
      ⟨hsucc, heL, heM, hcL, hcM, hdt, b₀, hb₀Md, _, hb₀blue⟩
    · have hLf'eq : Lf' = Lf := Finset.eq_of_subset_of_card_le hLf's (by rw [hLf'c, hcL]; simp)
      have hMf'eq : Mf' = Mf := Finset.eq_of_subset_of_card_le hMf's (by rw [hMf'c, hcM]; simp)
      by_cases hA : m ≤ st.Md.card + abM.card ∧ m ≤ Lf.card
      · exact hwayA hA.1 hA.2 (hLf'eq.symm ▸ Nat.le_trans (Nat.sub_le m 1) hA.2)
      by_cases hB : m ≤ st.Ld.card + abL.card ∧ m ≤ Mf.card
      · exact hwayB hB.1 hB.2 (hMf'eq.symm ▸ Nat.le_trans (Nat.sub_le m 1) hB.2)
      have hclL := bip_close_trueL hm hfLc (heq ▸ hfMc) hdm hpos hw0.1 hdt
        (hLf'eq ▸ hMf'eq ▸ hfx_lt) (hdt_lt hpos)
        (by simpa only [hLf'eq, hMf'eq, heq] using hidxM_ge)
        (by simpa only [hLf'eq, hMf'eq] using hidxL_ge) hA hB
      clear hidxM_ge hidxL_ge hfx_lt; by_cases hbm : ∃ a₁ ∈ abL, ∃ y₁ ∈ st.Md, Gᶜ.Adj a₁ y₁
      · obtain ⟨a₁, ha₁, y₁, hy₁, hay₁⟩ := hbm
        obtain ⟨y₂, hy₂⟩ := Finset.card_pos.mp hclL.2.1
        let A₁ := st.Ld.erase a₀ ∪ abL; let A₂ := insert a₀ Lf
        have hAd : Disjoint A₁ A₂ := Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rcases Finset.mem_insert.mp hz2 with rfl | hzLf
          · exact (Finset.mem_union.mp hz1).elim (fun g => (Finset.mem_erase.mp g).1 rfl)
              (Finset.disjoint_left.mp habL_props.2.1 ha₀Ld)
          · exact (Finset.mem_union.mp hz1).elim
              (fun g => Finset.disjoint_left.mp hLfd (Finset.mem_of_mem_erase g) hzLf)
              fun g => habL_mem z g hzLf
        have hA₁c : A₁.card = st.Ld.card - 1 + abL.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left
            (Finset.erase_subset _ _) habL_props.2.1), Finset.card_erase_of_mem ha₀Ld]
        have hA₂c : A₂.card = Lf.card + 1 :=
          Finset.card_insert_of_notMem fun g => Finset.disjoint_left.mp hLfd ha₀Ld g
        have hsum_rs : m ≤ min A₁.card Mf.card + min A₂.card st.Md.card :=
          hA₁c.symm ▸ hA₂c.symm ▸ hclL.2.2.2.1
        obtain ⟨r, s, hr1, hs1, hrs, hrb, hsb⟩ := split_rs hm
          (Finset.card_pos.mpr ⟨a₁, Finset.mem_union_right _ ha₁⟩) (Finset.card_pos.mpr ⟨y₂, hy₂⟩)
          (Finset.card_pos.mpr ⟨a₀, Finset.mem_insert_self a₀ Lf⟩) (Finset.card_pos.mpr ⟨y₁, hy₁⟩)
          hsum_rs
        exact evenCycle_of_two_biclique_bridges hr1 hs1 hrs
          (Finset.union_subset ((Finset.erase_subset _ _).trans st.hLd) habL_props.1)
          (Finset.insert_subset_iff.mpr ⟨st.hLd ha₀Ld, hLf_sub⟩) hAd hMf_sub st.hMd hMfd.symm
          hrb hsb
          (fun a ha b hb => (Finset.mem_union.mp ha).elim
            (fun g => hLd_Mf a (Finset.mem_of_mem_erase g) b hb)
            fun g => habL_props.2.2 a g b (hMf'eq.symm ▸ hb))
          (fun a ha b hb => (Finset.mem_insert.mp ha).elim
            (fun e => e ▸ hblue (st.hLd ha₀Ld) (st.hMd hb) (ha₀blue b hb)) (hLf_Md a · b hb))
          (Finset.mem_union_right _ ha₁) hy₂ (Finset.mem_insert_self a₀ Lf) hy₁
          hay₁ (hLd_Mf a₀ ha₀Ld y₂ hy₂)
      · push Not at hbm
        obtain ⟨y₀, hy₀⟩ := Finset.card_pos.mp hclL.2.2.1
        have hMd'eq : Md' = st.Md := Finset.eq_of_subset_of_card_le hMd's (by rw [hMd'c, heM]; simp)
        exact (hP (leftPath_stack_into_M (as := st.pL) (bs := st.pM.take (st.pL.length - 1))
          (by rw [List.length_take, Nat.min_eq_left (heq ▸ Nat.sub_le _ 1),
              Nat.sub_add_cancel hpos])
          st.hpL_nd (st.hpM_nd.sublist (List.take_sublist _ _))
          (fun x hx => ⟨(st.hpL_sub x hx).1, fun g => (st.hpL_sub x hx).2 (hLd's g)⟩)
          (fun y hy => ⟨(st.hpM_sub y (List.mem_of_mem_take hy)).1,
            fun g => (st.hpM_sub y (List.mem_of_mem_take hy)).2 (hMd's g)⟩)
          (hLd's.trans st.hLd) (hMd's.trans st.hMd) hredD
          (fun q hq => by
            rw [List.length_take] at hq; rw [List.getElem_take]
            exact st.hadj1 q (Nat.lt_of_lt_of_le hq (Nat.min_le_right _ _)))
          (fun q hq => by rw [List.getElem_take]; exact st.hadj2 q hq) (hMd'eq.symm ▸ hy₀)
          (hred_of (st.hpL_sub _ (List.getElem_mem _)).1 (st.hMd hy₀)
            (hbm _ (habL_last (by simpa only [hLf'eq, hMf'eq] using hclL.1) hpos) y₀ hy₀))
          (by have := hclL.2.2.2.2; rw [hLd'c, hMd'c, heL, heM]; simpa using this))).elim
    · have hLf'eq : Lf' = Lf := Finset.eq_of_subset_of_card_le hLf's (by rw [hLf'c, hcL]; simp)
      have hMf'eq : Mf' = Mf := Finset.eq_of_subset_of_card_le hMf's (by rw [hMf'c, hcM]; simp)
      by_cases hA : m ≤ st.Md.card + abM.card ∧ m ≤ Lf.card
      · exact hwayA hA.1 hA.2 (hLf'eq.symm ▸ Nat.le_trans (Nat.sub_le m 1) hA.2)
      by_cases hB : m ≤ st.Ld.card + abL.card ∧ m ≤ Mf.card
      · exact hwayB hB.1 hB.2 (hMf'eq.symm ▸ Nat.le_trans (Nat.sub_le m 1) hB.2)
      have hclM := bip_close_trueM hm (hsucc ▸ hfLc) hfMc hdm hw0.2 hdt
        (hLf'eq ▸ hMf'eq ▸ hfx_lt) (hsucc ▸ hdt_lt hpos)
        (by simpa only [hLf'eq, hMf'eq, hsucc] using hidxM_ge)
        (by simpa only [hLf'eq, hMf'eq, hsucc] using hidxL_ge) hA hB
      clear hidxM_ge hidxL_ge hfx_lt; by_cases hbm : ∃ x₁ ∈ st.Ld, ∃ y₁ ∈ abM, Gᶜ.Adj x₁ y₁
      · obtain ⟨x₁, hx₁, y₁, hy₁, hxy₁⟩ := hbm
        obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp hclM.2.2.1
        let B₁ := insert b₀ Mf; let B₂ := st.Md.erase b₀ ∪ abM
        have hBd : Disjoint B₁ B₂ := Finset.disjoint_left.mpr fun z hz1 hz2 => by
          rcases Finset.mem_insert.mp hz1 with rfl | hzMf
          · exact (Finset.mem_union.mp hz2).elim (fun g => (Finset.mem_erase.mp g).1 rfl)
              (Finset.disjoint_left.mp habM_props.2.1 hb₀Md)
          · exact (Finset.mem_union.mp hz2).elim
              (fun g => Finset.disjoint_left.mp hMfd (Finset.mem_of_mem_erase g) hzMf)
              fun g => habM_mem z g hzMf
        have hB₁c : B₁.card = Mf.card + 1 :=
          Finset.card_insert_of_notMem fun g => Finset.disjoint_left.mp hMfd hb₀Md g
        have hB₂c : B₂.card = st.Md.card - 1 + abM.card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left
            (Finset.erase_subset _ _) habM_props.2.1), Finset.card_erase_of_mem hb₀Md]
        have hsum_rs : m ≤ min st.Ld.card B₁.card + min Lf.card B₂.card :=
          hB₁c.symm ▸ hB₂c.symm ▸ hclM.2.2.2.2.1
        obtain ⟨r, s, hr1, hs1, hrs, hrb, hsb⟩ := split_rs hm (Finset.card_pos.mpr ⟨x₁, hx₁⟩)
          (Finset.card_pos.mpr ⟨b₀, Finset.mem_insert_self b₀ Mf⟩) (Finset.card_pos.mpr ⟨x₂, hx₂⟩)
          (Finset.card_pos.mpr ⟨y₁, Finset.mem_union_right _ hy₁⟩) hsum_rs
        exact evenCycle_of_two_biclique_bridges hr1 hs1 hrs st.hLd hLf_sub hLfd
          (Finset.insert_subset_iff.mpr ⟨st.hMd hb₀Md, hMf_sub⟩)
          (Finset.union_subset ((Finset.erase_subset _ _).trans st.hMd) habM_props.1) hBd
          hrb hsb
          (fun a ha b hb => (Finset.mem_insert.mp hb).elim
            (fun e => e ▸ hblue (st.hLd ha) (st.hMd hb₀Md) (hb₀blue a ha)) (hLd_Mf a ha b))
          (fun a ha b hb => (Finset.mem_union.mp hb).elim
            (fun g => hLf_Md a ha b (Finset.mem_of_mem_erase g))
            fun g => habM_props.2.2 b g a (hLf'eq.symm ▸ ha))
          hx₁ (Finset.mem_insert_self b₀ Mf) hx₂ (Finset.mem_union_right _ hy₁)
          hxy₁ (hLf_Md x₂ hx₂ b₀ hb₀Md)
      · push Not at hbm
        have hpmpos := hclM.1; obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp hclM.2.2.2.1
        have hLd'eq : Ld' = st.Ld := Finset.eq_of_subset_of_card_le hLd's (by rw [hLd'c, heL]; simp)
        exact (hP (leftPath_stack_into_L (as := st.pL.take st.pM.length) (bs := st.pM)
          (by rw [List.length_take, Nat.min_eq_left (hsucc ▸ Nat.le_succ _)])
          (st.hpL_nd.sublist (List.take_sublist _ _)) st.hpM_nd
          (fun x hx => ⟨(st.hpL_sub x (List.mem_of_mem_take hx)).1,
            fun g => (st.hpL_sub x (List.mem_of_mem_take hx)).2 (hLd's g)⟩)
          (fun y hy => ⟨(st.hpM_sub y hy).1, fun g => (st.hpM_sub y hy).2 (hMd's g)⟩)
          (hLd's.trans st.hLd) (hMd's.trans st.hMd) hredD
          (fun q hq => by rw [List.getElem_take]; exact st.hadj1 q hq)
          (fun q hq => by
            rw [List.length_take] at hq; rw [List.getElem_take]
            exact st.hadj2 q (lt_of_lt_of_le hq (Nat.min_le_right _ _)))
          (hLd'eq.symm ▸ hx₀)
          (fun _ => G.adj_symm (hred_of (st.hLd hx₀) (st.hpM_sub _ (List.getElem_mem _)).1
            (hbm x₀ hx₀ _ (habM_last (by simpa only [hLf'eq, hMf'eq] using hclM.2.1) hpmpos))))
          (by have := hclM.2.2.2.2.2
              rw [hLd'c, hMd'c, heL, heM, List.length_take,
                Nat.min_eq_left (hsucc ▸ Nat.le_succ _), Nat.sub_zero,
                Nat.sub_add_cancel (Nat.le_of_lt hw0.2)]; exact this))).elim

/-- **Asymmetric Bipartite Path-Cycle Ramsey Theorem (Pillar 2)**: for every `m ≥ 3`, every simple
graph `G` on `V`, and every pair of disjoint subsets `L, M ⊆ V` with `2 * m + 1 ≤ L.card` and
`2 * m - 1 ≤ M.card`, either `G` contains an `L`-ended alternating path of order `2 * m - 1` or
`Gᶜ` contains an alternating even cycle of length `2 * m` across `(L, M)`. -/
theorem bipartite_leftPath_or_evenCycle {V : Type*} (G : SimpleGraph V)
    {L M : Finset V} {m : ℕ} (hm : 3 ≤ m) (hdisj : Disjoint L M)
    (hLc : 2 * m + 1 ≤ L.card) (hMc : 2 * m - 1 ≤ M.card) :
    HasBipartiteLeftPath G L M m ∨ HasBipartiteEvenCycle Gᶜ L M m := by
  suffices ∀ [DecidableEq V] [DecidableRel G.Adj],
      HasBipartiteLeftPath G L M m ∨ HasBipartiteEvenCycle Gᶜ L M m from
    @this (Classical.typeDecidableEq V) (Classical.decRel G.Adj)
  intro _ _
  obtain ⟨L₀, hL₀, hL₀c⟩ := Finset.exists_subset_card_eq hLc
  obtain ⟨M₀, hM₀, hM₀c⟩ := Finset.exists_subset_card_eq hMc
  have hdj : Disjoint L₀ M₀ := Finset.disjoint_left.mpr fun _ hx hy =>
    Finset.disjoint_left.mp hdisj (hL₀ hx) (hM₀ hy)
  have hliftP : HasBipartiteLeftPath G L₀ M₀ m → HasBipartiteLeftPath G L M m :=
    fun ⟨a, b, ha, hb, h⟩ => ⟨a, b, fun i => hL₀ (ha i), fun j => hM₀ (hb j), h⟩
  have hliftC : HasBipartiteEvenCycle Gᶜ L₀ M₀ m → HasBipartiteEvenCycle Gᶜ L M m :=
    fun ⟨a, b, ha, hb, h⟩ => ⟨a, b, fun i => hL₀ (ha i), fun j => hM₀ (hb j), h⟩
  by_cases hP : HasBipartiteLeftPath G L₀ M₀ m
  · exact .inl (hliftP hP)
  refine .inr (hliftC ?_)
  have hblue : ∀ {x y : V}, x ∈ L₀ → y ∈ M₀ → ¬ G.Adj x y → Gᶜ.Adj x y := fun hx hy hn =>
    (SimpleGraph.compl_adj _ _ _).mpr ⟨fun e => Finset.disjoint_left.mp hdj hx (e ▸ hy), hn⟩
  obtain ⟨st, hdm, hpL_le, hpM_le, hpeq, hpsucc⟩ := bipDfs_reach G hm hL₀c hM₀c hP
  set Ld := st.Ld; set Md := st.Md; set pL := st.pL; set pM := st.pM
  have hsh : pL.length = pM.length ∨ pL.length = pM.length + 1 := st.hshape
  set Lf : Finset V := L₀ \ (Ld ∪ pL.toFinset); set Mf : Finset V := M₀ \ (Md ∪ pM.toFinset)
  have hLf_sub : Lf ⊆ L₀ := Finset.sdiff_subset; have hMf_sub : Mf ⊆ M₀ := Finset.sdiff_subset
  have hLfd : Disjoint Ld Lf := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  have hMfd : Disjoint Md Mf := Finset.disjoint_left.mpr fun _ h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_union_left _ h1)
  have hfLc : Lf.card + Ld.card + pL.length = 2 * m + 1 := by
    have hs : Ld ∪ pL.toFinset ⊆ L₀ := Finset.union_subset st.hLd
      fun x hx => (st.hpL_sub x (List.mem_toFinset.mp hx)).1
    have hd : Disjoint Ld pL.toFinset := Finset.disjoint_left.mpr fun x h1 h2 =>
      (st.hpL_sub x (List.mem_toFinset.mp h2)).2 h1
    have h1 := Finset.card_sdiff_add_card_inter L₀ (Ld ∪ pL.toFinset)
    change Lf.card + _ = _ at h1
    rw [Finset.inter_eq_right.mpr hs, Finset.card_union_of_disjoint hd,
      List.toFinset_card_of_nodup st.hpL_nd, hL₀c] at h1
    exact (Nat.add_assoc _ _ _).trans h1
  have hfMc : Mf.card + Md.card + pM.length = 2 * m - 1 := by
    have hs : Md ∪ pM.toFinset ⊆ M₀ := Finset.union_subset st.hMd
      fun y hy => (st.hpM_sub y (List.mem_toFinset.mp hy)).1
    have hd : Disjoint Md pM.toFinset := Finset.disjoint_left.mpr fun y h1 h2 =>
      (st.hpM_sub y (List.mem_toFinset.mp h2)).2 h1
    have h1 := Finset.card_sdiff_add_card_inter M₀ (Md ∪ pM.toFinset)
    change Mf.card + _ = _ at h1
    rw [Finset.inter_eq_right.mpr hs, Finset.card_union_of_disjoint hd,
      List.toFinset_card_of_nodup st.hpM_nd, hM₀c] at h1
    exact (Nat.add_assoc _ _ _).trans h1
  have hLd_Mf : ∀ a ∈ Ld, ∀ b ∈ Mf, Gᶜ.Adj a b := fun a ha b hb => by
    obtain ⟨hbM, hbU⟩ := Finset.mem_sdiff.mp hb
    exact hblue (st.hLd ha) hbM (st.hno_LM a ha b hbM
      (fun g => hbU (Finset.mem_union_left _ g))
      (fun g => hbU (Finset.mem_union_right _ (List.mem_toFinset.mpr g))))
  have hLf_Md : ∀ a ∈ Lf, ∀ b ∈ Md, Gᶜ.Adj a b := fun a ha b hb => by
    obtain ⟨haL, haU⟩ := Finset.mem_sdiff.mp ha
    exact hblue haL (st.hMd hb) (st.hno_ML a haL
      (fun g => haU (Finset.mem_union_left _ g))
      (fun g => haU (Finset.mem_union_right _ (List.mem_toFinset.mpr g))) b hb)
  change Ld.card + Md.card = m + 1 at hdm
  change pL.length ≤ m - 1 at hpL_le; change pM.length ≤ m - 2 at hpM_le
  have hLd_sub : Ld ⊆ L₀ := st.hLd; have hMd_sub : Md ⊆ M₀ := st.hMd
  by_cases hw0 : Ld.card ≤ 1 ∨ Md.card ≤ 1
  · rcases hw0 with h1 | h1
    · exact evenCycle_of_almost_biclique (by omega) hLf_sub (Finset.Subset.refl Lf) hMd_sub
        (Finset.Subset.refl Md) (by omega) (by omega) (by omega) (by omega) hLf_Md hLf_Md
    · exact evenCycle_of_almost_biclique (by omega) hLd_sub (Finset.Subset.refl Ld) hMf_sub
        (Finset.Subset.refl Mf) (by omega) (by omega) (by omega) (by omega) hLd_Mf hLd_Mf
  push Not at hw0
  by_cases hw1 : (∃ x₁ ∈ Ld, ∃ y₁ ∈ Md, Gᶜ.Adj x₁ y₁) ∧ (∃ x₂ ∈ Lf, ∃ y₂ ∈ Mf, Gᶜ.Adj x₂ y₂)
  · obtain ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩ := hw1
    exact evenCycle_of_two_biclique_bridges (r := Ld.card) (s := Md.card - 1)
      (by omega) (by omega) (by omega) hLd_sub hLf_sub hLfd hMf_sub hMd_sub hMfd.symm
      ⟨le_rfl, by omega⟩ ⟨by omega, by omega⟩ hLd_Mf hLf_Md
      hx₁ hy₂ hx₂ hy₁ h1 h2
  by_cases hw2 : ∃ x₁ ∈ Lf, ∃ y₁ ∈ Mf, ∃ x₂ ∈ Lf, ∃ y₂ ∈ Mf,
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ Gᶜ.Adj x₁ y₁ ∧ Gᶜ.Adj x₂ y₂
  · obtain ⟨x₁, hx₁, y₁, hy₁, x₂, hx₂, y₂, hy₂, hxx, hyy, h1, h2⟩ := hw2
    obtain ⟨Ld', hLd', hLd'c⟩ := Finset.exists_subset_card_eq (show Ld.card - 1 ≤ Ld.card by omega)
    obtain ⟨Mf', hMf', hMf'c⟩ := Finset.exists_subset_card_eq
      (show Ld.card - 2 ≤ ((Mf.erase y₁).erase y₂).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyy.symm, hy₂⟩),
          Finset.card_erase_of_mem hy₁]; omega)
    obtain ⟨Lf', hLf', hLf'c⟩ := Finset.exists_subset_card_eq
      (show Md.card - 2 ≤ ((Lf.erase x₁).erase x₂).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx.symm, hx₂⟩),
          Finset.card_erase_of_mem hx₁]; omega)
    obtain ⟨Md', hMd', hMd'c⟩ := Finset.exists_subset_card_eq (show Md.card - 1 ≤ Md.card by omega)
    let r := Ld.card; let as := (x₁ :: Ld'.toList) ++ (x₂ :: Lf'.toList)
    let bs := (y₁ :: (Mf'.toList ++ [y₂])) ++ Md'.toList
    have hLd'm : ∀ z ∈ Ld'.toList, z ∈ Ld := fun _ g => hLd' (Finset.mem_toList.mp g)
    have hLf'm : ∀ z ∈ Lf'.toList, z ∈ (Lf.erase x₁).erase x₂ :=
      fun _ g => hLf' (Finset.mem_toList.mp g)
    have hMf'm : ∀ z ∈ Mf'.toList, z ∈ (Mf.erase y₁).erase y₂ :=
      fun _ g => hMf' (Finset.mem_toList.mp g)
    have hMd'm : ∀ z ∈ Md'.toList, z ∈ Md := fun _ g => hMd' (Finset.mem_toList.mp g)
    have ha1nd : (x₁ :: Ld'.toList).Nodup := List.nodup_cons.mpr
      ⟨fun g => Finset.disjoint_left.mp hLfd (hLd'm _ g) hx₁, Ld'.nodup_toList⟩
    have ha2nd : (x₂ :: Lf'.toList).Nodup := List.nodup_cons.mpr
      ⟨fun g => (Finset.mem_erase.mp (hLf'm _ g)).1 rfl, Lf'.nodup_toList⟩
    have hand : as.Nodup := List.nodup_append.mpr ⟨ha1nd, ha2nd, fun a ha b hb e => by
      subst e
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with heq | hb'
      · exact hxx heq
      · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hLf'm _ hb'))).1 rfl
      · exact Finset.disjoint_left.mp hLfd (hLd'm _ ha') (heq ▸ hx₂)
      · exact Finset.disjoint_left.mp hLfd (hLd'm _ ha')
          (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLf'm _ hb')))⟩
    have hb1m : ∀ z ∈ y₁ :: (Mf'.toList ++ [y₂]), z ∈ Mf := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hy₁
      · rcases List.mem_append.mp hz' with g | g
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hMf'm z g))
        · exact (List.mem_singleton.mp g) ▸ hy₂
    have hb1nd : (y₁ :: (Mf'.toList ++ [y₂])).Nodup := List.nodup_cons.mpr
      ⟨fun g => (List.mem_append.mp g).elim
        (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hMf'm _ h))).1 rfl)
        fun h => hyy (List.mem_singleton.mp h),
       List.nodup_append.mpr ⟨Mf'.nodup_toList, List.nodup_singleton y₂, fun a ha b hb e =>
         (Finset.mem_erase.mp (hMf'm a ha)).1 (e.trans (List.mem_singleton.mp hb))⟩⟩
    have hbnd : bs.Nodup := List.nodup_append.mpr ⟨hb1nd, Md'.nodup_toList, fun a ha b hb e =>
      Finset.disjoint_left.mp hMfd (hMd'm b hb) (e ▸ hb1m a ha)⟩
    refine evenCycle_of_lists (by omega) (as := as) (bs := bs)
      (by simp [as, hLd'c, hLf'c]; omega) (by simp [bs, hMf'c, hMd'c]; omega) hand hbnd
      (fun a ha => (List.mem_append.mp ha).elim
        (fun g => (List.mem_cons.mp g).elim (· ▸ hLf_sub hx₁) fun u => st.hLd (hLd'm a u))
        fun g => (List.mem_cons.mp g).elim (· ▸ hLf_sub hx₂)
          fun u => hLf_sub (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLf'm a u))))
      (fun b hb => (List.mem_append.mp hb).elim (fun g => hMf_sub (hb1m b g))
        fun g => st.hMd (hMd'm b g))
      (fun j hj => ?_) (fun j hj => ?_)
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact h1
      · by_cases hlt : j < Ld.card
        · have ea : as[j]'(by simp [as, hLd'c, hLf'c]; omega) ∈ Ld := by
            rw [List.getElem_append_left (by simp [hLd'c]; omega),
              getCons _ _ j (j - 1) _ (by omega)]
            exact hLd'm _ (List.getElem_mem _)
          have eb : bs[j]'(by simp [bs, hMf'c, hMd'c]; omega) ∈ Mf := by
            rw [List.getElem_append_left (by simp [hMf'c]; omega)]
            exact hb1m _ (List.getElem_mem _)
          exact hLd_Mf _ ea _ eb
        · have ea : as[j]'(by simp [as, hLd'c, hLf'c]; omega) ∈ Lf := by
            rw [List.getElem_append_right (by simp [hLd'c]; omega)]
            have hmem := List.getElem_mem (l := x₂ :: Lf'.toList)
              (n := j - (x₁ :: Ld'.toList).length) (by simp [hLd'c, hLf'c]; omega)
            exact (List.mem_cons.mp hmem).elim (fun e => e.symm ▸ hx₂)
              fun g => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLf'm _ g))
          have eb : bs[j]'(by simp [bs, hMf'c, hMd'c]; omega) ∈ Md := by
            rw [List.getElem_append_right (by simp [hMf'c]; omega)]
            exact hMd'm _ (List.getElem_mem _)
          exact hLf_Md _ ea _ eb
    · by_cases hlt : j + 1 < Ld.card
      · have ea : as[(j + 1) % m]'(by
            have := Nat.mod_lt (j + 1) (show 0 < m by omega)
            simp [as, hLd'c, hLf'c]; omega) ∈ Ld := by
          simp only [Nat.mod_eq_of_lt (show j + 1 < m by omega)]
          rw [List.getElem_append_left (by simp [hLd'c]; omega),
            getCons _ _ (j + 1) j _ rfl]
          exact hLd'm _ (List.getElem_mem _)
        have eb : bs[j]'(by simp [bs, hMf'c, hMd'c]; omega) ∈ Mf := by
          rw [List.getElem_append_left (by simp [hMf'c]; omega)]
          exact hb1m _ (List.getElem_mem _)
        exact Gᶜ.adj_symm (hLd_Mf _ ea _ eb)
      · by_cases heqj : j + 1 = Ld.card
        · have eb : bs[j]'(by simp [bs, hMf'c, hMd'c]; omega) = y₂ := by
            rw [List.getElem_append_left (by simp [hMf'c]; omega),
              getCons _ _ j (j - 1) _ (by omega)]
            simp [hMf'c, show j - 1 = Ld.card - 2 by omega]
          have ea : as[(j + 1) % m]'(by
              have := Nat.mod_lt (j + 1) (show 0 < m by omega)
              simp [as, hLd'c, hLf'c]; omega) = x₂ := by
            simp only [Nat.mod_eq_of_lt (show j + 1 < m by omega)]
            rw [List.getElem_append_right (by simp [hLd'c]; omega)]
            exact (show (x₂ :: Lf'.toList)[j + 1 - (x₁ :: Ld'.toList).length]'(by
                simp [hLd'c, hLf'c]; omega) = (x₂ :: Lf'.toList)[0]'(by simp) by
              congr 1; simp [hLd'c]; omega)
          rw [eb, ea]; exact Gᶜ.adj_symm h2
        · have eb : bs[j]'(by simp [bs, hMf'c, hMd'c]; omega) ∈ Md := by
            rw [List.getElem_append_right (by simp [hMf'c]; omega)]
            exact hMd'm _ (List.getElem_mem _)
          have ea : as[(j + 1) % m]'(by
              have := Nat.mod_lt (j + 1) (show 0 < m by omega)
              simp [as, hLd'c, hLf'c]; omega) ∈ Lf := by
            by_cases hltm : j + 1 < m
            · simp only [Nat.mod_eq_of_lt hltm]
              rw [List.getElem_append_right (by simp [hLd'c]; omega)]
              have hmem := List.getElem_mem (l := x₂ :: Lf'.toList)
                (n := j + 1 - (x₁ :: Ld'.toList).length) (by simp [hLd'c, hLf'c]; omega)
              exact (List.mem_cons.mp hmem).elim (fun e => e.symm ▸ hx₂)
                fun g => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLf'm _ g))
            · simp only [show j + 1 = m by omega, Nat.mod_self]; exact hx₁
          exact Gᶜ.adj_symm (hLf_Md _ ea _ eb)
  by_cases hw3 : ∃ x₁ ∈ Ld, ∃ y₁ ∈ Md, ∃ x₂ ∈ Ld, ∃ y₂ ∈ Md,
      x₁ ≠ x₂ ∧ y₁ ≠ y₂ ∧ Gᶜ.Adj x₁ y₁ ∧ Gᶜ.Adj x₂ y₂
  · obtain ⟨x₁, hx₁, y₁, hy₁, x₂, hx₂, y₂, hy₂, hxx, hyy, h1, h2⟩ := hw3
    obtain ⟨Lf', hLf', hLf'c⟩ := Finset.exists_subset_card_eq (show Md.card - 1 ≤ Lf.card by omega)
    obtain ⟨Md', hMd', hMd'c⟩ := Finset.exists_subset_card_eq
      (show Md.card - 2 ≤ ((Md.erase y₁).erase y₂).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hyy.symm, hy₂⟩),
          Finset.card_erase_of_mem hy₁]; omega)
    obtain ⟨Ld', hLd', hLd'c⟩ := Finset.exists_subset_card_eq
      (show Ld.card - 2 ≤ ((Ld.erase x₁).erase x₂).card by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxx.symm, hx₂⟩),
          Finset.card_erase_of_mem hx₁]; omega)
    obtain ⟨Mf', hMf', hMf'c⟩ := Finset.exists_subset_card_eq (show Ld.card - 1 ≤ Mf.card by omega)
    let as := (x₁ :: Lf'.toList) ++ (x₂ :: Ld'.toList)
    let bs := (y₁ :: (Md'.toList ++ [y₂])) ++ Mf'.toList
    have hLf'm : ∀ z ∈ Lf'.toList, z ∈ Lf := fun _ g => hLf' (Finset.mem_toList.mp g)
    have hLd'm : ∀ z ∈ Ld'.toList, z ∈ (Ld.erase x₁).erase x₂ :=
      fun _ g => hLd' (Finset.mem_toList.mp g)
    have hMd'm : ∀ z ∈ Md'.toList, z ∈ (Md.erase y₁).erase y₂ :=
      fun _ g => hMd' (Finset.mem_toList.mp g)
    have hMf'm : ∀ z ∈ Mf'.toList, z ∈ Mf := fun _ g => hMf' (Finset.mem_toList.mp g)
    have hand : as.Nodup := List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨fun g =>
        Finset.disjoint_left.mp hLfd hx₁ (hLf'm _ g), Lf'.nodup_toList⟩,
       List.nodup_cons.mpr ⟨fun g => (Finset.mem_erase.mp (hLd'm _ g)).1 rfl, Ld'.nodup_toList⟩,
       fun a ha b hb e => by
         subst e
         rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with heq | hb'
         · exact hxx heq
         · exact (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hLd'm _ hb'))).1 rfl
         · exact Finset.disjoint_left.mp hLfd (heq ▸ hx₂) (hLf'm _ ha')
         · exact Finset.disjoint_left.mp hLfd
             (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLd'm _ hb'))) (hLf'm _ ha')⟩
    have hb1m : ∀ z ∈ y₁ :: (Md'.toList ++ [y₂]), z ∈ Md := fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hz'
      · exact hy₁
      · rcases List.mem_append.mp hz' with g | g
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hMd'm z g))
        · exact (List.mem_singleton.mp g) ▸ hy₂
    have hbnd : bs.Nodup := List.nodup_append.mpr
      ⟨List.nodup_cons.mpr
         ⟨fun g => (List.mem_append.mp g).elim
           (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hMd'm _ h))).1 rfl)
           fun h => hyy (List.mem_singleton.mp h),
          List.nodup_append.mpr ⟨Md'.nodup_toList, List.nodup_singleton y₂, fun a ha b hb e =>
            (Finset.mem_erase.mp (hMd'm a ha)).1 (e.trans (List.mem_singleton.mp hb))⟩⟩,
       Mf'.nodup_toList,
       fun a ha b hb e => Finset.disjoint_left.mp hMfd (hb1m a ha) (e ▸ hMf'm b hb)⟩
    refine evenCycle_of_lists (by omega) (as := as) (bs := bs)
      (by simp [as, hLf'c, hLd'c]; omega) (by simp [bs, hMd'c, hMf'c]; omega) hand hbnd
      (fun a ha => (List.mem_append.mp ha).elim
        (fun g => (List.mem_cons.mp g).elim (· ▸ st.hLd hx₁) fun u => hLf_sub (hLf'm a u))
        fun g => (List.mem_cons.mp g).elim (· ▸ st.hLd hx₂)
          fun u => st.hLd (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLd'm a u))))
      (fun b hb => (List.mem_append.mp hb).elim (fun g => st.hMd (hb1m b g))
        fun g => hMf_sub (hMf'm b g))
      (fun j hj => ?_) (fun j hj => ?_)
    · rcases Nat.eq_zero_or_pos j with rfl | hjpos
      · exact h1
      · by_cases hlt : j < Md.card
        · have ea : as[j]'(by simp [as, hLf'c, hLd'c]; omega) ∈ Lf := by
            rw [List.getElem_append_left (by simp [hLf'c]; omega),
              getCons _ _ j (j - 1) _ (by omega)]
            exact hLf'm _ (List.getElem_mem _)
          have eb : bs[j]'(by simp [bs, hMd'c, hMf'c]; omega) ∈ Md := by
            rw [List.getElem_append_left (by simp [hMd'c]; omega)]
            exact hb1m _ (List.getElem_mem _)
          exact hLf_Md _ ea _ eb
        · have ea : as[j]'(by simp [as, hLf'c, hLd'c]; omega) ∈ Ld := by
            rw [List.getElem_append_right (by simp [hLf'c]; omega)]
            have hmem := List.getElem_mem (l := x₂ :: Ld'.toList)
              (n := j - (x₁ :: Lf'.toList).length) (by simp [hLf'c, hLd'c]; omega)
            exact (List.mem_cons.mp hmem).elim (fun e => e.symm ▸ hx₂)
              fun g => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLd'm _ g))
          have eb : bs[j]'(by simp [bs, hMd'c, hMf'c]; omega) ∈ Mf := by
            rw [List.getElem_append_right (by simp [hMd'c]; omega)]
            exact hMf'm _ (List.getElem_mem _)
          exact hLd_Mf _ ea _ eb
    · by_cases hlt : j + 1 < Md.card
      · have ea : as[(j + 1) % m]'(by
            have := Nat.mod_lt (j + 1) (show 0 < m by omega)
            simp [as, hLf'c, hLd'c]; omega) ∈ Lf := by
          simp only [Nat.mod_eq_of_lt (show j + 1 < m by omega)]
          rw [List.getElem_append_left (by simp [hLf'c]; omega),
            getCons _ _ (j + 1) j _ rfl]
          exact hLf'm _ (List.getElem_mem _)
        have eb : bs[j]'(by simp [bs, hMd'c, hMf'c]; omega) ∈ Md := by
          rw [List.getElem_append_left (by simp [hMd'c]; omega)]
          exact hb1m _ (List.getElem_mem _)
        exact Gᶜ.adj_symm (hLf_Md _ ea _ eb)
      · by_cases heqj : j + 1 = Md.card
        · have eb : bs[j]'(by simp [bs, hMd'c, hMf'c]; omega) = y₂ := by
            rw [List.getElem_append_left (by simp [hMd'c]; omega),
              getCons _ _ j (j - 1) _ (by omega)]
            simp [hMd'c, show j - 1 = Md.card - 2 by omega]
          have ea : as[(j + 1) % m]'(by
              have := Nat.mod_lt (j + 1) (show 0 < m by omega)
              simp [as, hLf'c, hLd'c]; omega) = x₂ := by
            simp only [Nat.mod_eq_of_lt (show j + 1 < m by omega)]
            rw [List.getElem_append_right (by simp [hLf'c]; omega)]
            exact (show (x₂ :: Ld'.toList)[j + 1 - (x₁ :: Lf'.toList).length]'(by
                simp [hLf'c, hLd'c]; omega) = (x₂ :: Ld'.toList)[0]'(by simp) by
              congr 1; simp [hLf'c]; omega)
          rw [eb, ea]; exact Gᶜ.adj_symm h2
        · have eb : bs[j]'(by simp [bs, hMd'c, hMf'c]; omega) ∈ Mf := by
            rw [List.getElem_append_right (by simp [hMd'c]; omega)]
            exact hMf'm _ (List.getElem_mem _)
          have ea : as[(j + 1) % m]'(by
              have := Nat.mod_lt (j + 1) (show 0 < m by omega)
              simp [as, hLf'c, hLd'c]; omega) ∈ Ld := by
            by_cases hltm : j + 1 < m
            · simp only [Nat.mod_eq_of_lt hltm]
              rw [List.getElem_append_right (by simp [hLf'c]; omega)]
              have hmem := List.getElem_mem (l := x₂ :: Ld'.toList)
                (n := j + 1 - (x₁ :: Lf'.toList).length) (by simp [hLf'c, hLd'c]; omega)
              exact (List.mem_cons.mp hmem).elim (fun e => e.symm ▸ hx₂)
                fun g => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hLd'm _ g))
            · simp only [show j + 1 = m by omega, Nat.mod_self]; exact hx₁
          exact Gᶜ.adj_symm (hLd_Mf _ ea _ eb)
  have hred_of : ∀ {x y : V}, x ∈ L₀ → y ∈ M₀ → ¬ Gᶜ.Adj x y → G.Adj x y :=
    fun hx hy hn => Classical.not_not.mp fun g => hn (hblue hx hy g)
  have hcovF : ∃ (Lf' Mf' : Finset V) (cL cM : ℕ),
      Lf' ⊆ Lf ∧ Mf' ⊆ Mf ∧ cL + cM ≤ 1 ∧
      Lf'.card = Lf.card - cL ∧ Mf'.card = Mf.card - cM ∧
      (cL + cM = 1 → ∀ x ∈ Ld, ∀ y ∈ Md, G.Adj x y) ∧
      ∀ x ∈ Lf', ∀ y ∈ Mf', G.Adj x y := by
    rcases no_two_matching_cover hw2 with h0 | ⟨x₀, hx₀, hx⟩ | ⟨y₀, hy₀, hy⟩
    · exact ⟨Lf, Mf, 0, 0, Finset.Subset.refl _, Finset.Subset.refl _, by omega, by simp, by simp,
        fun h => by omega, fun x hx' y hy' => hred_of (hLf_sub hx') (hMf_sub hy') (h0 x hx' y hy')⟩
    · by_cases heF : ∃ x ∈ Lf, ∃ y ∈ Mf, Gᶜ.Adj x y
      · exact ⟨Lf.erase x₀, Mf, 1, 0, Finset.erase_subset _ _, Finset.Subset.refl _, by omega,
          Finset.card_erase_of_mem hx₀, by simp,
          fun _ x hx' y hy' => hred_of (st.hLd hx') (st.hMd hy')
            fun g => hw1 ⟨⟨x, hx', y, hy', g⟩, heF⟩,
          fun x hx' y hy' => hred_of (hLf_sub (Finset.mem_of_mem_erase hx')) (hMf_sub hy')
            (hx x (Finset.mem_of_mem_erase hx') y hy' (Finset.mem_erase.mp hx').1)⟩
      · exact ⟨Lf, Mf, 0, 0, Finset.Subset.refl _, Finset.Subset.refl _, by omega, by simp, by simp,
          fun h => by omega, fun x hx' y hy' =>
            hred_of (hLf_sub hx') (hMf_sub hy') fun g => heF ⟨x, hx', y, hy', g⟩⟩
    · by_cases heF : ∃ x ∈ Lf, ∃ y ∈ Mf, Gᶜ.Adj x y
      · exact ⟨Lf, Mf.erase y₀, 0, 1, Finset.Subset.refl _, Finset.erase_subset _ _, by omega,
          by simp, Finset.card_erase_of_mem hy₀,
          fun _ x hx' y hy' => hred_of (st.hLd hx') (st.hMd hy')
            fun g => hw1 ⟨⟨x, hx', y, hy', g⟩, heF⟩,
          fun x hx' y hy' => hred_of (hLf_sub hx') (hMf_sub (Finset.mem_of_mem_erase hy'))
            (hy x hx' y (Finset.mem_of_mem_erase hy') (Finset.mem_erase.mp hy').1)⟩
      · exact ⟨Lf, Mf, 0, 0, Finset.Subset.refl _, Finset.Subset.refl _, by omega, by simp, by simp,
          fun h => by omega, fun x hx' y hy' =>
            hred_of (hLf_sub hx') (hMf_sub hy') fun g => heF ⟨x, hx', y, hy', g⟩⟩
  obtain ⟨Lf', Mf', cL, cM, hLf's, hMf's, hcLM, hLf'c, hMf'c, hF_imp_D, hredF⟩ := hcovF
  have hcovD : ∃ (Ld' Md' : Finset V) (eL eM : ℕ),
      Ld' ⊆ Ld ∧ Md' ⊆ Md ∧ eL + eM + cL + cM ≤ 1 ∧
      Ld'.card = Ld.card - eL ∧ Md'.card = Md.card - eM ∧
      (∀ x ∈ Ld', ∀ y ∈ Md', G.Adj x y) ∧ True := by
    by_cases hc1 : cL + cM = 1
    · exact ⟨Ld, Md, 0, 0, Finset.Subset.refl _, Finset.Subset.refl _, by omega, by simp, by simp,
        hF_imp_D hc1, trivial⟩
    · have hcL0 : cL = 0 := by omega
      have hcM0 : cM = 0 := by omega
      rw [hcL0, hcM0]; rcases no_two_matching_cover hw3 with h0 | ⟨x₀, hx₀, hx⟩ | ⟨y₀, hy₀, hy⟩
      · exact ⟨Ld, Md, 0, 0, Finset.Subset.refl _, Finset.Subset.refl _, by omega, by simp, by simp,
          fun x hx' y hy' => hred_of (st.hLd hx') (st.hMd hy') (h0 x hx' y hy'),
          trivial⟩
      · exact ⟨Ld.erase x₀, Md, 1, 0, Finset.erase_subset _ _, Finset.Subset.refl _, by omega,
          Finset.card_erase_of_mem hx₀, by simp,
          fun x hx' y hy' => hred_of (st.hLd (Finset.mem_of_mem_erase hx')) (st.hMd hy')
            (hx x (Finset.mem_of_mem_erase hx') y hy' (Finset.mem_erase.mp hx').1),
          trivial⟩
      · exact ⟨Ld, Md.erase y₀, 0, 1, Finset.Subset.refl _, Finset.erase_subset _ _, by omega,
          by simp, Finset.card_erase_of_mem hy₀,
          fun x hx' y hy' => hred_of (st.hLd hx') (st.hMd (Finset.mem_of_mem_erase hy'))
            (hy x hx' y (Finset.mem_of_mem_erase hy') (Finset.mem_erase.mp hy').1),
          trivial⟩
  obtain ⟨Ld', Md', eL, eM, hLd's, hMd's, hec, hLd'c, hMd'c, hredD, _⟩ := hcovD
  set fx := min Lf'.card (Mf'.card + 1); set fy := min Lf'.card Mf'.card
  have hfx_lt : fx < m := by
    by_contra hge
    exact hP (leftPath_of_biclique (hLf's.trans hLf_sub) (hMf's.trans hMf_sub)
      (by omega) (by omega) hredF)
  have hdown_pM : ∀ (j : ℕ) (hj : j < pM.length), m ≤ j + 1 + fx →
      ∀ x ∈ Lf', ¬ G.Adj (pM[j]'hj) x := by
    intro j hj hge x hx hgx
    have : fx ≤ Lf'.card ∧ fx ≤ Mf'.card + 1 := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
    clear_value fx fy
    have hpL_not : ∀ z ∈ pL, z ∉ Lf' := fun z hz g =>
      (Finset.mem_sdiff.mp (hLf's g)).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
    have hpM_not : ∀ z ∈ pM, z ∉ Mf' := fun z hz g =>
      (Finset.mem_sdiff.mp (hMf's g)).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
    exact hP (leftPath_stack_into_L (as := pL.take (j + 1)) (bs := pM.take (j + 1))
      (by rw [List.length_take, List.length_take, Nat.min_eq_left hj,
          Nat.min_eq_left (hsh.elim (· ▸ hj) (· ▸ Nat.le_succ_of_le hj))])
      (st.hpL_nd.sublist (List.take_sublist _ _))
      (st.hpM_nd.sublist (List.take_sublist _ _))
      (fun z hz => ⟨(st.hpL_sub z (List.mem_of_mem_take hz)).1,
        hpL_not z (List.mem_of_mem_take hz)⟩)
      (fun z hz => ⟨(st.hpM_sub z (List.mem_of_mem_take hz)).1,
        hpM_not z (List.mem_of_mem_take hz)⟩)
      (hLf's.trans hLf_sub) (hMf's.trans hMf_sub) hredF
      (fun i hi => by
        have hi' : i < j + 1 := lt_of_lt_of_le (by simpa using hi) (Nat.min_le_left _ _)
        simp only [List.getElem_take]; exact st.hadj1 i (show i < pM.length by omega))
      (fun i hi => by
        have hi' : i + 1 < j + 1 := lt_of_lt_of_le (by simpa using hi) (Nat.min_le_left _ _)
        simp only [List.getElem_take]
        exact st.hadj2 i (show i + 1 < pL.length by rcases hsh with _ | _ <;> omega))
      hx (fun _ => by simpa [List.length_take, Nat.min_eq_left (show j + 1 ≤ pM.length by omega)]
        using hgx)
      (by rw [List.length_take]; omega))
  have hdown_pL : ∀ (i : ℕ) (hi : i < pL.length), m ≤ i + 1 + fy →
      ∀ y ∈ Mf', ¬ G.Adj (pL[i]'hi) y := by
    intro i hi hge y hy hgy
    have : fy ≤ Lf'.card ∧ fy ≤ Mf'.card := ⟨Nat.min_le_left _ _, Nat.min_le_right _ _⟩
    clear_value fx fy
    have hpL_not : ∀ z ∈ pL, z ∉ Lf' := fun z hz g =>
      (Finset.mem_sdiff.mp (hLf's g)).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
    have hpM_not : ∀ z ∈ pM, z ∉ Mf' := fun z hz g =>
      (Finset.mem_sdiff.mp (hMf's g)).2 (Finset.mem_union_right _ (List.mem_toFinset.mpr hz))
    exact hP (leftPath_stack_into_M (as := pL.take (i + 1)) (bs := pM.take i)
      (by rw [List.length_take, List.length_take, Nat.min_eq_left hi,
          Nat.min_eq_left (hsh.elim (fun e => Nat.le_of_lt (e ▸ hi))
            fun e => Nat.le_of_lt_add_one (e ▸ hi))])
      (st.hpL_nd.sublist (List.take_sublist _ _))
      (st.hpM_nd.sublist (List.take_sublist _ _))
      (fun z hz => ⟨(st.hpL_sub z (List.mem_of_mem_take hz)).1,
        hpL_not z (List.mem_of_mem_take hz)⟩)
      (fun z hz => ⟨(st.hpM_sub z (List.mem_of_mem_take hz)).1,
        hpM_not z (List.mem_of_mem_take hz)⟩)
      (hLf's.trans hLf_sub) (hMf's.trans hMf_sub) hredF
      (fun q hq => by
        have hq' : q < i := lt_of_lt_of_le (by simpa using hq) (Nat.min_le_left _ _)
        simp only [List.getElem_take]
        exact st.hadj1 q (show q < pM.length by rcases hsh with _ | _ <;> omega))
      (fun q hq => by
        have hq' : q + 1 < i + 1 := lt_of_lt_of_le (by simpa using hq) (Nat.min_le_left _ _)
        simp only [List.getElem_take]; exact st.hadj2 q (show q + 1 < pL.length by omega))
      hy (by simpa [List.length_take, Nat.min_eq_left (show i + 1 ≤ pL.length by omega)] using hgy)
      (by rw [List.length_take]; omega))
  have hdead_ext := bipartite_dead_ext (by omega) hP st hpeq hpsucc hw0 hLf's hMf's hredF
    hLd's hMd's hec hLd'c hMd'c hredD
  obtain ⟨dt, ab, habF, habT, hdt_lt, hup_pM, hup_pL⟩ := hdead_ext
  set idxM : Finset ℕ := (Finset.range pM.length).filter
    (fun j => m ≤ max (j + 1) (pL.length - 1 - j + dt) + fx)
  set abM : Finset V :=
    idxM.image (fun j => if h : j < pM.length then pM[j]'h else pM[0]'(by omega))
  set idxL : Finset ℕ := (Finset.range pL.length).filter
    (fun i => m ≤ max (i + 1) (pL.length - i + dt) + fy)
  set abL : Finset V :=
    idxL.image (fun i => if h : i < pL.length then pL[i]'h else pL[0]'(by omega))
  have habM_card : abM.card = idxM.card := Finset.card_image_of_injOn fun j₁ h₁ j₂ h₂ e => by
    have l1 := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have l2 := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1; rw [dif_pos l1, dif_pos l2] at e
    exact st.hpM_nd.getElem_inj_iff.mp e
  have habL_card : abL.card = idxL.card := Finset.card_image_of_injOn fun i₁ h₁ i₂ h₂ e => by
    have l1 := Finset.mem_range.mp (Finset.mem_filter.mp h₁).1
    have l2 := Finset.mem_range.mp (Finset.mem_filter.mp h₂).1; rw [dif_pos l1, dif_pos l2] at e
    exact st.hpL_nd.getElem_inj_iff.mp e
  have habM_props : abM ⊆ M₀ ∧ Disjoint Md abM ∧ ∀ b ∈ abM, ∀ a ∈ Lf', Gᶜ.Adj a b := by
    refine ⟨fun y hy => ?_, Finset.disjoint_left.mpr fun y hy1 hy2 => ?_, fun y hy x hx => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      have l := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [dif_pos l]; exact (st.hpM_sub _ (List.getElem_mem _)).1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy2
      have l := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
      rw [dif_pos l] at hy1; exact (st.hpM_sub _ (List.getElem_mem _)).2 hy1
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hjr, hge⟩ := Finset.mem_filter.mp hj
      have l := Finset.mem_range.mp hjr; rw [dif_pos l]
      refine hblue (hLf_sub (hLf's hx)) (st.hpM_sub _ (List.getElem_mem _)).1 fun g => ?_
      by_cases h1 : m ≤ j + 1 + fx
      · exact hdown_pM j l h1 x hx (G.adj_symm g)
      · have h2 : m ≤ pL.length - 1 - j + dt + fx := by
          by_cases hc : j + 1 ≤ pL.length - 1 - j + dt
          · rwa [Nat.max_eq_right hc] at hge
          · rw [Nat.max_eq_left (by omega)] at hge; omega
        exact hup_pM j l h2 x hx (G.adj_symm g)
  have habL_props : abL ⊆ L₀ ∧ Disjoint Ld abL ∧ ∀ a ∈ abL, ∀ b ∈ Mf', Gᶜ.Adj a b := by
    refine ⟨fun x hx => ?_, Finset.disjoint_left.mpr fun x hx1 hx2 => ?_, fun x hx y hy => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      have l := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [dif_pos l]; exact (st.hpL_sub _ (List.getElem_mem _)).1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx2
      have l := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      rw [dif_pos l] at hx1; exact (st.hpL_sub _ (List.getElem_mem _)).2 hx1
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hir, hge⟩ := Finset.mem_filter.mp hi
      have l := Finset.mem_range.mp hir; rw [dif_pos l]
      refine hblue (st.hpL_sub _ (List.getElem_mem _)).1 (hMf_sub (hMf's hy)) fun g => ?_
      by_cases h1 : m ≤ i + 1 + fy
      · exact hdown_pL i l h1 y hy g
      · have h2 : m ≤ pL.length - i + dt + fy := by
          by_cases hc : i + 1 ≤ pL.length - i + dt
          · rwa [Nat.max_eq_right hc] at hge
          · rw [Nat.max_eq_left (by omega)] at hge; omega
        exact hup_pL i l h2 y hy g
  have hidxM_ge : min pM.length
      ((pM.length + 1 - (m - fx)) + (pM.length + (pL.length - pM.length + dt) - (m - fx))) ≤
      abM.card := by
    rw [habM_card]
    refine le_of_le_of_eq (card_two_way_ge pM.length (pL.length - pM.length + dt) (m - fx)) ?_
    refine congrArg Finset.card (Finset.filter_congr fun j hj => ?_)
    have jl := Finset.mem_range.mp hj
    have e2 : pM.length - 1 - j + (pL.length - pM.length + dt) = pL.length - 1 - j + dt := by omega
    rw [e2, Nat.sub_le_iff_le_add]
  have hidxL_ge : min pL.length
      ((pL.length + 1 - (m - fy)) + (pL.length + (dt + 1) - (m - fy))) ≤ abL.card := by
    rw [habL_card]
    refine le_of_le_of_eq (card_two_way_ge pL.length (dt + 1) (m - fy)) ?_
    refine congrArg Finset.card (Finset.filter_congr fun i hi => ?_)
    have il := Finset.mem_range.mp hi
    have e2 : pL.length - 1 - i + (dt + 1) = pL.length - i + dt := by omega
    rw [e2, Nat.sub_le_iff_le_add]
  exact bip_close_all hm hP hblue hred_of hdm hw0 hLf_sub hMf_sub hLfd hMfd hfLc hfMc hLd_Mf hLf_Md
    hLf's hMf's hLd's hMd's hec hLf'c hMf'c hLd'c hMd'c hredD hfx_lt habF habT hdt_lt
    habM_props habL_props
    (fun y hy g => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
      rw [dif_pos (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)] at g
      exact (Finset.mem_sdiff.mp g).2 (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.getElem_mem _))))
    (fun x hx g => by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      rw [dif_pos (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)] at g
      exact (Finset.mem_sdiff.mp g).2 (Finset.mem_union_right _
        (List.mem_toFinset.mpr (List.getElem_mem _))))
    (fun hge hpos => Finset.mem_image.mpr ⟨pM.length - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.sub_lt hpos Nat.one_pos),
       hge.trans (Nat.add_le_add_right ((Nat.sub_add_cancel hpos).symm.le.trans
         (Nat.le_max_left _ _)) fx)⟩, dif_pos (Nat.sub_lt hpos Nat.one_pos)⟩)
    (fun hge hpos => Finset.mem_image.mpr ⟨pL.length - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.sub_lt hpos Nat.one_pos),
       hge.trans (Nat.add_le_add_right ((Nat.sub_add_cancel hpos).symm.le.trans
         (Nat.le_max_left _ _)) fy)⟩, dif_pos (Nat.sub_lt hpos Nat.one_pos)⟩)
    hidxM_ge hidxL_ge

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
  let G : SimpleGraph (Fin (2 * m - 1) ⊕ Fin (2 * m - 2)) :=
    SimpleGraph.fromRel fun u v =>
      match u, v with
      | Sum.inl i, Sum.inr j =>
        (i.1 < m - 1 ∧ j.1 < m - 1) ∨ (m - 1 ≤ i.1 ∧ i.1 < 2 * m - 2 ∧ m - 1 ≤ j.1)
      | _, _ => False
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hadj⟩
    have hinl : ∀ i : Fin m, ∃ x : Fin (2 * m - 1), a i = Sum.inl x := fun i => by
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (ha i); exact ⟨x, hx.symm⟩
    have hinr : ∀ j : Fin (m - 1), ∃ y : Fin (2 * m - 2), b j = Sum.inr y := fun j => by
      obtain ⟨y, _, hy⟩ := Finset.mem_map.mp (hb j); exact ⟨y, hy.symm⟩
    choose fx hfx using hinl
    choose fy hfy using hinr
    have hfx_inj : Function.Injective fx := fun i₁ i₂ e =>
      a.injective ((hfx i₁).trans ((congrArg Sum.inl e).trans (hfx i₂).symm))
    have hedge : ∀ (i : Fin m) (j : Fin (m - 1)), i.1 = j.1 ∨ i.1 = j.1 + 1 →
        ((fx i).1 < m - 1 ∧ (fy j).1 < m - 1) ∨
          (m - 1 ≤ (fx i).1 ∧ (fx i).1 < 2 * m - 2 ∧ m - 1 ≤ (fy j).1) := fun i j hij => by
      have h := hadj i j hij; rw [hfx i, hfy j] at h
      simpa [G, SimpleGraph.fromRel_adj] using h
    have h0 := hedge ⟨0, by omega⟩ ⟨0, by omega⟩ (.inl rfl)
    have hsame : ∀ (t : ℕ) (ht : t < m),
        (fx ⟨t, ht⟩).1 < m - 1 ↔ (fx ⟨0, by omega⟩).1 < m - 1 := by
      intro t; induction t with
      | zero => intro _; exact Iff.rfl
      | succ t ih =>
        intro ht; have e1 := hedge ⟨t, by omega⟩ ⟨t, by omega⟩ (.inl rfl)
        have e2 := hedge ⟨t + 1, ht⟩ ⟨t, by omega⟩ (.inr rfl)
        have prev := ih (by omega); omega
    have hbd : ∀ t : Fin m, (fx t).1 < 2 * m - 2 := fun t => by
      rcases Nat.eq_zero_or_pos t.1 with h0' | hpos
      · have he : t = ⟨0, by omega⟩ := Fin.ext h0'
        have h1 := hedge ⟨0, by omega⟩ ⟨0, by omega⟩ (.inl rfl); rw [he]; omega
      · have h1 := hedge t ⟨t.1 - 1, by omega⟩ (.inr (by dsimp; omega)); omega
    by_cases hc : (fx ⟨0, by omega⟩).1 < m - 1
    · have hsub : (Finset.univ : Finset (Fin m)).map ⟨fx, hfx_inj⟩ ⊆
          Finset.univ.filter (fun x : Fin (2 * m - 1) => x.1 < m - 1) := by
        intro x hx; obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsame t.1 t.2).mpr hc⟩
      have hle := Finset.card_le_card hsub
      have hflt : (Finset.univ.filter (fun x : Fin (2 * m - 1) => x.1 < m - 1)).card = m - 1 := by
        have := card_fin_lt (m - 1) m
        exact (Finset.card_bij (fun (x : Fin (2 * m - 1)) _ =>
          (⟨x.1, by omega⟩ : Fin ((m - 1) + m)))
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ e => Fin.ext (Fin.mk.inj e))
          (fun y hy => ⟨⟨y.1, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩, rfl⟩)).trans this
      rw [Finset.card_map, Finset.card_fin, hflt] at hle; omega
    · have hsub : (Finset.univ : Finset (Fin m)).map ⟨fx, hfx_inj⟩ ⊆
          Finset.univ.filter (fun x : Fin (2 * m - 1) => m - 1 ≤ x.1 ∧ x.1 < 2 * m - 2) := by
        intro x hx; obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hx
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨Nat.le_of_not_lt ((hsame t.1 t.2).not.mpr hc), hbd t⟩⟩
      have hle := Finset.card_le_card hsub
      have hflt : (Finset.univ.filter
          (fun x : Fin (2 * m - 1) => m - 1 ≤ x.1 ∧ x.1 < 2 * m - 2)).card = m - 1 :=
        (Finset.card_bij (fun (i : Fin (m - 1)) _ => (⟨m - 1 + i.1, by omega⟩ : Fin (2 * m - 1)))
          (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
            by have := i.2; dsimp; omega⟩)
          (fun _ _ _ _ e => Fin.ext (by have hfe := Fin.mk.inj e; omega))
          (fun x hx => ⟨⟨x.1 - (m - 1), by have := (Finset.mem_filter.mp hx).2; omega⟩,
            Finset.mem_univ _, Fin.ext (by have :=
              (Finset.mem_filter.mp hx).2; dsimp; omega)⟩)).symm.trans
          (Finset.card_fin _)
      rw [Finset.card_map, Finset.card_fin, hflt] at hle; omega
  · rintro ⟨a, b, ha, hb, hadj⟩
    choose fx hfx using fun i : Fin m =>
      show ∃ x : Fin (2 * m - 1), a i = Sum.inl x by
        obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (ha i); exact ⟨x, hx.symm⟩
    choose fy hfy using fun j : Fin m =>
      show ∃ y : Fin (2 * m - 2), b j = Sum.inr y by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp (hb j); exact ⟨y, hy.symm⟩
    have hfx_inj : Function.Injective fx := fun i₁ i₂ e =>
      a.injective ((hfx i₁).trans ((congrArg Sum.inl e).trans (hfx i₂).symm))
    have hfy_inj : Function.Injective fy := fun j₁ j₂ e =>
      b.injective ((hfy j₁).trans ((congrArg Sum.inr e).trans (hfy j₂).symm))
    have hblue' : ∀ i j : Fin m, (j.1 = i.1 ∨ (j.1 + 1) % m = i.1) →
        ¬ (((fx i).1 < m - 1 ∧ (fy j).1 < m - 1) ∨
          (m - 1 ≤ (fx i).1 ∧ (fx i).1 < 2 * m - 2 ∧ m - 1 ≤ (fy j).1)) := fun i j hij => by
      have h := hadj i j hij; rw [hfx i, hfy j, SimpleGraph.compl_adj] at h
      simpa [G, SimpleGraph.fromRel_adj] using h.2
    have hboth : (∃ j : Fin m, (fy j).1 < m - 1) ∧ ∃ j : Fin m, m - 1 ≤ (fy j).1 := by
      constructor
      · by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset (Fin m)).map ⟨fy, hfy_inj⟩ ⊆
            Finset.univ.filter (fun y : Fin (2 * m - 2) => m - 1 ≤ y.1) := fun y hy => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j⟩
        have hle := Finset.card_le_card hsub
        have hfc : (Finset.univ.filter (fun y : Fin (2 * m - 2) => m - 1 ≤ y.1)).card = m - 1 :=
          (Finset.card_bij (fun (i : Fin (m - 1)) _ => (⟨m - 1 + i.1, by omega⟩ : Fin (2 * m - 2)))
            (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
            (fun _ _ _ _ e => Fin.ext (by have hfe := Fin.mk.inj e; omega))
            (fun y hy => ⟨⟨y.1 - (m - 1), by have := (Finset.mem_filter.mp hy).2; omega⟩,
              Finset.mem_univ _, Fin.ext (by have :=
                (Finset.mem_filter.mp hy).2; dsimp; omega)⟩)).symm.trans
            (Finset.card_fin _)
        rw [Finset.card_map, Finset.card_fin, hfc] at hle; omega
      · by_contra hall; push Not at hall
        have hsub : (Finset.univ : Finset (Fin m)).map ⟨fy, hfy_inj⟩ ⊆
            Finset.univ.filter (fun y : Fin (2 * m - 2) => y.1 < m - 1) := fun y hy => by
          obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall j⟩
        have hle := Finset.card_le_card hsub
        have hfc : (Finset.univ.filter (fun y : Fin (2 * m - 2) => y.1 < m - 1)).card = m - 1 :=
          (Finset.card_bij (fun (i : Fin (m - 1)) _ => (⟨i.1, by omega⟩ : Fin (2 * m - 2)))
            (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
            (fun _ _ _ _ e => Fin.ext (Fin.mk.inj e))
            (fun y hy => ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
            (Finset.card_fin _)
        rw [Finset.card_map, Finset.card_fin, hfc] at hle; omega
    have htrans : ∀ j : Fin m,
        ((fy j).1 < m - 1 ↔ ¬ (fy ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1 < m - 1) →
          (fx ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1 = 2 * m - 2 := by
      intro j hsw; let i : Fin m := ⟨(j.1 + 1) % m, Nat.mod_lt _ (by omega)⟩
      have h1 := hblue' i j (.inr rfl); have h2 := hblue' i i (.inl rfl)
      set xi : ℕ := (fx i).1; set yi : ℕ := (fy i).1; set yj : ℕ := (fy j).1
      have hxi : xi < 2 * m - 1 := (fx i).2
      have n1a : ¬ (xi < m - 1 ∧ yj < m - 1) := fun g => h1 (.inl g)
      have n1b : ¬ (m - 1 ≤ xi ∧ xi < 2 * m - 2 ∧ m - 1 ≤ yj) := fun g => h1 (.inr g)
      have n2a : ¬ (xi < m - 1 ∧ yi < m - 1) := fun g => h2 (.inl g)
      have n2b : ¬ (m - 1 ≤ xi ∧ xi < 2 * m - 2 ∧ m - 1 ≤ yi) := fun g => h2 (.inr g)
      change xi = 2 * m - 2; by_cases hy : yj < m - 1
      · have hny : ¬ yi < m - 1 := hsw.mp hy; omega
      · have hyi : yi < m - 1 := Classical.not_not.mp (hsw.not.mp hy); omega
    obtain ⟨j₁, hj₁⟩ := hboth.1; obtain ⟨j₂, hj₂⟩ := hboth.2
    let p (t : ℕ) : Prop := (fy ⟨(j₁.1 + t) % m, Nat.mod_lt _ (by omega)⟩).1 < m - 1
    have hp0 : p 0 := by simpa [p, Nat.mod_eq_of_lt j₁.2] using hj₁
    have hpm : p m := by simpa [p, Nat.add_mod_right, Nat.mod_eq_of_lt j₁.2] using hj₁
    let d : ℕ := (j₂.1 + m - j₁.1) % m
    have hd_pos : 1 ≤ d ∧ d < m := by
      have hlt := Nat.mod_lt (j₂.1 + m - j₁.1) (by omega : 0 < m)
      refine ⟨?_, hlt⟩
      by_contra h0; have ed : d = 0 := by omega
      have : (j₁.1 + d) % m = j₂.1 := by
        dsimp [d]; rw [Nat.add_mod_mod, show j₁.1 + (j₂.1 + m - j₁.1) = j₂.1 + 1 * m by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₂.2]
      rw [ed, Nat.add_zero, Nat.mod_eq_of_lt j₁.2] at this
      have : j₁ = j₂ := Fin.ext this; subst this; omega
    have hpd : ¬ p d := by
      have : (j₁.1 + d) % m = j₂.1 := by
        dsimp [d]; rw [Nat.add_mod_mod, show j₁.1 + (j₂.1 + m - j₁.1) = j₂.1 + 1 * m by omega,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j₂.2]
      have ef : (⟨(j₁.1 + d) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = j₂ := Fin.ext this
      dsimp only [p]; rw [ef]; exact not_lt.mpr hj₂
    have hfind1 : ∀ k : ℕ, p 0 → ¬ p k → ∃ s < k, p s ∧ ¬ p (s + 1) := by
      intro k; induction k with
      | zero => intros; contradiction
      | succ k ih =>
        intro h0 hk; by_cases hpk : p k
        · exact ⟨k, Nat.lt_succ_self k, hpk, hk⟩
        · obtain ⟨s, hs, a', b'⟩ := ih h0 hpk; exact ⟨s, by omega, a', b'⟩
    have hfind2 : ∀ k : ℕ, ¬ p d → p (d + k) → ∃ s < k, ¬ p (d + s) ∧ p (d + s + 1) := by
      intro k; induction k with
      | zero => intros; contradiction
      | succ k ih =>
        intro h0 hk; by_cases hpk : p (d + k)
        · obtain ⟨s, hs, a', b'⟩ := ih h0 hpk; exact ⟨s, by omega, a', b'⟩
        · exact ⟨k, Nat.lt_succ_self k, hpk, hk⟩
    obtain ⟨s₁, hs₁, h1a, h1b⟩ := hfind1 d hp0 hpd
    obtain ⟨s₂, hs₂, h2a, h2b⟩ := hfind2 (m - d) hpd (by rwa [show d + (m - d) = m by omega])
    let u₁ : Fin m := ⟨(j₁.1 + s₁) % m, Nat.mod_lt _ (by omega)⟩
    let u₂ : Fin m := ⟨(j₁.1 + (d + s₂)) % m, Nat.mod_lt _ (by omega)⟩
    have hmod_succ : ∀ t : ℕ, ((j₁.1 + t) % m + 1) % m = (j₁.1 + (t + 1)) % m := fun t => by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    have he1 : (fx ⟨(u₁.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1 = 2 * m - 2 :=
      htrans u₁ (by dsimp [u₁]; simp only [hmod_succ]; exact ⟨fun _ => h1b, fun _ => h1a⟩)
    have he2 : (fx ⟨(u₂.1 + 1) % m, Nat.mod_lt _ (by omega)⟩).1 = 2 * m - 2 :=
      htrans u₂ (by dsimp [u₂]; simp only [hmod_succ]
                    exact ⟨fun g => (h2a g).elim, fun g => (g h2b).elim⟩)
    have heq_idx := hfx_inj (Fin.ext (he1.trans he2.symm))
    have hmv : (j₁.1 + (s₁ + 1)) % m = (j₁.1 + (d + s₂ + 1)) % m := by
      have := congrArg Fin.val heq_idx
      simpa [u₁, u₂, hmod_succ] using this
    have : s₁ + 1 < d + s₂ + 1 ∧ d + s₂ + 1 ≤ m := by omega
    have hdiff : ((d + s₂ + 1) - (s₁ + 1)) % m = 0 := by
      have h1 : (j₁.1 + (s₁ + 1) + ((d + s₂ + 1) - (s₁ + 1))) % m = (j₁.1 + (s₁ + 1)) % m := by
        rw [show j₁.1 + (s₁ + 1) + ((d + s₂ + 1) - (s₁ + 1)) = j₁.1 + (d + s₂ + 1) by omega, hmv]
      have h2 := Nat.mod_eq_of_lt (show (d + s₂ + 1) - (s₁ + 1) < m by omega)
      by_contra hne
      have hdvd : m ∣ (j₁.1 + (d + s₂ + 1)) - (j₁.1 + (s₁ + 1)) := by
        have := Nat.modEq_iff_dvd' (show j₁.1 + (s₁ + 1) ≤ j₁.1 + (d + s₂ + 1) by omega)
          |>.mp hmv
        exact this
      rw [show (j₁.1 + (d + s₂ + 1)) - (j₁.1 + (s₁ + 1)) = (d + s₂ + 1) - (s₁ + 1) by omega]
        at hdvd
      exact hne (Nat.mod_eq_zero_of_dvd hdvd)
    rw [Nat.mod_eq_of_lt (by omega)] at hdiff; omega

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
  let G : SimpleGraph (Fin N ⊕ Fin (2 * m - 3)) :=
    SimpleGraph.fromRel fun u v =>
      match u, v with
      | Sum.inl _, Sum.inr j => j.1 < m - 2
      | _, _ => False
  refine ⟨G, ?_, ?_⟩
  · rintro ⟨a, b, ha, hb, hadj⟩
    choose fy hfy using fun j : Fin (m - 1) =>
      show ∃ y : Fin (2 * m - 3), b j = Sum.inr y by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp (hb j); exact ⟨y, hy.symm⟩
    have hinj : Function.Injective fy := fun j₁ j₂ e =>
      b.injective ((hfy j₁).trans ((congrArg Sum.inr e).trans (hfy j₂).symm))
    have hsub : (Finset.univ : Finset (Fin (m - 1))).map ⟨fy, hinj⟩ ⊆
        Finset.univ.filter (fun y : Fin (2 * m - 3) => y.1 < m - 2) := fun y hy => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (ha ⟨j.1, by omega⟩)
      have h := hadj ⟨j.1, by omega⟩ j (.inl rfl)
      rw [← hx, hfy j] at h
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [G, SimpleGraph.fromRel_adj] using h⟩
    have hle := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter (fun y : Fin (2 * m - 3) => y.1 < m - 2)).card = m - 2 :=
      (Finset.card_bij (fun (i : Fin (m - 2)) _ => (⟨i.1, by omega⟩ : Fin (2 * m - 3)))
        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
        (fun _ _ _ _ e => Fin.ext (Fin.mk.inj e))
        (fun y hy => ⟨⟨y.1, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
        (Finset.card_fin _)
    rw [Finset.card_map, Finset.card_fin, hfc] at hle; omega
  · rintro ⟨a, b, ha, hb, hadj⟩
    choose fy hfy using fun j : Fin m =>
      show ∃ y : Fin (2 * m - 3), b j = Sum.inr y by
        obtain ⟨y, _, hy⟩ := Finset.mem_map.mp (hb j); exact ⟨y, hy.symm⟩
    have hinj : Function.Injective fy := fun j₁ j₂ e =>
      b.injective ((hfy j₁).trans ((congrArg Sum.inr e).trans (hfy j₂).symm))
    have hsub : (Finset.univ : Finset (Fin m)).map ⟨fy, hinj⟩ ⊆
        Finset.univ.filter (fun y : Fin (2 * m - 3) => m - 2 ≤ y.1) := fun y hy => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hy; obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (ha j)
      have h := hadj j j (.inl rfl); rw [← hx, hfy j, SimpleGraph.compl_adj] at h
      have hn : ¬ (fy j).1 < m - 2 := by simpa [G, SimpleGraph.fromRel_adj] using h.2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_not_lt hn⟩
    have hle := Finset.card_le_card hsub
    have hfc : (Finset.univ.filter (fun y : Fin (2 * m - 3) => m - 2 ≤ y.1)).card = m - 1 :=
      (Finset.card_bij (fun (i : Fin (m - 1)) _ => (⟨m - 2 + i.1, by omega⟩ : Fin (2 * m - 3)))
        (fun _ _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)
        (fun _ _ _ _ e => Fin.ext (by have hfe := Fin.mk.inj e; omega))
        (fun y hy => ⟨⟨y.1 - (m - 2), by have := (Finset.mem_filter.mp hy).2; omega⟩,
          Finset.mem_univ _, Fin.ext (by have :=
            (Finset.mem_filter.mp hy).2; dsimp; omega)⟩)).symm.trans
        (Finset.card_fin _)
    rw [Finset.card_map, Finset.card_fin, hfc] at hle; omega

private def interleaveOdd {V : Type*} : List V → List V → List V
  | [], _ => []
  | [x], _ => [x]
  | x :: x' :: xs, y :: ys => x :: y :: interleaveOdd (x' :: xs) ys
  | x :: _ :: _, [] => [x]

private def interleaveEven {V : Type*} : List V → List V → List V
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => x :: y :: interleaveEven xs ys

private lemma interleaveOdd_props {V : Type*} {G : SimpleGraph V} :
    ∀ (xs ys : List V) (hxl : 1 ≤ xs.length) (hyl : ys.length + 1 = xs.length),
      xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) →
      (∀ (i : ℕ) (hi : i < ys.length),
        G.Adj (xs[i]'(by omega)) (ys[i]'hi) ∧ G.Adj (ys[i]'hi) (xs[i + 1]'(by omega))) →
      (interleaveOdd xs ys).length = 2 * xs.length - 1 ∧
        (interleaveOdd xs ys).Nodup ∧
        (∀ z, z ∈ interleaveOdd xs ys ↔ z ∈ xs ∨ z ∈ ys) ∧
        (interleaveOdd xs ys).IsChain G.Adj ∧
        (∀ p : 0 < (interleaveOdd xs ys).length,
          (interleaveOdd xs ys)[0]'p = xs[0]'(by omega) ∧
          (interleaveOdd xs ys)[(interleaveOdd xs ys).length - 1]'(Nat.sub_lt p Nat.one_pos) =
            xs[xs.length - 1]'(by omega)) := by
  classical
  intro xs; induction xs with
  | nil => intro _ h; simp at h
  | cons x rest ih =>
    rcases rest with _ | ⟨x', xs⟩
    · intro ys _ hyl _ _ _ _
      have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hyl)
      subst hy0
      exact ⟨rfl, List.nodup_singleton x, fun z => by simp [interleaveOdd],
        List.isChain_singleton x, fun _ => ⟨rfl, rfl⟩⟩
    · intro ys _ hyl hndX hndY hdj hadj
      rcases ys with _ | ⟨y, ys⟩
      · simp at hyl
      obtain ⟨hxX, hndX'⟩ := List.nodup_cons.mp hndX; obtain ⟨hyY, hndY'⟩ := List.nodup_cons.mp hndY
      obtain ⟨hlen, hnd, hmem, hch, hends⟩ :=
        ih ys (by simp) (by simp at hyl ⊢; omega) hndX' hndY'
          (fun a ha g => hdj a (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem y g))
          (fun i hi => by
            have h := hadj (i + 1) (by simp; omega)
            simpa only [List.getElem_cons_succ] using h)
      set L' := interleaveOdd (x' :: xs) ys
      have hL'pos : 0 < L'.length := by rw [hlen]; simp; omega
      obtain ⟨hxy, hyx'⟩ := hadj 0 (by simp)
      simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hxy hyx'
      have hxL' : x ∉ L' := fun g => (hmem x).mp g |>.elim hxX
        fun hy => hdj x List.mem_cons_self (List.mem_cons_of_mem y hy)
      have hyL' : y ∉ L' := fun g => (hmem y).mp g |>.elim
        (fun hx => hdj y (List.mem_cons_of_mem x hx) List.mem_cons_self) hyY
      have hxy_ne : x ≠ y := fun e => hdj x List.mem_cons_self (e ▸ List.mem_cons_self)
      change (x :: y :: L').length = _ ∧ _
      refine ⟨by rw [List.length_cons, List.length_cons, hlen]; simp; omega,
        List.nodup_cons.mpr ⟨fun g => (List.mem_cons.mp g).elim hxy_ne hxL',
          List.nodup_cons.mpr ⟨hyL', hnd⟩⟩,
        fun z => by
          change z ∈ x :: y :: L' ↔ _; simp only [List.mem_cons, hmem z]
          exact ⟨fun h => h.elim (fun e => .inl (.inl e)) fun h =>
              h.elim (fun e => .inr (.inl e)) fun h =>
                h.elim (fun e => .inl (.inr e)) fun e => .inr (.inr e),
            fun h => h.elim (fun h => h.elim .inl fun e => .inr (.inr (.inl e)))
              fun h => h.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inr e))⟩,
        List.isChain_cons_cons.mpr ⟨hxy,
          isChain_two_append (l₁ := [y]) (List.isChain_singleton y) hch
            fun _ p₂ => by rw [(hends p₂).1]; exact hyx'⟩,
        fun _ => ⟨rfl, by
          change (x :: y :: L')[L'.length + 1]'(by simp) = _
          have h1 : (x :: y :: L')[L'.length + 1]'(by simp) =
              L'[L'.length - 1]'(Nat.sub_lt hL'pos Nat.one_pos) := by
            exact (getCons x _ _ L'.length _ rfl).trans
              (getCons y L' L'.length (L'.length - 1) _ (by omega))
          exact (h1.trans (hends hL'pos).2).trans (by simp)⟩⟩

private lemma interleaveEven_props {V : Type*} {G : SimpleGraph V} :
    ∀ (xs ys : List V) (hxl : 1 ≤ xs.length) (hyl : ys.length = xs.length),
      xs.Nodup → ys.Nodup → (∀ x ∈ xs, x ∉ ys) →
      (∀ (i : ℕ) (hi : i < xs.length), G.Adj (xs[i]'hi) (ys[i]'(by omega))) →
      (∀ (i : ℕ) (hi : i + 1 < xs.length), G.Adj (ys[i]'(by omega)) (xs[i + 1]'hi)) →
      (interleaveEven xs ys).length = 2 * xs.length ∧
        (interleaveEven xs ys).Nodup ∧
        (∀ z, z ∈ interleaveEven xs ys ↔ z ∈ xs ∨ z ∈ ys) ∧
        (interleaveEven xs ys).IsChain G.Adj ∧
        (∀ p : 0 < (interleaveEven xs ys).length,
          (interleaveEven xs ys)[0]'p = xs[0]'(by omega) ∧
          (interleaveEven xs ys)[(interleaveEven xs ys).length - 1]'(Nat.sub_lt p Nat.one_pos) =
            ys[ys.length - 1]'(by omega)) := by
  classical
  intro xs; induction xs with
  | nil => intro _ h; simp at h
  | cons x xs ih =>
    intro ys _ hyl hndX hndY hdj h1 h2; rcases ys with _ | ⟨y, ys⟩
    · simp at hyl
    obtain ⟨hxX, hndX'⟩ := List.nodup_cons.mp hndX; obtain ⟨hyY, hndY'⟩ := List.nodup_cons.mp hndY
    have hxy : G.Adj x y := h1 0 (by simp); have hxy_ne : x ≠ y := G.ne_of_adj hxy
    rcases xs with _ | ⟨x', xs'⟩
    · have hy0 : ys = [] := List.eq_nil_of_length_eq_zero (by simpa using hyl)
      subst hy0
      exact ⟨by simp [interleaveEven],
        List.nodup_cons.mpr ⟨by simp [interleaveEven, hxy_ne], List.nodup_singleton y⟩,
        fun z => by simp [interleaveEven],
        List.isChain_cons_cons.mpr ⟨hxy, List.isChain_singleton y⟩, fun _ => ⟨rfl, rfl⟩⟩
    · obtain ⟨hlen, hnd, hmem, hch, hends⟩ :=
        ih ys (by simp) (by simpa using hyl) hndX' hndY'
          (fun a ha g => hdj a (List.mem_cons_of_mem x ha) (List.mem_cons_of_mem y g))
          (fun i hi => h1 (i + 1) (Nat.succ_lt_succ hi))
          (fun i hi => h2 (i + 1) (Nat.succ_lt_succ hi))
      set L' := interleaveEven (x' :: xs') ys; have hL'pos : 0 < L'.length := by rw [hlen]; simp
      have hyx' : G.Adj y x' := by simpa using h2 0 (by simp)
      have hxL' : x ∉ L' := fun g => (hmem x).mp g |>.elim hxX
        fun hy => hdj x List.mem_cons_self (List.mem_cons_of_mem y hy)
      have hyL' : y ∉ L' := fun g => (hmem y).mp g |>.elim
        (fun hx => hdj y (List.mem_cons_of_mem x hx) List.mem_cons_self) hyY
      change (x :: y :: L').length = _ ∧ _
      refine ⟨by rw [List.length_cons, List.length_cons, hlen]; simp; omega,
        List.nodup_cons.mpr ⟨fun g => (List.mem_cons.mp g).elim hxy_ne hxL',
          List.nodup_cons.mpr ⟨hyL', hnd⟩⟩,
        fun z => by
          change z ∈ x :: y :: L' ↔ _; simp only [List.mem_cons, hmem z]
          exact ⟨fun h => h.elim (fun e => .inl (.inl e)) fun h =>
              h.elim (fun e => .inr (.inl e)) fun h =>
                h.elim (fun e => .inl (.inr e)) fun e => .inr (.inr e),
            fun h => h.elim (fun h => h.elim .inl fun e => .inr (.inr (.inl e)))
              fun h => h.elim (fun e => .inr (.inl e)) fun e => .inr (.inr (.inr e))⟩,
        List.isChain_cons_cons.mpr ⟨hxy,
          isChain_two_append (l₁ := [y]) (List.isChain_singleton y) hch
            fun _ p₂ => by rw [(hends p₂).1]; exact hyx'⟩,
        fun _ => ⟨rfl, by
          change (x :: y :: L')[L'.length + 1]'(by simp) = _
          have h1' : (x :: y :: L')[L'.length + 1]'(by simp) =
              L'[L'.length - 1]'(Nat.sub_lt hL'pos Nat.one_pos) := by
            exact (getCons x _ _ L'.length _ rfl).trans
              (getCons y L' L'.length (L'.length - 1) _ (by omega))
          have hys : 0 < ys.length := by simp at hyl; omega
          refine (h1'.trans (hends hL'pos).2).trans ?_
          cases ys with
          | nil => simp at hys
          | cons y' ys' => simp⟩⟩

private lemma card_biUnion_disjoint_ge {α β : Type*}
    {I : Finset α} {B : Finset β} (f : α → Finset β)
    (hsub : ∀ x ∈ I, f x ⊆ B)
    (hdj : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (f x) (f y)) :
    ∑ x ∈ I, (f x).card ≤ B.card := by
  classical
  rw [← Finset.card_biUnion (fun x hx y hy hxy => hdj x hx y hy hxy)]
  exact Finset.card_le_card (Finset.biUnion_subset.mpr hsub)

private def IsIncPath {U D : Type*} [DecidableEq D] (A : Finset U) (S : U → Finset D)
    (us : List U) (ds : List D) : Prop :=
  1 ≤ us.length ∧ ∃ (_ : ds.length + 1 = us.length), us.Nodup ∧ ds.Nodup ∧ (∀ u ∈ us, u ∈ A) ∧
    ∀ (j : ℕ) (hj : j < ds.length),
      ds[j]'hj ∈ S (us[j]'(by omega)) ∧ ds[j]'hj ∈ S (us[j + 1]'(by omega))

private lemma isIncPath_reverse {U D : Type*} [DecidableEq D] {A : Finset U} {S : U → Finset D}
    {us : List U} {ds : List D} (h : IsIncPath A S us ds) :
    IsIncPath A S us.reverse ds.reverse := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨by simp [h1], by simp [h2], List.nodup_reverse.mpr h3, List.nodup_reverse.mpr h4,
    fun u hu => h5 u (List.mem_reverse.mp hu), fun j hj => ?_⟩
  simp only [List.length_reverse] at hj; simp only [List.getElem_reverse]
  obtain ⟨a, b⟩ := h6 (ds.length - 1 - j) (by omega)
  refine ⟨?_, ?_⟩
  · have e1 : us[us.length - 1 - j]'(by omega) = us[ds.length - 1 - j + 1]'(by omega) := by
      congr 1; omega
    rwa [e1]
  · have e1 : us[us.length - 1 - (j + 1)]'(by omega) = us[ds.length - 1 - j]'(by omega) := by
      congr 1; omega
    rwa [e1]

private lemma isIncPath_take {U D : Type*} [DecidableEq D] {A : Finset U} {S : U → Finset D}
    {us : List U} {ds : List D} (h : IsIncPath A S us ds) {k : ℕ} (hk : k < us.length) :
    IsIncPath A S (us.take (k + 1)) (ds.take k) := by
  rcases h with ⟨_, h2, h3, h4, h5, h6⟩
  refine ⟨by simp; omega, by simp; omega, h3.take, h4.take,
    fun u hu => h5 u (List.mem_of_mem_take hu), fun j hj => ?_⟩
  have hjk : j < k := by simp at hj; omega
  simpa [List.getElem_take] using h6 j (by omega)

private lemma isIncPath_drop {U D : Type*} [DecidableEq D] {A : Finset U} {S : U → Finset D}
    {us : List U} {ds : List D} (h : IsIncPath A S us ds) {k : ℕ} (hk : k < us.length) :
    IsIncPath A S (us.drop k) (ds.drop k) := by
  rcases h with ⟨_, h2, h3, h4, h5, h6⟩
  refine ⟨by simp; omega, by simp; omega, h3.drop, h4.drop,
    fun u hu => h5 u (List.mem_of_mem_drop hu), fun j hj => ?_⟩
  have hjd : k + j < ds.length := by simp at hj; omega
  obtain ⟨a, b⟩ := h6 (k + j) hjd
  simp only [List.getElem_drop]
  refine ⟨a, ?_⟩
  have e1 : us[k + (j + 1)]'(by omega) = us[k + j + 1]'(by omega) := by congr 1
  rwa [e1]

private lemma isIncPath_glue {U D : Type*} [DecidableEq D] {A : Finset U} {S : U → Finset D}
    {u₁ u₂ : List U} {d₁ d₂ : List D} (f : D)
    (h₁ : IsIncPath A S u₁ d₁) (h₂ : IsIncPath A S u₂ d₂)
    (hdjU : ∀ x ∈ u₁, x ∉ u₂) (hdjD : ∀ x ∈ d₁, x ∉ d₂)
    (hf1 : f ∉ d₁) (hf2 : f ∉ d₂)
    (hfl : f ∈ S (u₁[u₁.length - 1]'(by have := h₁.1; omega)))
    (hfr : f ∈ S (u₂[0]'(by have := h₂.1; omega))) :
    IsIncPath A S (u₁ ++ u₂) (d₁ ++ f :: d₂) := by
  rcases h₁ with ⟨p1, l1, nu1, nd1, su1, a1⟩
  rcases h₂ with ⟨p2, l2, nu2, nd2, su2, a2⟩
  refine ⟨by simp; omega, by simp; omega,
    List.nodup_append.mpr ⟨nu1, nu2, fun x hx y hy e => hdjU x hx (e ▸ hy)⟩,
    List.nodup_append.mpr ⟨nd1, List.nodup_cons.mpr ⟨hf2, nd2⟩, fun x hx y hy e =>
      (List.mem_cons.mp hy).elim (fun ef => hf1 (ef ▸ e ▸ hx))
        fun hy' => hdjD x hx (e ▸ hy')⟩,
    fun u hu => (List.mem_append.mp hu).elim (su1 u) (su2 u),
    fun j hj => ?_⟩
  simp only [List.length_append, List.length_cons] at hj; by_cases hlt : j < d₁.length
  · rw [List.getElem_append_left hlt, List.getElem_append_left (by omega),
      List.getElem_append_left (by omega)]
    exact a1 j hlt
  · by_cases heq : j = d₁.length
    · subst heq
      have ed : (d₁ ++ f :: d₂)[d₁.length]'(by simp) = f := by simp
      rw [ed, List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
      have el : u₁[d₁.length]'(by omega) = u₁[u₁.length - 1]'(by omega) := by congr 1; omega
      have er : u₂[d₁.length + 1 - u₁.length]'(by omega) = u₂[0]'(by omega) := by congr 1; omega
      exact ⟨el ▸ hfl, er ▸ hfr⟩
    · have hk : j - d₁.length - 1 < d₂.length := by omega
      have ed : (d₁ ++ f :: d₂)[j]'(by simp; omega) = d₂[j - d₁.length - 1]'hk := by
        rw [List.getElem_append_right (by omega)]
        exact getCons f d₂ (j - d₁.length) (j - d₁.length - 1) _ (by omega)
      rw [ed, List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
      obtain ⟨ga, gb⟩ := a2 (j - d₁.length - 1) hk
      have ea : u₂[j - u₁.length]'(by omega) = u₂[j - d₁.length - 1]'(by omega) := by
        congr 1; omega
      have eb : u₂[j + 1 - u₁.length]'(by omega) = u₂[j - d₁.length - 1 + 1]'(by omega) := by
        congr 1; omega
      rw [ea, eb]; exact ⟨ga, gb⟩

private lemma hasIncidenceHamiltonPath_of_isIncPath {U D : Type*} [DecidableEq D]
    {A : Finset U} {S : U → Finset D} {m : ℕ} {us : List U} {ds : List D}
    (hA : A.card = m) (hp : IsIncPath A S us ds) (hlen : us.length = m) :
    HasIncidenceHamiltonPath A S m := by
  suffices ∀ [DecidableEq U], HasIncidenceHamiltonPath A S m from
    @this (Classical.typeDecidableEq U)
  intro _
  rcases hp with ⟨_, hdl, hnu, hnd, hsub, hadj⟩
  let uEmb : Fin m ↪ U :=
    ⟨fun i => us[i.1]'(by omega), fun i j e => Fin.ext (hnu.getElem_inj_iff.mp e)⟩
  let dEmb : Fin (m - 1) ↪ D :=
    ⟨fun j => ds[j.1]'(by omega), fun i j e => Fin.ext (hnd.getElem_inj_iff.mp e)⟩
  have hAeq : us.toFinset = A := Finset.eq_of_subset_of_card_le
    (fun x hx => hsub x (List.mem_toFinset.mp hx))
    (by rw [List.toFinset_card_of_nodup hnu, hlen, hA])
  refine ⟨uEmb, dEmb, fun i => hsub _ (List.getElem_mem _), fun x hx => ?_, fun i j hij => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp (hAeq.symm ▸ hx))
    exact ⟨⟨k, hlen ▸ hk⟩, rfl⟩
  · rcases hij with h0 | h1
    · have eu : uEmb i = us[j.1]'(by omega) := by
        change us[i.1]'(by omega) = us[j.1]'(by omega); congr 1
      exact eu ▸ (hadj j.1 (by omega)).1
    · have eu : uEmb i = us[j.1 + 1]'(by omega) := by
        change us[i.1]'(by omega) = us[j.1 + 1]'(by omega); congr 1
      exact eu ▸ (hadj j.1 (by omega)).2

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
  suffices ∀ [DecidableEq U], HasIncidenceHamiltonPath A S m from
    @this (Classical.typeDecidableEq U)
  intro _
  have hex1 : ∃ us ds, IsIncPath A S us ds := by
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    exact ⟨[u₀], [], by simp, by simp, List.nodup_singleton u₀, List.nodup_nil,
      by simp [hu₀], fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hbdd : ∀ us ds, IsIncPath A S us ds → us.length ≤ m := fun us _ h => by
    rcases h with ⟨_, _, hnd, _, hsub', _⟩
    have := Finset.card_le_card (s := us.toFinset) (t := A)
      (fun x hx => hsub' x (List.mem_toFinset.mp hx))
    rw [List.toFinset_card_of_nodup hnd, hA] at this; exact this
  have hmax_ex : ∀ rem k : ℕ, m - k ≤ rem →
      (∃ us ds, IsIncPath A S us ds ∧ k ≤ us.length) →
      ∃ us ds, IsIncPath A S us ds ∧
        ∀ us' ds', IsIncPath A S us' ds' → us'.length ≤ us.length := by
    intro rem; induction rem with
    | zero =>
      intro k hk0 ⟨us, ds, hp, hle⟩
      exact ⟨us, ds, hp, fun us' ds' hp' => (hbdd us' ds' hp').trans (by omega)⟩
    | succ rem ih =>
      intro k hkr hk; by_cases hnext : ∃ us ds, IsIncPath A S us ds ∧ k + 1 ≤ us.length
      · obtain ⟨u', d', hp', hle'⟩ := hnext
        have := hbdd u' d' hp'; exact ih (k + 1) (by omega) ⟨u', d', hp', hle'⟩
      · obtain ⟨us, ds, hp, _⟩ := hk
        exact ⟨us, ds, hp, fun us' ds' hp' => by
          by_contra hgt; exact hnext ⟨us', ds', hp', by omega⟩⟩
  obtain ⟨u₀, d₀, hp₀⟩ := hex1
  obtain ⟨us, ds, hp, hmax⟩ := hmax_ex m 1 (by omega) ⟨u₀, d₀, hp₀, hp₀.1⟩; set r := us.length
  have hrm : r ≤ m := hbdd us ds hp; by_cases hfull : r = m
  · exact hasIncidenceHamiltonPath_of_isIncPath hA hp hfull
  exfalso
  have hrlt : r < m := by omega
  rcases hp with ⟨hr1, hdl, hnu, hnd, husA, hadj⟩
  have hp : IsIncPath A S us ds := ⟨hr1, hdl, hnu, hnd, husA, hadj⟩
  have no_longer : ∀ u' d', IsIncPath A S u' d' → u'.length ≤ r := hmax
  have hdiff_pos : 0 < (A \ us.toFinset).card := by
    have := Finset.card_sdiff_add_card_inter A us.toFinset
    have hsub' : us.toFinset ⊆ A := fun x hx => husA x (List.mem_toFinset.mp hx)
    rw [Finset.inter_eq_right.mpr hsub', List.toFinset_card_of_nodup hnu, hA] at this; omega
  obtain ⟨w', hw'⟩ := Finset.card_pos.mp hdiff_pos
  have hchain := hconn (us[0]'(by omega)) (husA _ (List.getElem_mem _)) w'
    (Finset.mem_sdiff.mp hw').1
  have hbridge : ∀ {z},
      Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ (overlapGraph S).Adj x y)
        (us[0]'(by omega)) z →
      z ∉ us → ∃ w ∈ A, w ∉ us ∧ ∃ (k : ℕ) (hk : k < r), (S w ∩ S (us[k]'hk)).Nonempty := by
    intro z hz; induction hz with
    | refl => intro hn; exact (hn (List.getElem_mem _)).elim
    | @tail x y _ hxy ih =>
      intro hy; by_cases hx : x ∈ us
      · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
        have hov : (S y ∩ S (us[k]'hk)).Nonempty := by
          obtain ⟨_, h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp hxy.2.2
          exact h.elim (fun g => by rwa [Finset.inter_comm]) id
        exact ⟨y, hxy.2.1, hy, k, hk, hov⟩
      · exact ih hx
  obtain ⟨w, hwA, hwn, k₀, hk₀, e₀, he₀⟩ :=
    hbridge hchain (fun g => (Finset.mem_sdiff.mp hw').2 (List.mem_toFinset.mpr g))
  have hsingle : ∀ z ∈ A, IsIncPath A S [z] [] := fun z hz =>
    ⟨by simp, by simp, List.nodup_singleton z, List.nodup_nil, by simp [hz],
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have hr2 : 2 ≤ r := by
    by_contra hlt2
    have er1 : r = 1 := by omega
    have hk0 : k₀ = 0 := by omega
    subst hk0; have hd0 : ds = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hp2 := isIncPath_glue e₀ (hsingle w hwA) (hd0 ▸ hp)
      (by simp [hwn]) (by simp) (by simp) (by simp)
      (by simpa using (Finset.mem_inter.mp he₀).1)
      (by simpa using (Finset.mem_inter.mp he₀).2)
    have := no_longer _ _ hp2; simp at this; omega
  let C : Finset D := ds.toFinset
  have hCc : C.card = r - 1 := by rw [List.toFinset_card_of_nodup hnd]; omega
  have hCB : C ⊆ B := fun d hd => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hd)
    exact hsub _ (husA _ (List.getElem_mem _)) (hadj j hj).1
  set t := q - (r - 1); have ht2 : 2 ≤ t := by omega
  have hBC : (B \ C).card ≤ q + t := by
    have := Finset.card_sdiff_add_card_inter B C
    rw [Finset.inter_eq_right.mpr hCB, hCc] at this; omega
  set T : U → Finset D := fun x => S x \ C
  have hTsub : ∀ x ∈ A, T x ⊆ B \ C := fun x hx =>
    Finset.sdiff_subset_sdiff (hsub x hx) (Finset.Subset.refl _)
  have hTcard : ∀ x ∈ A, t ≤ (T x).card := fun x hx => by
    have := Finset.card_sdiff_add_card_inter (S x) C
    have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S x) (s₂ := C))
    have := hdeg x hx; change (T x).card + _ = _ at *; rw [hCc] at *; omega
  have hdisj_w0 : Disjoint (T w) (T (us[0]'(by omega))) := by
    rw [Finset.disjoint_left]; intro f hfw hf0
    have hp' := isIncPath_glue f (hsingle w hwA) hp (by simp [hwn]) (by simp) (by simp)
      (fun g => (Finset.mem_sdiff.mp hfw).2 (List.mem_toFinset.mpr g))
      (by simpa using (Finset.mem_sdiff.mp hfw).1) (Finset.mem_sdiff.mp hf0).1
    have := no_longer _ _ hp'; simp at this; omega
  have hdisj_wl : Disjoint (T w) (T (us[r - 1]'(by omega))) := by
    rw [Finset.disjoint_left]; intro f hfw hfl
    have hp' := isIncPath_glue f hp (hsingle w hwA)
      (fun x hx g => hwn ((List.mem_singleton.mp g) ▸ hx)) (by simp)
      (fun g => (Finset.mem_sdiff.mp hfw).2 (List.mem_toFinset.mpr g)) (by simp)
      (Finset.mem_sdiff.mp hfl).1 (by simpa using (Finset.mem_sdiff.mp hfw).1)
    have := no_longer _ _ hp'; simp at this; omega
  have hdisj_0l : Disjoint (T (us[0]'(by omega))) (T (us[r - 1]'(by omega))) := by
    rw [Finset.disjoint_left]; intro d_cl hd0 hdl'
    have hd_cl_n : d_cl ∉ ds := fun g => (Finset.mem_sdiff.mp hd0).2 (List.mem_toFinset.mpr g)
    have rot : ∀ (j : ℕ) (hj : j < ds.length),
        IsIncPath A S (us.drop (j + 1) ++ us.take (j + 1))
          (ds.drop (j + 1) ++ d_cl :: ds.take j) := fun j hj => by
      have pL := isIncPath_drop hp (show j + 1 < r by omega)
      have pR := isIncPath_take hp (show j < r by omega)
      have hndU : (us.take (j + 1) ++ us.drop (j + 1)).Nodup :=
        (List.take_append_drop (j + 1) us).symm ▸ hnu
      obtain ⟨_, _, djU⟩ := List.nodup_append.mp hndU
      have hndD : (ds.take (j + 1) ++ ds.drop (j + 1)).Nodup :=
        (List.take_append_drop (j + 1) ds).symm ▸ hnd
      obtain ⟨_, _, djD⟩ := List.nodup_append.mp hndD
      refine isIncPath_glue d_cl pL pR
        (fun x hx hy => djU x hy x hx rfl)
        (fun x hx hy => djD x (List.take_subset_take_left ds (by omega) hy) x hx rfl)
        (fun g => hd_cl_n (List.mem_of_mem_drop g))
        (fun g => hd_cl_n (List.mem_of_mem_take g))
        (by convert (Finset.mem_sdiff.mp hdl').1 using 2
            simp only [List.length_drop, List.getElem_drop]; congr 1; omega)
        (by simpa [List.getElem_take] using (Finset.mem_sdiff.mp hd0).1)
    by_cases heC : e₀ ∈ ds
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem heC
      have prot := rot j hj
      have he_not : ds[j] ∉ ds.drop (j + 1) ++ d_cl :: ds.take j := by
        simp only [List.mem_append, List.mem_cons, not_or]
        refine ⟨fun g => ?_, fun e => hd_cl_n (e ▸ List.getElem_mem _), fun g => ?_⟩
        · obtain ⟨t', ht', et⟩ := List.getElem_of_mem g
          rw [List.getElem_drop] at et; have := hnd.getElem_inj_iff.mp et; omega
        · obtain ⟨t', ht', et⟩ := List.getElem_of_mem g
          have ht'' : t' < j := by simp at ht'; omega
          rw [List.getElem_take] at et; have := hnd.getElem_inj_iff.mp et; omega
      have hp' := isIncPath_glue (ds[j]) (hsingle w hwA) prot
        (fun _ hx g => hwn (by
          obtain rfl := List.mem_singleton.mp hx
          exact (List.mem_append.mp g).elim List.mem_of_mem_drop List.mem_of_mem_take))
        (by simp) (by simp) he_not
        (by simpa using (Finset.mem_inter.mp he₀).1)
        (by have e0 : (us.drop (j + 1) ++ us.take (j + 1))[0]'(by
                simp only [List.length_append, List.length_drop]; omega) =
                us[j + 1]'(by omega) := by
              rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
            exact e0.symm ▸ (hadj j hj).2)
      have := no_longer _ _ hp'
      simp [List.length_drop, List.length_take] at this; omega
    · by_cases hecl : e₀ = d_cl
      · subst hecl
        have hp' := isIncPath_glue e₀ (hsingle w hwA) hp (by simp [hwn]) (by simp) (by simp)
          hd_cl_n (by simpa using (Finset.mem_inter.mp he₀).1) (Finset.mem_sdiff.mp hd0).1
        have := no_longer _ _ hp'; simp at this; omega
      · rcases Nat.eq_zero_or_pos k₀ with rfl | hkpos
        · have hp' := isIncPath_glue e₀ (hsingle w hwA) hp (by simp [hwn]) (by simp) (by simp)
            heC (by simpa using (Finset.mem_inter.mp he₀).1) (Finset.mem_inter.mp he₀).2
          have := no_longer _ _ hp'; simp at this; omega
        · have prot := rot (k₀ - 1) (by omega)
          have he_not : e₀ ∉ ds.drop k₀ ++ d_cl :: ds.take (k₀ - 1) := by
            simp only [List.mem_append, List.mem_cons, not_or]
            exact ⟨fun g => heC (List.mem_of_mem_drop g), hecl,
              fun g => heC (List.mem_of_mem_take g)⟩
          have hp' := isIncPath_glue e₀ (hsingle w hwA)
            (by simpa [show k₀ - 1 + 1 = k₀ by omega] using prot)
            (fun _ hx g => hwn (by
              obtain rfl := List.mem_singleton.mp hx
              exact (List.mem_append.mp g).elim List.mem_of_mem_drop List.mem_of_mem_take))
            (by simp) (by simp) he_not
            (by simpa using (Finset.mem_inter.mp he₀).1)
            (by have e0 : (us.drop k₀ ++ us.take k₀)[0]'(by
                    simp only [List.length_append, List.length_drop]; omega) = us[k₀]'hk₀ := by
                  rw [List.getElem_append_left (by rw [List.length_drop]; omega),
                    List.getElem_drop]; congr 1
                exact e0.symm ▸ (Finset.mem_inter.mp he₀).2)
          have := no_longer _ _ hp'
          simp [List.length_drop, List.length_take] at this; omega
  set a := (T w).card
  have ha_ub : a ≤ q - t := by
    have u0_ne_ul : us[0]'(by omega) ≠ us[r - 1]'(by omega) := fun e => by
      have := hnu.getElem_inj_iff.mp e; omega
    let I3 : Finset U := {w, us[0]'(by omega), us[r - 1]'(by omega)}
    have hw0 : w ≠ us[0]'(by omega) := fun e => hwn (e ▸ List.getElem_mem _)
    have hwl : w ≠ us[r - 1]'(by omega) := fun e => hwn (e ▸ List.getElem_mem _)
    have hsum := card_biUnion_disjoint_ge (I := I3) (B := B \ C) T
      (fun x hx => by
        simp only [I3, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hTsub _ hwA
        · exact hTsub _ (husA _ (List.getElem_mem _))
        · exact hTsub _ (husA _ (List.getElem_mem _)))
      (fun x hx y hy hxy => by
        simp only [I3, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
        exacts [(hxy rfl).elim, hdisj_w0, hdisj_wl, hdisj_w0.symm, (hxy rfl).elim, hdisj_0l,
          hdisj_wl.symm, hdisj_0l.symm, (hxy rfl).elim])
    rw [Finset.sum_insert (by simp [hw0, hwl]), Finset.sum_pair u0_ne_ul] at hsum
    have := hTcard _ (husA _ (List.getElem_mem (l := us) (n := 0) (by omega)))
    have := hTcard _ (husA _ (List.getElem_mem (l := us) (n := r - 1) (by omega))); omega
  let J : Finset (Fin ds.length) := Finset.univ.filter fun j => ds[j.1] ∈ S w
  set s := J.card
  have hs_eq : s = (S w ∩ C).card :=
    Finset.card_bij (fun (j : Fin ds.length) _ => ds[j.1])
      (fun j hj => Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hj).2, List.mem_toFinset.mpr (List.getElem_mem _)⟩)
      (fun _ _ _ _ e => Fin.ext (hnd.getElem_inj_iff.mp e))
      (fun d hd => by
        obtain ⟨hdw, hdC⟩ := Finset.mem_inter.mp hd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hdC)
        exact ⟨⟨j, hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdw⟩, rfl⟩)
  have hs_lb : q - a ≤ s := by
    have h1 := Finset.card_sdiff_add_card_inter (S w) C
    change (T w).card + _ = _ at h1; have := hdeg w hwA; omega
  have hs2 : 2 ≤ s := by omega
  have hdj_wj : ∀ j ∈ J, Disjoint (T w) (T (us[j.1 + 1]'(by omega))) := fun j hj => by
    rw [Finset.disjoint_left]; intro f hfw hfj
    have hdj_w : ds[j.1] ∈ S w := (Finset.mem_filter.mp hj).2
    have hfn : f ∉ ds := fun g => (Finset.mem_sdiff.mp hfw).2 (List.mem_toFinset.mpr g)
    have hndU : (us.take (j.1 + 1) ++ us.drop (j.1 + 1)).Nodup :=
      (List.take_append_drop (j.1 + 1) us).symm ▸ hnu
    obtain ⟨_, _, djU⟩ := List.nodup_append.mp hndU
    have hndD : (ds.take (j.1 + 1) ++ ds.drop (j.1 + 1)).Nodup :=
      (List.take_append_drop (j.1 + 1) ds).symm ▸ hnd
    obtain ⟨_, _, djD⟩ := List.nodup_append.mp hndD
    have hdj_nt : ds[j.1] ∉ ds.take j.1 := fun g => by
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem g; have : i < j.1 := by simp at hi; omega
      rw [List.getElem_take] at ei; have := hnd.getElem_inj_iff.mp ei; omega
    have hdj_nd : ds[j.1] ∉ ds.drop (j.1 + 1) := fun g => by
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem g
      rw [List.getElem_drop] at ei; have := hnd.getElem_inj_iff.mp ei; omega
    have p1 := isIncPath_glue (ds[j.1]) (isIncPath_take hp (show j.1 < r by omega)) (hsingle w hwA)
      (fun x hx g => hwn ((List.mem_singleton.mp g) ▸ List.mem_of_mem_take hx))
      (by simp) hdj_nt (by simp)
      (by convert (hadj j.1 j.2).1 using 2
          rw [List.getElem_take]; congr 1
          rw [List.length_take, Nat.min_eq_left (by have := j.2; omega)]; omega)
      (by simpa using hdj_w)
    have p2 := isIncPath_glue f p1 (isIncPath_drop hp (show j.1 + 1 < r by omega))
      (fun x hx hy => (List.mem_append.mp hx).elim (fun h => djU x h x hy rfl)
        fun h => hwn ((List.mem_singleton.mp h) ▸ List.mem_of_mem_drop hy))
      (fun x hx hy => (List.mem_append.mp hx).elim
        (fun h => djD x (List.take_subset_take_left ds (by omega) h) x hy rfl)
        fun h => hdj_nd ((List.mem_singleton.mp h) ▸ hy))
      (fun g => (List.mem_append.mp g).elim (fun h => hfn (List.mem_of_mem_take h))
        fun h => hfn ((List.mem_singleton.mp h) ▸ List.getElem_mem _))
      (fun g => hfn (List.mem_of_mem_drop g))
      (by simpa using (Finset.mem_sdiff.mp hfw).1)
      (by simpa [List.getElem_drop] using (Finset.mem_sdiff.mp hfj).1)
    have := no_longer _ _ p2
    simp [List.length_take, List.length_drop] at this; omega
  have hdj_0j : ∀ j ∈ J, Disjoint (T (us[0]'(by omega))) (T (us[j.1 + 1]'(by omega))) :=
      fun j hj => by
    rw [Finset.disjoint_left]; intro f hf0 hfj
    have hdj_w : ds[j.1] ∈ S w := (Finset.mem_filter.mp hj).2
    have hfn : f ∉ ds := fun g => (Finset.mem_sdiff.mp hf0).2 (List.mem_toFinset.mpr g)
    have hndU : (us.take (j.1 + 1) ++ us.drop (j.1 + 1)).Nodup :=
      (List.take_append_drop (j.1 + 1) us).symm ▸ hnu
    obtain ⟨_, _, djU⟩ := List.nodup_append.mp hndU
    have hndD : (ds.take (j.1 + 1) ++ ds.drop (j.1 + 1)).Nodup :=
      (List.take_append_drop (j.1 + 1) ds).symm ▸ hnd
    obtain ⟨_, _, djD⟩ := List.nodup_append.mp hndD
    have hdj_nt : ds[j.1] ∉ ds.take j.1 := fun g => by
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem g; have : i < j.1 := by simp at hi; omega
      rw [List.getElem_take] at ei; have := hnd.getElem_inj_iff.mp ei; omega
    have hdj_nd : ds[j.1] ∉ ds.drop (j.1 + 1) := fun g => by
      obtain ⟨i, hi, ei⟩ := List.getElem_of_mem g
      rw [List.getElem_drop] at ei; have := hnd.getElem_inj_iff.mp ei; omega
    have p1 := isIncPath_glue (ds[j.1]) (hsingle w hwA)
      (isIncPath_reverse (isIncPath_take hp (show j.1 < r by omega)))
      (fun _ hx hy => hwn ((List.mem_singleton.mp hx) ▸
        List.mem_of_mem_take (List.mem_reverse.mp hy)))
      (by simp) (by simp) (fun g => hdj_nt (List.mem_reverse.mp g))
      (by simpa using hdj_w)
      (by convert (hadj j.1 j.2).1 using 2
          rw [List.getElem_reverse, List.getElem_take]; congr 1
          rw [List.length_take, Nat.min_eq_left (by have := j.2; omega)]; omega)
    have p2 := isIncPath_glue f p1 (isIncPath_drop hp (show j.1 + 1 < r by omega))
      (fun x hx hy => (List.mem_cons.mp hx).elim (fun e => hwn (e ▸ List.mem_of_mem_drop hy))
        fun h => djU x (List.mem_reverse.mp h) x hy rfl)
      (fun x hx hy => (List.mem_cons.mp hx).elim (fun e => hdj_nd (e ▸ hy))
        fun h => djD x (List.take_subset_take_left ds (by omega) (List.mem_reverse.mp h)) x hy rfl)
      (fun g => (List.mem_cons.mp g).elim (fun e => hfn (e ▸ List.getElem_mem _))
        fun h => hfn (List.mem_of_mem_take (List.mem_reverse.mp h)))
      (fun g => hfn (List.mem_of_mem_drop g))
      (by convert (Finset.mem_sdiff.mp hf0).1 using 2
          have hj2 := j.2
          dsimp only [List.cons_append, List.nil_append]
          refine (getCons w _ _ ((us.take (j.1 + 1)).length - 1) _
            (by simp [List.length_take]; omega)).trans ?_
          rw [List.getElem_reverse, List.getElem_take]; congr 1; omega)
      (by simpa [List.getElem_drop] using (Finset.mem_sdiff.mp hfj).1)
    have := no_longer _ _ p2
    simp [List.length_take, List.length_drop] at this; omega
  have hdj_jl : ∀ j ∈ J, ∀ l ∈ J, j.1 < l.1 →
      Disjoint (T (us[j.1 + 1]'(by omega))) (T (us[l.1 + 1]'(by omega))) := fun j hj l hl hjl => by
    rw [Finset.disjoint_left]; intro f hfj hfl
    have hdj_w : ds[j.1] ∈ S w := (Finset.mem_filter.mp hj).2
    have hdl_w : ds[l.1] ∈ S w := (Finset.mem_filter.mp hl).2
    have hfn : f ∉ ds := fun g => (Finset.mem_sdiff.mp hfj).2 (List.mem_toFinset.mpr g)
    have pA := isIncPath_take hp (show j.1 < r by omega)
    have pM : IsIncPath A S ((us.take (l.1 + 1)).drop (j.1 + 1)).reverse
        ((ds.take l.1).drop (j.1 + 1)).reverse :=
      isIncPath_reverse (by
        have := isIncPath_drop (isIncPath_take hp (show l.1 < r by omega))
          (show j.1 + 1 < (us.take (l.1 + 1)).length by simp; omega)
        exact this)
    have pC := isIncPath_drop hp (show l.1 + 1 < r by omega)
    have idxU : ∀ {x}, (∃ (i : ℕ) (hi : i < j.1 + 1), us[i]'(by omega) = x) →
        ∀ i', j.1 + 1 ≤ i' → (hi' : i' < r) → us[i']'hi' ≠ x := fun ⟨i, hi, ei⟩ i' hge _ e => by
      have := hnu.getElem_inj_iff.mp (ei.trans e.symm); omega
    have memA_U : ∀ x ∈ us.take (j.1 + 1),
        ∃ (i : ℕ) (hi : i < j.1 + 1), us[i]'(by omega) = x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨i, by simp at hi; omega, by simp [List.getElem_take]⟩
    have memM_U : ∀ x ∈ ((us.take (l.1 + 1)).drop (j.1 + 1)).reverse,
        ∃ (i : ℕ) (_ : j.1 + 1 ≤ i) (hi : i < l.1 + 1), us[i]'(by omega) = x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hx)
      simp only [List.length_drop, List.length_take] at hi
      exact ⟨j.1 + 1 + i, by omega, by omega, by simp [List.getElem_drop, List.getElem_take]⟩
    have memC_U : ∀ x ∈ us.drop (l.1 + 1), ∃ i, l.1 + 1 ≤ i ∧ ∃ hi : i < r, us[i]'hi = x :=
      fun x hx => by
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_drop] at hi
        exact ⟨l.1 + 1 + i, by omega, by omega, by simp [List.getElem_drop]⟩
    have memA_D : ∀ x ∈ ds.take j.1,
        ∃ (i : ℕ) (hi : i < j.1), ds[i]'(by omega) = x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      exact ⟨i, by simp at hi; omega, by simp [List.getElem_take]⟩
    have memM_D : ∀ x ∈ ((ds.take l.1).drop (j.1 + 1)).reverse,
        ∃ (i : ℕ) (_ : j.1 + 1 ≤ i) (hi : i < l.1), ds[i]'(by omega) = x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_reverse.mp hx)
      simp only [List.length_drop, List.length_take, Nat.min_eq_left (by omega : l.1 ≤ ds.length)]
        at hi
      exact ⟨j.1 + 1 + i, by omega, by omega, by simp [List.getElem_drop, List.getElem_take]⟩
    have memC_D : ∀ x ∈ ds.drop (l.1 + 1),
        ∃ i, l.1 + 1 ≤ i ∧ ∃ hi : i < ds.length, ds[i]'hi = x := fun x hx => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_drop] at hi
      exact ⟨l.1 + 1 + i, by omega, by omega, by simp [List.getElem_drop]⟩
    have d_ne : ∀ {i₁ i₂} (h₁ : i₁ < ds.length) (h₂ : i₂ < ds.length), i₁ ≠ i₂ →
        ds[i₁]'h₁ ≠ ds[i₂]'h₂ := fun _ _ ne e => ne (hnd.getElem_inj_iff.mp e)
    have p1 := isIncPath_glue (ds[j.1]) pA (hsingle w hwA)
      (fun x hx g => hwn ((List.mem_singleton.mp g) ▸ List.mem_of_mem_take hx))
      (by simp) (fun g => let ⟨i, hi, e⟩ := memA_D _ g; d_ne _ j.2 (by omega) e) (by simp)
      (by convert (hadj j.1 j.2).1 using 2
          rw [List.getElem_take]; congr 1
          rw [List.length_take, Nat.min_eq_left (by have := j.2; omega)]; omega)
      (by simpa using hdj_w)
    have p2 := isIncPath_glue (ds[l.1]) p1 pM
      (fun x hx hy => (List.mem_append.mp hx).elim
        (fun h => let ⟨i', hge, _, ey⟩ := memM_U x hy; idxU (memA_U x h) i' hge (by omega) ey)
        fun h => hwn ((List.mem_singleton.mp h) ▸
          List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp hy))))
      (fun x hx hy => by
        obtain ⟨i₂, hge, hlt, e₂⟩ := memM_D x hy; rcases List.mem_append.mp hx with h | h
        · obtain ⟨i₁, hi₁, e₁⟩ := memA_D x h; exact d_ne _ _ (by omega) (e₁.trans e₂.symm)
        · obtain rfl := List.mem_singleton.mp h; exact d_ne j.2 _ (by omega) e₂.symm)
      (fun g => (List.mem_append.mp g).elim
        (fun h => let ⟨i, hi, e⟩ := memA_D _ h; d_ne _ l.2 (by omega) e)
        fun h => d_ne l.2 j.2 (by omega) (List.mem_singleton.mp h))
      (fun g => let ⟨i, _, hi, e⟩ := memM_D _ g; d_ne _ l.2 (by omega) e)
      (by simpa using hdl_w)
      (by convert (hadj l.1 l.2).1 using 2
          simp only [List.getElem_reverse, List.length_drop, List.length_take,
            List.getElem_drop, List.getElem_take]; congr 1; omega)
    have p3 := isIncPath_glue f p2 pC
      (fun x hx hy => by
        obtain ⟨i₃, hge₃, hi₃, e₃⟩ := memC_U x hy; rcases List.mem_append.mp hx with h12 | hm'
        · rcases List.mem_append.mp h12 with ha | hw'
          · exact idxU (memA_U x ha) i₃ (by omega) hi₃ e₃
          · exact hwn ((List.mem_singleton.mp hw') ▸ List.mem_of_mem_drop hy)
        · obtain ⟨i₂, _, hlt₂, e₂⟩ := memM_U x hm'
          have := hnu.getElem_inj_iff.mp (e₂.trans e₃.symm); omega)
      (fun x hx hy => by
        obtain ⟨i₃, hge₃, hi₃, e₃⟩ := memC_D x hy; rcases List.mem_append.mp hx with h12 | hdl'
        · rcases List.mem_append.mp h12 with ha | hdj'
          · obtain ⟨i₁, hi₁, e₁⟩ := memA_D x ha; exact d_ne _ hi₃ (by omega) (e₁.trans e₃.symm)
          · obtain rfl := List.mem_singleton.mp hdj'; exact d_ne j.2 hi₃ (by omega) e₃.symm
        · rcases List.mem_cons.mp hdl' with rfl | hm'
          · exact d_ne l.2 hi₃ (by omega) e₃.symm
          · obtain ⟨i₂, _, hlt₂, e₂⟩ :=
            memM_D x hm'; exact d_ne _ hi₃ (by omega) (e₂.trans e₃.symm))
      (fun g => by
        rcases List.mem_append.mp g with h12 | hdl'
        · rcases List.mem_append.mp h12 with ha | hdj'
          · exact hfn (List.mem_of_mem_take ha)
          · exact hfn ((List.mem_singleton.mp hdj') ▸ List.getElem_mem _)
        · rcases List.mem_cons.mp hdl' with rfl | hm'
          · exact hfn (List.getElem_mem _)
          · exact hfn (List.mem_of_mem_take (List.mem_of_mem_drop (List.mem_reverse.mp hm'))))
      (fun g => hfn (List.mem_of_mem_drop g))
      (by convert (Finset.mem_sdiff.mp hfj).1 using 2
          have hposM : 0 < ((us.take (l.1 + 1)).drop (j.1 + 1)).reverse.length := by simp; omega
          have hj2 := j.2; have hl2 := l.2
          rw [List.getElem_append_right (by simp; omega), List.getElem_reverse]
          simp only [List.length_append, List.length_reverse, List.length_drop, List.length_take,
            List.getElem_drop, List.getElem_take,
            Nat.min_eq_left (show l.1 + 1 ≤ us.length by omega)]
          congr 1; omega)
      (by simpa [List.getElem_drop] using (Finset.mem_sdiff.mp hfl).1)
    have := no_longer _ _ p3; have hj2 := j.2; have hl2 := l.2
    simp [List.length_take, List.length_drop] at this; omega
  let idx : Finset (Option (Option (Fin ds.length))) :=
    insert none (insert (some none) (J.image (some ∘ some)))
  let pick : Option (Option (Fin ds.length)) → U
    | none => w
    | some none => us[0]'(by omega)
    | some (some j) => us[j.1 + 1]'(by omega)
  have hsum := card_biUnion_disjoint_ge (I := idx) (B := B \ C) (fun o => T (pick o))
    (fun o _ => by
      rcases o with _ | (_ | j)
      exacts [hTsub w hwA, hTsub _ (husA _ (List.getElem_mem _)),
        hTsub _ (husA _ (List.getElem_mem _))])
    (fun o₁ h₁ o₂ h₂ hne => by
      have memJ : ∀ {j}, some (some j) ∈ idx → j ∈ J := fun h => by simpa [idx] using h
      rcases o₁ with _ | (_ | j₁) <;> rcases o₂ with _ | (_ | j₂)
      · exact (hne rfl).elim
      · exact hdisj_w0
      · exact hdj_wj j₂ (memJ h₂)
      · exact hdisj_w0.symm
      · exact (hne rfl).elim
      · exact hdj_0j j₂ (memJ h₂)
      · exact (hdj_wj j₁ (memJ h₁)).symm
      · exact (hdj_0j j₁ (memJ h₁)).symm
      · have hjne : j₁.1 ≠ j₂.1 := fun e => hne (by rw [Fin.ext e])
        rcases lt_or_gt_of_ne hjne with hlt | hgt
        · exact hdj_jl j₁ (memJ h₁) j₂ (memJ h₂) hlt
        · exact (hdj_jl j₂ (memJ h₂) j₁ (memJ h₁) hgt).symm)
  rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp),
    Finset.sum_image (fun _ _ _ _ e => by simpa using e)] at hsum
  have hJsum : s * t ≤ ∑ j ∈ J, (T (us[j.1 + 1]'(by omega))).card := by
    simpa [s] using Finset.sum_le_sum fun (j : Fin ds.length) _ =>
      hTcard _ (husA _ (List.getElem_mem _))
  have h0t : t ≤ (T (us[0]'(by omega))).card := hTcard _ (husA _ (List.getElem_mem _))
  dsimp only [pick, Function.comp_apply] at hsum
  have hst : 2 * s ≤ s * t := Nat.mul_comm s 2 ▸ Nat.mul_le_mul_left s ht2; omega

/-- Sharpness of the threshold `q ≥ m` in `halfDensity_incidence_hamiltonPath`: for every `m ≥ 4`,
at `q = m - 1` there is a family `S : Fin m → Finset (Fin (2 * (m - 1)))` of `(m - 1)`-element
subsets whose overlap graph is a complete graph, yet `(univ, S)` has no incidence Hamilton path.
-/
theorem halfDensity_incidence_hamiltonPath_sharp (m : ℕ) (hm : 4 ≤ m) :
    ∃ S : Fin m → Finset (Fin (2 * (m - 1))),
      (∀ u : Fin m, m - 1 ≤ (S u).card) ∧
        (∀ u w : Fin m, u ≠ w → (overlapGraph S).Adj u w) ∧
          ¬ HasIncidenceHamiltonPath Finset.univ S m := by
  let core : Finset (Fin (2 * (m - 1))) := Finset.univ.filter fun d => d.1 < m - 2
  have hcore : core.card = m - 2 :=
    (Finset.card_bij (fun (i : Fin (m - 2)) _ => (⟨i.1, by omega⟩ : Fin (2 * (m - 1))))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ e => Fin.ext (Fin.mk.inj e))
      (fun d hd => ⟨⟨d.1, (Finset.mem_filter.mp hd).2⟩, Finset.mem_univ _, rfl⟩)).symm.trans
      (Finset.card_fin _)
  let priv (u : Fin m) : Fin (2 * (m - 1)) := ⟨m - 2 + u.1, by omega⟩
  let S (u : Fin m) : Finset (Fin (2 * (m - 1))) := insert (priv u) core
  refine ⟨S, fun u => ?_, fun u w huw => ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem (by simp [core, priv]), hcore]; omega
  · refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨huw, .inl ⟨⟨0, by omega⟩, ?_⟩⟩
    exact Finset.mem_inter.mpr
      ⟨Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩),
       Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩)⟩
  · rintro ⟨u, d, _, _, hadj⟩
    have hsub : (Finset.univ : Finset (Fin (m - 1))).map d ⊆ core := fun x hx => by
      obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hx; have h1 := hadj ⟨j.1, by omega⟩ j (.inl rfl)
      have h2 := hadj ⟨j.1 + 1, by omega⟩ j (.inr rfl)
      have hne : u ⟨j.1, by omega⟩ ≠ u ⟨j.1 + 1, by omega⟩ :=
        u.injective.ne (fun e => by have hfe := Fin.mk.inj e; omega)
      rcases Finset.mem_insert.mp h1 with e1 | hc
      · rcases Finset.mem_insert.mp h2 with e2 | hc
        · exfalso; apply hne; apply Fin.ext
          have := congrArg Fin.val (e1.symm.trans e2); dsimp [priv] at this; omega
        · exact hc
      · exact hc
    have hle := Finset.card_le_card hsub; rw [Finset.card_map, Finset.card_fin, hcore] at hle; omega

private lemma halfDensity_disconnected_split {U D : Type*} [DecidableEq U] [DecidableEq D]
    {A : Finset U} {B : Finset D} {S : U → Finset D} {q : ℕ}
    (hB : B.card ≤ 2 * q) (hsub : ∀ u ∈ A, S u ⊆ B) (hdeg : ∀ u ∈ A, q ≤ (S u).card)
    (hdisc : ¬ ∀ u ∈ A, ∀ w ∈ A,
      Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ (overlapGraph S).Adj x y) u w) :
    ∃ (A₁ A₂ : Finset U) (B₁ B₂ : Finset D),
      A₁.Nonempty ∧ A₂.Nonempty ∧ Disjoint A₁ A₂ ∧ A₁ ∪ A₂ = A ∧
        Disjoint B₁ B₂ ∧ B₁ ∪ B₂ = B ∧ B₁.card = q ∧ B₂.card = q ∧
          (∀ u ∈ A₁, S u = B₁) ∧ ∀ u ∈ A₂, S u = B₂ := by
  push Not at hdisc; obtain ⟨u₁, hu₁, u₂, hu₂, hnr⟩ := hdisc
  let R (x y : U) : Prop := x ∈ A ∧ y ∈ A ∧ (overlapGraph S).Adj x y
  have hsym : ∀ {x y}, R x y → R y x := fun h => ⟨h.2.1, h.1, (overlapGraph S).adj_symm h.2.2⟩
  classical
  let A₁ : Finset U := A.filter fun x => Relation.ReflTransGen R u₁ x
  let A₂ : Finset U := A.filter fun x => ¬ Relation.ReflTransGen R u₁ x
  have hu₁1 : u₁ ∈ A₁ := Finset.mem_filter.mpr ⟨hu₁, .refl⟩
  have hu₂2 : u₂ ∈ A₂ := Finset.mem_filter.mpr ⟨hu₂, hnr⟩
  have hdjS : ∀ x ∈ A₁, ∀ y ∈ A₂, Disjoint (S x) (S y) := fun x hx y hy => by
    rw [Finset.disjoint_left]; intro d hdx hdy
    have hxy : x ≠ y := fun e => (Finset.mem_filter.mp hy).2 (e ▸ (Finset.mem_filter.mp hx).2)
    have hadj : (overlapGraph S).Adj x y :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hxy, .inl ⟨d, Finset.mem_inter.mpr ⟨hdx, hdy⟩⟩⟩
    exact (Finset.mem_filter.mp hy).2 ((Finset.mem_filter.mp hx).2.tail
      ⟨(Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hy).1, hadj⟩)
  set B₁ := S u₁; set B₂ := S u₂
  have hdjB : Disjoint B₁ B₂ := hdjS u₁ hu₁1 u₂ hu₂2
  have hsubB : B₁ ∪ B₂ ⊆ B := Finset.union_subset (hsub u₁ hu₁) (hsub u₂ hu₂)
  have hcle := (Finset.card_le_card hsubB).trans hB; rw [Finset.card_union_of_disjoint hdjB] at hcle
  have hc1 : q ≤ B₁.card := hdeg u₁ hu₁; have hc2 : q ≤ B₂.card := hdeg u₂ hu₂
  have hB1c : B₁.card = q := by omega
  have hB2c : B₂.card = q := by omega
  have hBeq : B₁ ∪ B₂ = B := Finset.eq_of_subset_of_card_le hsubB
    (by rw [Finset.card_union_of_disjoint hdjB]; omega)
  have heq1 : ∀ x ∈ A₁, S x = B₁ := fun x hx => by
    have hsub1 : S x ⊆ B₁ := fun d hd =>
      (Finset.mem_union.mp (hBeq ▸ hsub x (Finset.mem_filter.mp hx).1 hd)).resolve_right
        fun h2 => Finset.disjoint_left.mp (hdjS x hx u₂ hu₂2) hd h2
    exact Finset.eq_of_subset_of_card_le hsub1
      (by have := hdeg x (Finset.mem_filter.mp hx).1; omega)
  have heq2 : ∀ y ∈ A₂, S y = B₂ := fun y hy => by
    have hsub2 : S y ⊆ B₂ := fun d hd =>
      (Finset.mem_union.mp (hBeq ▸ hsub y (Finset.mem_filter.mp hy).1 hd)).resolve_left
        fun h1 => Finset.disjoint_left.mp (hdjS u₁ hu₁1 y hy) h1 hd
    exact Finset.eq_of_subset_of_card_le hsub2
      (by have := hdeg y (Finset.mem_filter.mp hy).1; omega)
  exact ⟨A₁, A₂, B₁, B₂, ⟨u₁, hu₁1⟩, ⟨u₂, hu₂2⟩,
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2 h1,
    Finset.filter_union_filter_not_eq _ A, hdjB, hBeq, hB1c, hB2c, heq1, heq2⟩

private def IsIncCycle {U D : Type*} [DecidableEq D] (Y : Finset U) (S : U → Finset D)
    (zs : List U) (cs : List D) : Prop :=
  3 ≤ zs.length ∧ ∃ (_ : cs.length = zs.length), zs.Nodup ∧ cs.Nodup ∧ (∀ z ∈ zs, z ∈ Y) ∧
    ∀ (i : ℕ) (hi : i < zs.length),
      cs[i]'(by omega) ∈ S (zs[i]'hi) ∧
        cs[i]'(by omega) ∈ S (zs[(i + 1) % zs.length]'(Nat.mod_lt _ (by omega)))

private lemma isIncCycle_of_path_close {U D : Type*} [DecidableEq D] {Y : Finset U}
    {S : U → Finset D} {zs : List U} {ds : List D} (e : D)
    (hp : IsIncPath Y S zs ds) (h3 : 3 ≤ zs.length) (hen : e ∉ ds)
    (hel : e ∈ S (zs[zs.length - 1]'(by omega))) (her : e ∈ S (zs[0]'(by omega))) :
    IsIncCycle Y S zs (ds ++ [e]) := by
  rcases hp with ⟨_, hdl, hnz, hnd, hsub, hadj⟩
  refine ⟨h3, by simp; omega, hnz,
    List.nodup_append.mpr ⟨hnd, List.nodup_singleton e, fun x hx y hy eq =>
      hen (List.mem_singleton.mp hy ▸ eq ▸ hx)⟩, hsub, fun i hi => ?_⟩
  by_cases hlt : i < ds.length
  · rw [List.getElem_append_left hlt]
    have hmod : (i + 1) % zs.length = i + 1 := Nat.mod_eq_of_lt (by omega)
    simpa only [hmod] using hadj i hlt
  · have hei : i = ds.length := by omega
    subst hei; have hmod : (ds.length + 1) % zs.length = 0 := by rw [hdl, Nat.mod_self]
    simp only [List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero, hmod]
    have el' : zs[ds.length]'(by omega) = zs[zs.length - 1]'(by omega) := by congr 1; omega
    rw [el']; exact ⟨hel, her⟩

private lemma isIncCycle_rotate {U D : Type*} [DecidableEq D] {Y : Finset U}
    {S : U → Finset D} {zs : List U} {cs : List D} (hc : IsIncCycle Y S zs cs)
    {y₀ : U} (hy₀ : y₀ ∈ zs) :
    ∃ zs' cs', IsIncCycle Y S zs' cs' ∧ zs'.length = zs.length ∧
      (∀ p : 0 < zs'.length, zs'[0]'p = y₀) := by
  rcases hc with ⟨h3, hcl, hnz, hnc, hsub, hadj⟩
  set p := zs.length; obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy₀
  let zs' : List U := (List.range p).map fun i => zs[(k + i) % p]'(Nat.mod_lt _ (by omega))
  let cs' : List D := (List.range p).map fun i => cs[(k + i) % p]'(by
    rw [hcl]; exact Nat.mod_lt _ (by omega))
  have mod_inj : ∀ {i j}, i < p → j < p → (k + i) % p = (k + j) % p → i = j :=
    fun {i j} hi hj e => by
    by_cases hle : i ≤ j
    · have hd : p ∣ (k + j) - (k + i) := (Nat.modEq_iff_dvd' (by omega)).mp e
      rw [show (k + j) - (k + i) = j - i by omega] at hd
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
    · have hd : p ∣ (k + i) - (k + j) := (Nat.modEq_iff_dvd' (by omega)).mp e.symm
      rw [show (k + i) - (k + j) = i - j by omega] at hd
      have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
  have hnz' : zs'.Nodup := List.nodup_iff_injective_getElem.mpr fun i j e => by
    simp only [zs', List.getElem_map, List.getElem_range] at e
    have hi : i.1 < p := by simpa [zs'] using i.2
    have hj : j.1 < p := by simpa [zs'] using j.2
    exact Fin.ext (mod_inj hi hj (hnz.getElem_inj_iff.mp e))
  have hnc' : cs'.Nodup := List.nodup_iff_injective_getElem.mpr fun i j e => by
    simp only [cs', List.getElem_map, List.getElem_range] at e
    have hi : i.1 < p := by simpa [cs'] using i.2
    have hj : j.1 < p := by simpa [cs'] using j.2
    exact Fin.ext (mod_inj hi hj (hnc.getElem_inj_iff.mp e))
  refine ⟨zs', cs', ⟨by simp [zs']; omega, by simp [zs', cs'], hnz', hnc',
    fun z hz => by
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz; exact hsub _ (List.getElem_mem _),
    fun i hi => ?_⟩, by simp [zs'], fun _ => by
      simp only [zs', List.getElem_map, List.getElem_range, Nat.add_zero]
      congr 1; exact Nat.mod_eq_of_lt hk⟩
  have hip : i < p := by simpa [zs'] using hi
  obtain ⟨ga, gb⟩ := hadj ((k + i) % p) (Nat.mod_lt _ (by omega))
  have hstep : ((k + i) % p + 1) % p = (k + (i + 1) % p) % p := by
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  exact ⟨by simpa [zs', cs'] using ga,
    by simp only [zs', cs', List.length_map, List.length_range, List.getElem_map,
         List.getElem_range, ← hstep]; exact gb⟩

private def cycDist (p a b : ℕ) : ℕ := (b + p - a) % p

private lemma cycDist_lt {p a b : ℕ} (hp : 0 < p) : cycDist p a b < p :=
  Nat.mod_lt _ hp

private lemma add_cycDist_mod {p a b : ℕ} (ha : a < p) (hb : b < p) :
    (a + cycDist p a b) % p = b := by
  dsimp [cycDist]
  rw [Nat.add_mod_mod, show a + (b + p - a) = b + 1 * p by omega,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

private lemma cyc_shift_inj {p a i j : ℕ} (hi : i < p) (hj : j < p)
    (e : (a + i) % p = (a + j) % p) : i = j := by
  by_cases hle : i ≤ j
  · have hd : p ∣ (a + j) - (a + i) := (Nat.modEq_iff_dvd' (by omega)).mp e
    rw [show (a + j) - (a + i) = j - i by omega] at hd
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega
  · have hd : p ∣ (a + i) - (a + j) := (Nat.modEq_iff_dvd' (by omega)).mp e.symm
    rw [show (a + i) - (a + j) = i - j by omega] at hd
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega); omega

private lemma cycDist_step {p a t : ℕ} (ha : a < p) (ht : t < p) :
    cycDist p a ((a + t) % p) = t :=
  cyc_shift_inj (cycDist_lt (Nat.lt_of_le_of_lt (Nat.zero_le a) ha)) ht
    (add_cycDist_mod ha (Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a) ha)))

private lemma isIncCycle_arc {U D : Type*} [DecidableEq D] {Y : Finset U} {S : U → Finset D}
    {zs : List U} {cs : List D} (hc : IsIncCycle Y S zs cs) {a b : ℕ}
    (ha : a < zs.length) (hb : b < zs.length) :
    ∃ (vs : List U) (es : List D),
      IsIncPath Y S vs es ∧
      vs.length = cycDist zs.length a b + 1 ∧
      (∀ q : 0 < vs.length,
        vs[0]'q = zs[a]'ha ∧ vs[vs.length - 1]'(Nat.sub_lt q Nat.one_pos) = zs[b]'hb) ∧
      (∀ u, u ∈ vs ↔
        ∃ (i : ℕ) (hi : i < zs.length), cycDist zs.length a i ≤ cycDist zs.length a b ∧
          zs[i]'hi = u) ∧
      (∀ c, c ∈ es ↔
        ∃ (i : ℕ) (hi : i < zs.length), cycDist zs.length a i < cycDist zs.length a b ∧
          cs[i]'(hc.2.choose ▸ hi) = c) := by
  rcases hc with ⟨h3, hcl, hnz, hnc, hsub, hadj⟩
  set p := zs.length; have hp0 : 0 < p := by omega
  set d := cycDist p a b; have hdp : d < p := cycDist_lt hp0
  let vs : List U := (List.range (d + 1)).map fun t => zs[(a + t) % p]'(Nat.mod_lt _ hp0)
  let es : List D := (List.range d).map fun t => cs[(a + t) % p]'(hcl.symm ▸ Nat.mod_lt _ hp0)
  have hnv : vs.Nodup := List.nodup_iff_injective_getElem.mpr fun i j e => by
    have hi : i.1 < d + 1 := by simpa [vs] using i.2
    have hj : j.1 < d + 1 := by simpa [vs] using j.2
    simp only [vs, List.getElem_map, List.getElem_range] at e
    exact Fin.ext (cyc_shift_inj (by omega) (by omega) (hnz.getElem_inj_iff.mp e))
  have hne : es.Nodup := List.nodup_iff_injective_getElem.mpr fun i j e => by
    have hi : i.1 < d := by simpa [es] using i.2
    have hj : j.1 < d := by simpa [es] using j.2
    simp only [es, List.getElem_map, List.getElem_range] at e
    exact Fin.ext (cyc_shift_inj (by omega) (by omega) (hnc.getElem_inj_iff.mp e))
  refine ⟨vs, es, ⟨by simp [vs], by simp [vs, es], hnv, hne,
    fun u hu => by obtain ⟨t, _, rfl⟩ := List.mem_map.mp hu; exact hsub _ (List.getElem_mem _),
    fun t ht => ?_⟩, by simp [vs], fun _ => ?_, fun u => ?_, fun c => ?_⟩
  · have htd : t < d := by simpa [es] using ht
    obtain ⟨ga, gb⟩ := hadj ((a + t) % p) (Nat.mod_lt _ hp0)
    have hst : ((a + t) % p + 1) % p = (a + (t + 1)) % p := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
    simpa only [vs, es, List.getElem_map, List.getElem_range, ← hst] using And.intro ga gb
  · refine ⟨by simp only [vs, List.getElem_map, List.getElem_range, Nat.add_zero]
               congr 1; exact Nat.mod_eq_of_lt ha,
      by simp only [vs, List.length_map, List.length_range, Nat.add_sub_cancel,
           List.getElem_map, List.getElem_range]; congr 1; exact add_cycDist_mod ha hb⟩
  · simp only [vs, List.mem_map, List.mem_range]
    refine ⟨fun ⟨t, ht, e⟩ => ⟨(a + t) % p, Nat.mod_lt _ hp0,
        by rw [cycDist_step ha (by omega)]; omega, e⟩,
      fun ⟨i, hi, hle, e⟩ => ⟨cycDist p a i, Nat.lt_succ_of_le hle,
        by simpa [add_cycDist_mod ha hi] using e⟩⟩
  · simp only [es, List.mem_map, List.mem_range]
    refine ⟨fun ⟨t, ht, e⟩ => ⟨(a + t) % p, Nat.mod_lt _ hp0,
        by rw [cycDist_step ha (by omega)]; exact ht, e⟩,
      fun ⟨i, hi, hlt, e⟩ => ⟨cycDist p a i, hlt, by simpa [add_cycDist_mod ha hi] using e⟩⟩

private lemma cycDist_self {p a : ℕ} (ha : a < p) : cycDist p a a = 0 := by
  simp [cycDist, show a + p - a = p by omega]

private lemma cycDist_pred {p a : ℕ} (ha : a < p) : cycDist p ((a + 1) % p) a = p - 1 := by
  have hp0 : 0 < p := by omega
  by_cases h : a + 1 < p
  · simp only [cycDist, Nat.mod_eq_of_lt h, show a + p - (a + 1) = p - 1 by omega,
      Nat.mod_eq_of_lt (by omega : p - 1 < p)]
  · have : a + 1 = p := by omega
    simp only [cycDist, this, Nat.mod_self, Nat.sub_zero,
      show a + p = (p - 1) + 1 * p by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega : p - 1 < p)]

private lemma cycDist_succ_left {p a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    cycDist p ((a + 1) % p) b + 1 = cycDist p a b := by
  have hp0 : 0 < p := by omega
  have hd : 1 ≤ cycDist p a b ∧ cycDist p a b < p := by
    refine ⟨?_, cycDist_lt hp0⟩
    by_contra h0; have e0 : cycDist p a b = 0 := by omega
    have := add_cycDist_mod ha hb; rw [e0, Nat.add_zero, Nat.mod_eq_of_lt ha] at this
    exact hab this
  have h1 : ((a + 1) % p + (cycDist p a b - 1)) % p = b := by
    rw [Nat.mod_add_mod, show a + 1 + (cycDist p a b - 1) = a + cycDist p a b by omega,
      add_cycDist_mod ha hb]
  have h2 := cycDist_step (Nat.mod_lt (a + 1) hp0) (show cycDist p a b - 1 < p by omega)
  rw [h1] at h2; omega

private lemma cycDist_add_comp {p a b : ℕ} (ha : a < p) (hb : b < p) (hab : a ≠ b) :
    cycDist p a b + cycDist p b a = p := by
  dsimp [cycDist]
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · have e1 : (b + p - a) % p = b - a := by
      rw [show b + p - a = (b - a) + 1 * p by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    have e2 : (a + p - b) % p = a + p - b := Nat.mod_eq_of_lt (by omega); omega
  · have e1 : (b + p - a) % p = b + p - a := Nat.mod_eq_of_lt (by omega)
    have e2 : (a + p - b) % p = a - b := by
      rw [show a + p - b = (a - b) + 1 * p by omega, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt (by omega)]
    omega

private lemma cycDist_disj {p a b i : ℕ} (ha : a < p) (hb : b < p) (hi : i < p)
    (h1 : cycDist p a i ≤ cycDist p a b) :
    cycDist p a b < p - 1 → ¬ cycDist p ((b + 1) % p) i < p - 1 - cycDist p a b := by
  intro hlt h2; have hp0 : 0 < p := by omega
  set d := cycDist p a b; set s := cycDist p ((b + 1) % p) i
  have heq : (a + (d + 1 + s)) % p = i := by
    have := add_cycDist_mod (Nat.mod_lt (b + 1) hp0) hi
    change ((b + 1) % p + s) % p = i at this
    rw [Nat.mod_add_mod, ← add_cycDist_mod ha hb, Nat.add_assoc, Nat.mod_add_mod] at this
    convert this using 2; omega
  have hci := cycDist_step ha (show d + 1 + s < p by omega)
  rw [heq] at hci; omega

private lemma incCycle_splice_adj {U D : Type*} [DecidableEq D] {Y : Finset U} {S : U → Finset D}
    {zs : List U} {cs : List D} (hc : IsIncCycle Y S zs cs) {x : U} (hxY : x ∈ Y) (hxn : x ∉ zs)
    {j : ℕ} (hj : j < zs.length) {e₁ e₂ : D} (hne : e₁ ≠ e₂)
    (he₁ : ∀ (i : ℕ) (hi : i < zs.length), i ≠ j → cs[i]'(hc.2.choose ▸ hi) ≠ e₁)
    (he₂ : ∀ (i : ℕ) (hi : i < zs.length), i ≠ j → cs[i]'(hc.2.choose ▸ hi) ≠ e₂)
    (h1z : e₁ ∈ S (zs[j]'hj)) (h1x : e₁ ∈ S x)
    (h2x : e₂ ∈ S x)
    (h2z : e₂ ∈ S (zs[(j + 1) % zs.length]'(Nat.mod_lt _ (by have := hc.1; omega)))) :
    ∃ zs' cs', IsIncCycle Y S zs' cs' ∧ zs'.length = zs.length + 1 := by
  have hp3 := hc.1; set p := zs.length
  have hjp : (j + 1) % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨vs, _, parc, hlen, hends, hmemV, hmemE⟩ := isIncCycle_arc hc hjp hj
  have hd : cycDist p ((j + 1) % p) j = p - 1 := cycDist_pred hj
  have hlen' : _ = p := (hlen.trans (congrArg (· + 1) hd)).trans (by omega)
  have hij_ne : ∀ i < p, cycDist p ((j + 1) % p) i < p - 1 → i ≠ j := fun i _ hlt e => by
    subst e; omega
  have px : IsIncPath Y S [x] [] :=
    ⟨by simp, by simp, List.nodup_singleton x, List.nodup_nil, by simp [hxY],
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have pfull := isIncPath_glue e₂ px parc
    (fun _ hu hv => hxn ((List.mem_singleton.mp hu) ▸
      let ⟨_, _, _, ez⟩ := (hmemV _).mp hv; ez ▸ List.getElem_mem _))
    (by simp) (by simp)
    (fun g => let ⟨i, hi, hlt, ec⟩ := (hmemE _).mp g; he₂ i hi (hij_ne i hi (hd ▸ hlt)) ec)
    (by simpa using h2x) (by rw [(hends (by omega)).1]; exact h2z)
  refine ⟨_, _, isIncCycle_of_path_close e₁ pfull (by simp [hlen']; omega)
    (fun g => (List.mem_cons.mp g).elim hne fun g' =>
      let ⟨i, hi, hlt, ec⟩ := (hmemE _).mp g'; he₁ i hi (hij_ne i hi (hd ▸ hlt)) ec)
    (by dsimp only [List.cons_append, List.nil_append]
        rw [getCons x vs _ (vs.length - 1) _ (by rw [List.length_cons, hlen']; omega)]
        exact (hends (by omega)).2 ▸ h1z)
    (by simpa using h1x), by simp only [List.length_append, List.length_singleton, hlen']; omega⟩

private lemma incCycle_crossover {U D : Type*} [DecidableEq D] {Y : Finset U} {S : U → Finset D}
    {zs : List U} {cs : List D} (hc : IsIncCycle Y S zs cs) {x : U} (hxY : x ∈ Y) (hxn : x ∉ zs)
    {k j : ℕ} (hk : k < zs.length) (hj : j < zs.length) (hkj : k ≠ j)
    {e₁ e₂ e₃ : D} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (he₁ : ∀ (i : ℕ) (hi : i < zs.length), i ≠ k → i ≠ j → cs[i]'(hc.2.choose ▸ hi) ≠ e₁)
    (he₂ : ∀ (i : ℕ) (hi : i < zs.length), i ≠ k → i ≠ j → cs[i]'(hc.2.choose ▸ hi) ≠ e₂)
    (he₃ : ∀ (i : ℕ) (hi : i < zs.length), i ≠ k → i ≠ j → cs[i]'(hc.2.choose ▸ hi) ≠ e₃)
    (h1z : e₁ ∈ S (zs[k]'hk)) (h1x : e₁ ∈ S x)
    (h2x : e₂ ∈ S x) (h2z : e₂ ∈ S (zs[j]'hj))
    (h3k : e₃ ∈ S (zs[(k + 1) % zs.length]'(Nat.mod_lt _ (by have := hc.1; omega))))
    (h3j : e₃ ∈ S (zs[(j + 1) % zs.length]'(Nat.mod_lt _ (by have := hc.1; omega)))) :
    ∃ zs' cs', IsIncCycle Y S zs' cs' ∧ zs'.length = zs.length + 1 := by
  have hp3 := hc.1; set p := zs.length with hp_def
  change k < p at hk; change j < p at hj
  have hkp : (k + 1) % p < p := Nat.mod_lt _ (by omega)
  have hjp : (j + 1) % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨vsA, esA, pA, hlA, heA, hvA, hdA⟩ := isIncCycle_arc hc hkp hj
  obtain ⟨vsB, esB, pB, hlB, heB, hvB, hdB⟩ := isIncCycle_arc hc hjp hk
  simp only [← hp_def] at hlA heA hvA hdA hlB heB hvB hdB
  have hsum : cycDist p ((k + 1) % p) j + cycDist p ((j + 1) % p) k + 2 = p := by
    have s1 := cycDist_succ_left hk hj hkj; have s2 := cycDist_succ_left hj hk hkj.symm
    have s3 := cycDist_add_comp hk hj hkj; omega
  have not_kj_A : ∀ i < p, cycDist p ((k + 1) % p) i < cycDist p ((k + 1) % p) j →
      i ≠ k ∧ i ≠ j := fun i _ hlt =>
    ⟨fun e => by subst e; have := cycDist_pred hk; omega, fun e => by subst e; omega⟩
  have not_kj_B : ∀ i < p, cycDist p ((j + 1) % p) i < cycDist p ((j + 1) % p) k →
      i ≠ k ∧ i ≠ j := fun i _ hlt =>
    ⟨fun e => by subst e; omega, fun e => by subst e; have := cycDist_pred hj; omega⟩
  have djV : ∀ u ∈ vsA, u ∉ vsB := fun u h1 h2 => by
    obtain ⟨i₁, hi₁, hle₁, e₁'⟩ := (hvA u).mp h1; obtain ⟨i₂, hi₂, hle₂, e₂'⟩ := (hvB u).mp h2
    obtain rfl : i₁ = i₂ := hc.2.choose_spec.1.getElem_inj_iff.mp (e₁'.trans e₂'.symm)
    exact cycDist_disj hkp hj hi₁ hle₁ (by omega) (lt_of_le_of_lt hle₂ (by omega))
  have djE : ∀ c ∈ esA, c ∉ esB := fun c h1 h2 => by
    obtain ⟨i₁, hi₁, hlt₁, e₁'⟩ := (hdA c).mp h1; obtain ⟨i₂, hi₂, hlt₂, e₂'⟩ := (hdB c).mp h2
    obtain rfl : i₁ = i₂ := hc.2.choose_spec.2.1.getElem_inj_iff.mp (e₁'.trans e₂'.symm)
    exact cycDist_disj hkp hj hi₁ hlt₁.le (by omega) (lt_of_lt_of_le hlt₂ (by omega))
  have px : IsIncPath Y S [x] [] :=
    ⟨by simp, by simp, List.nodup_singleton x, List.nodup_nil, by simp [hxY],
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  have p1 := isIncPath_glue e₂ px (isIncPath_reverse pA)
    (fun _ hu hv => hxn ((List.mem_singleton.mp hu) ▸
      let ⟨_, _, _, ez⟩ := (hvA _).mp (List.mem_reverse.mp hv); ez ▸ List.getElem_mem _))
    (by simp) (by simp)
    (fun g => let ⟨i, hi, hlt, ec⟩ := (hdA _).mp (List.mem_reverse.mp g)
      he₂ i hi (not_kj_A i hi hlt).1 (not_kj_A i hi hlt).2 ec)
    (by simpa using h2x)
    (by rw [List.getElem_reverse]; simpa using (heA (by omega)).2.symm ▸ h2z)
  have p2 := isIncPath_glue e₃ p1 pB
    (fun u hu hv => (List.mem_cons.mp hu).elim
      (fun e => hxn (e ▸ let ⟨_, _, _, ez⟩ := (hvB _).mp hv; ez ▸ List.getElem_mem _))
      fun g => djV u (List.mem_reverse.mp g) hv)
    (fun c h1 h2 => (List.mem_cons.mp h1).elim
      (fun e => let ⟨i, hi, hlt, ec⟩ := (hdB _).mp h2
        he₂ i hi (not_kj_B i hi hlt).1 (not_kj_B i hi hlt).2 (ec.trans e))
      fun g => djE c (List.mem_reverse.mp g) h2)
    (fun g => (List.mem_cons.mp g).elim h23.symm fun g' =>
      let ⟨i, hi, hlt, ec⟩ := (hdA _).mp (List.mem_reverse.mp g')
      he₃ i hi (not_kj_A i hi hlt).1 (not_kj_A i hi hlt).2 ec)
    (fun g => let ⟨i, hi, hlt, ec⟩ := (hdB _).mp g
      he₃ i hi (not_kj_B i hi hlt).1 (not_kj_B i hi hlt).2 ec)
    (by convert h3k using 2
        have hposA : 0 < cycDist p ((k + 1) % p) j + 1 := Nat.succ_pos _
        dsimp only [List.cons_append, List.nil_append]
        refine (getCons x _ _ (cycDist p ((k + 1) % p) j) _ (by simp [hlA])).trans ?_
        rw [List.getElem_reverse]
        convert (heA (by rw [hlA]; exact hposA)).1 using 2; rw [hlA]; omega)
    (by rw [(heB (by omega)).1]; exact h3j)
  refine ⟨_, _, isIncCycle_of_path_close e₁ p2 (by simp [hlA, hlB]; omega)
    (fun g => by
      rcases List.mem_append.mp g with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | hA'
        · exact h12 rfl
        · obtain ⟨i, hi, hlt, ec⟩ := (hdA _).mp (List.mem_reverse.mp hA')
          exact he₁ i hi (not_kj_A i hi hlt).1 (not_kj_A i hi hlt).2 ec
      · rcases List.mem_cons.mp h2 with rfl | hB'
        · exact h13 rfl
        · obtain ⟨i, hi, hlt, ec⟩ := (hdB _).mp hB'
          exact he₁ i hi (not_kj_B i hi hlt).1 (not_kj_B i hi hlt).2 ec)
    (by convert h1z using 2
        rw [List.getElem_append_right (by simp [hlA, hlB])]
        convert (heB (by rw [hlB]; omega)).2 using 2; simp [hlA, hlB]; omega)
    (by convert h1x using 2; simp), by simp [hlA, hlB]; omega⟩

private lemma mod_chain {p a d r s : ℕ} (h : (a + d) % p = r) :
    (a + (d + 1 + s)) % p = ((r + 1) % p + s) % p := by
  rw [Nat.mod_add_mod, ← h, Nat.add_assoc ((a + d) % p) 1 s, Nat.mod_add_mod]
  exact congrArg (· % p) (by omega)

private lemma incCycle_free_shift {U D : Type*} [DecidableEq D] {Y : Finset U} {S : U → Finset D}
    {zs : List U} {cs : List D} (hc : IsIncCycle Y S zs cs) {x : U} (hxY : x ∈ Y) (hxn : x ∉ zs)
    {j₁ j₂ k : ℕ} (hj₁ : j₁ < zs.length) (hj₂ : j₂ < zs.length) (hk : k < zs.length)
    (hj12 : j₁ ≠ j₂)
    (hk1 : k ≠ (j₁ + 1) % zs.length) (hk2 : k ≠ (j₂ + 1) % zs.length)
    (hc1x : cs[j₁]'(hc.2.choose ▸ hj₁) ∈ S x) (hc2x : cs[j₂]'(hc.2.choose ▸ hj₂) ∈ S x)
    (hall : ∀ (i : ℕ) (hi : i < zs.length), cs[i]'(hc.2.choose ▸ hi) ∈
      S (zs[(j₁ + 1) % zs.length]'(Nat.mod_lt _ (by have := hc.1; omega))))
    {g : D} (hgn : g ∉ cs)
    (hgk : g ∈ S (zs[k]'hk))
    (hgj2 : g ∈ S (zs[(j₂ + 1) % zs.length]'(Nat.mod_lt _ (by have := hc.1; omega)))) :
    ∃ zs' cs', IsIncCycle Y S zs' cs' ∧ zs'.length = zs.length + 1 := by
  rcases hc with ⟨hp3, hcl, hnz, hnc, hsub, hadj⟩
  set p := zs.length with hp_def
  change j₁ < p at hj₁; change j₂ < p at hj₂; change k < p at hk
  have hp0 : 0 < p := by omega
  set j₁p := (j₁ + 1) % p with hj₁p_def; set j₂p := (j₂ + 1) % p with hj₂p_def
  have hj₁p : j₁p < p := Nat.mod_lt _ hp0; have hj₂p : j₂p < p := Nat.mod_lt _ hp0
  have c_ne : ∀ {a b} (ha : a < p) (hb : b < p), a ≠ b →
      cs[a]'(hcl ▸ ha) ≠ cs[b]'(hcl ▸ hb) := fun _ _ ne e => ne (hnc.getElem_inj_iff.mp e)
  have hc_full : IsIncCycle Y S zs cs := ⟨hp3, hcl, hnz, hnc, hsub, hadj⟩
  have d_part : cycDist p j₁p j₂ + cycDist p j₂p j₁ + 2 = p := by
    have s1 : cycDist p j₁p j₂ + 1 = cycDist p j₁ j₂ := cycDist_succ_left hj₁ hj₂ hj12
    have s2 : cycDist p j₂p j₁ + 1 = cycDist p j₂ j₁ := cycDist_succ_left hj₂ hj₁ hj12.symm
    have s3 := cycDist_add_comp hj₁ hj₂ hj12; omega
  have px : IsIncPath Y S [x] [] :=
    ⟨by simp, by simp, List.nodup_singleton x, List.nodup_nil, by simp [hxY],
      fun _ h => (Nat.not_lt_zero _ h).elim⟩
  by_cases harc : cycDist p j₁p k ≤ cycDist p j₁p j₂
  · set d1 := cycDist p j₂p j₁
    set d3 := cycDist p j₁p k
    have hd3_pos : 1 ≤ d3 := by
      by_contra h0; have e0 : d3 = 0 := by omega
      have := add_cycDist_mod hj₁p hk
      change (j₁p + d3) % p = k at this
      rw [e0, Nat.add_zero, Nat.mod_eq_of_lt (Nat.mod_lt _ hp0)] at this; exact hk1 this.symm
    obtain ⟨_, _, p1, l1, e1, v1, ed1⟩ := isIncCycle_arc hc_full hj₂p hj₁
    obtain ⟨_, _, p3, l3, e3, v3, ed3⟩ := isIncCycle_arc hc_full hj₁p hk
    set dA := cycDist p j₁p j₂ with hdA_def; have hd3_def : d3 = cycDist p j₁p k := rfl
    simp only [← hp_def] at l1 e1 v1 ed1 l3 e3 v3 ed3
    simp only [show cycDist p j₂p j₁ = d1 from rfl] at l1 v1 ed1; simp only [← hd3_def] at l3 v3 ed3
    have hd_part : dA + d1 + 2 = p := d_part
    have coord_j1 : cycDist p j₁p j₁ = p - 1 := cycDist_pred hj₁
    have coord_1 : ∀ i < p, cycDist p j₂p i ≤ d1 → dA + 1 ≤ cycDist p j₁p i := fun i hi hle => by
      have heq : (j₁p + (dA + 1 + cycDist p j₂p i)) % p = i := by
        have := add_cycDist_mod hj₂p hi
        change (j₂p + cycDist p j₂p i) % p = i at this
        exact (mod_chain (hdA_def ▸ add_cycDist_mod hj₁p hj₂)).trans (hj₂p_def ▸ this)
      have hci := cycDist_step hj₁p
        (show dA + 1 + cycDist p j₂p i < p by omega)
      rw [heq] at hci; omega
    have coord_1_lt : ∀ i < p, cycDist p j₂p i < d1 →
        dA + 1 ≤ cycDist p j₁p i ∧ cycDist p j₁p i < p - 1 := fun i hi hlt => by
      refine ⟨coord_1 i hi (by omega), ?_⟩
      by_contra hge
      have : cycDist p j₁p i = p - 1 := by
        have := cycDist_lt (p := p) (a := j₁p) (b := i) hp0; omega
      have ei : i = j₁ := by
        rw [← add_cycDist_mod hj₁p hi, this,
          ← coord_j1, add_cycDist_mod hj₁p hj₁]
      subst ei; omega
    have q1 := isIncPath_glue (cs[j₁]'(hcl ▸ hj₁)) p1 px
      (fun u hu hv => hxn ((List.mem_singleton.mp hv) ▸
        let ⟨_, _, _, ez⟩ := (v1 u).mp hu; ez ▸ List.getElem_mem _))
      (by simp)
      (fun m => let ⟨i, hi, hlt, ec⟩ := (ed1 _).mp m
        c_ne hi hj₁ (by have := (coord_1_lt i hi hlt).2; intro e; subst e; omega) ec)
      (by simp)
      (by rw [(e1 (by omega)).2]; exact (hadj j₁ hj₁).1)
      (by simpa using hc1x)
    by_cases hkj2 : k = j₂
    · subst hkj2
      have hd3A : d3 = dA := rfl
      have q2 := isIncPath_glue (cs[k]'(hcl ▸ hk)) q1 p3
        (fun u hu hv => by
          obtain ⟨i₂, hi₂, hle₂, ez₂⟩ := (v3 u).mp hv; rcases List.mem_append.mp hu with h1 | hx'
          · obtain ⟨i₁, hi₁, hle₁, ez₁⟩ := (v1 u).mp h1
            obtain rfl := hnz.getElem_inj_iff.mp (ez₁.trans ez₂.symm)
            have := coord_1 i₁ hi₁ hle₁; omega
          · exact hxn ((List.mem_singleton.mp hx') ▸ ez₂ ▸ List.getElem_mem _))
        (fun c m1 m3 => by
          obtain ⟨i₂, hi₂, hlt₂, ec₂⟩ := (ed3 c).mp m3; rcases List.mem_append.mp m1 with h1 | hc1
          · obtain ⟨i₁, hi₁, hlt₁, ec₁⟩ := (ed1 c).mp h1
            obtain rfl := hnc.getElem_inj_iff.mp (ec₁.trans ec₂.symm)
            have := (coord_1_lt i₁ hi₁ hlt₁).1; omega
          · obtain rfl := List.mem_singleton.mp hc1
            obtain rfl := hnc.getElem_inj_iff.mp ec₂; omega)
        (fun m1 => (List.mem_append.mp m1).elim
          (fun h1 => let ⟨i, hi, hlt, ec⟩ := (ed1 _).mp h1
            c_ne hi hk (fun e => by subst e; have := (coord_1_lt i hi hlt).1; omega) ec)
          fun hc1 => c_ne hk hj₁ hj12.symm (List.mem_singleton.mp hc1))
        (fun m3 => let ⟨i, hi, hlt, ec⟩ := (ed3 _).mp m3
          c_ne hi hk (fun e => by subst e; omega) ec)
        (by convert hc2x using 2; simp)
        (by rw [(e3 (by omega)).1]; exact hall k hk)
      refine ⟨_, _, isIncCycle_of_path_close g q2 (by simp [l1, l3]; omega)
        (fun mg => hgn <| by
          rcases List.mem_append.mp mg with m1 | m3
          · rcases List.mem_append.mp m1 with h1 | hc1
            · obtain ⟨_, _, _, ec⟩ := (ed1 _).mp h1; exact ec ▸ List.getElem_mem _
            · exact (List.mem_singleton.mp hc1) ▸ List.getElem_mem _
          · rcases List.mem_cons.mp m3 with rfl | h3
            · exact List.getElem_mem _
            · obtain ⟨_, _, _, ec⟩ := (ed3 _).mp h3; exact ec ▸ List.getElem_mem _)
        (by convert hgk using 2
            rw [List.getElem_append_right (by simp [l1, l3])]
            convert (e3 (by rw [l3]; omega)).2 using 2; simp [l1, l3]; omega)
        (by convert hgj2 using 2
            rw [List.getElem_append_left (by simp [l1]), List.getElem_append_left (by simp [l1])]
            exact (e1 (by omega)).1),
        by simp [l1, l3]; omega⟩
    · have hd3_lt : d3 < dA := lt_of_le_of_ne harc fun e => hkj2 <| by
        rw [← add_cycDist_mod hj₁p hk, ← hd3_def, ← add_cycDist_mod hj₁p hj₂, ← hdA_def, e]
      set kp := (k + 1) % p with hkp_def; have hkp : kp < p := Nat.mod_lt _ hp0
      set d2 := cycDist p kp j₂ with hd2_def
      have hd2_eq : d3 + 1 + d2 = dA := by
        have heq : (j₁p + (d3 + 1 + d2)) % p = j₂ := by
          have := add_cycDist_mod hkp hj₂; rw [← hd2_def] at this
          exact (mod_chain (hd3_def ▸ add_cycDist_mod hj₁p hk)).trans (hkp_def ▸ this)
        have hci := cycDist_step hj₁p (show d3 + 1 + d2 < p by
          have : d2 < p := cycDist_lt hp0; by_contra hge
          have h1 : (kp + (dA - d3 - 1)) % p = j₂ := by
            rw [hkp_def, Nat.mod_add_mod, ← add_cycDist_mod hj₁p hk, ← hd3_def,
              Nat.add_assoc, Nat.mod_add_mod,
              show j₁p + d3 + (1 + (dA - d3 - 1)) = j₁p + dA by omega,
              hdA_def, add_cycDist_mod hj₁p hj₂]
          have := cycDist_step hkp (show dA - d3 - 1 < p by omega)
          rw [h1, ← hd2_def] at this; omega)
        rw [heq, ← hdA_def] at hci; omega
      have coord_2 : ∀ i < p, cycDist p kp i ≤ d2 →
          cycDist p j₁p i = d3 + 1 + cycDist p kp i := fun i hi hle => by
        have heq : (j₁p + (d3 + 1 + cycDist p kp i)) % p = i := by
          have := add_cycDist_mod hkp hi
          exact (mod_chain (hd3_def ▸ add_cycDist_mod hj₁p hk)).trans (hkp_def ▸ this)
        have hci := cycDist_step hj₁p (show d3 + 1 + cycDist p kp i < p by omega)
        rwa [heq] at hci
      obtain ⟨_, _, p2, l2, e2, v2, ed2⟩ := isIncCycle_arc hc_full hkp hj₂
      simp only [← hp_def] at l2 e2 v2 ed2; simp only [← hd2_def] at l2 v2 ed2
      have q2 := isIncPath_glue (cs[j₂]'(hcl ▸ hj₂)) q1 (isIncPath_reverse p2)
        (fun u hu hv => by
          obtain ⟨i₂, hi₂, hle₂, ez₂⟩ := (v2 u).mp (List.mem_reverse.mp hv)
          have c2 := coord_2 i₂ hi₂ hle₂; rcases List.mem_append.mp hu with h1 | hx'
          · obtain ⟨i₁, hi₁, hle₁, ez₁⟩ := (v1 u).mp h1
            obtain rfl := hnz.getElem_inj_iff.mp (ez₁.trans ez₂.symm)
            have := coord_1 i₁ hi₁ hle₁; omega
          · exact hxn ((List.mem_singleton.mp hx') ▸ ez₂ ▸ List.getElem_mem _))
        (fun c m1 m2 => by
          obtain ⟨i₂, hi₂, hlt₂, ec₂⟩ := (ed2 c).mp (List.mem_reverse.mp m2)
          have c2 := coord_2 i₂ hi₂ hlt₂.le; rcases List.mem_append.mp m1 with h1 | hc1
          · obtain ⟨i₁, hi₁, hlt₁, ec₁⟩ := (ed1 c).mp h1
            obtain rfl := hnc.getElem_inj_iff.mp (ec₁.trans ec₂.symm)
            have := (coord_1_lt i₁ hi₁ hlt₁).1; omega
          · obtain rfl := List.mem_singleton.mp hc1
            obtain rfl := hnc.getElem_inj_iff.mp ec₂; omega)
        (fun m1 => (List.mem_append.mp m1).elim
          (fun h1 => let ⟨i, hi, hlt, ec⟩ := (ed1 _).mp h1
            c_ne hi hj₂ (fun e => by subst e; have := (coord_1_lt i hi hlt).1; omega) ec)
          fun hc1 => c_ne hj₂ hj₁ hj12.symm (List.mem_singleton.mp hc1))
        (fun m2 => let ⟨i, hi, hlt, ec⟩ := (ed2 _).mp (List.mem_reverse.mp m2)
          c_ne hi hj₂ (fun e => by subst e; have := coord_2 i hi hlt.le; omega) ec)
        (by convert hc2x using 2; simp)
        (by rw [List.getElem_reverse]; convert (hadj j₂ hj₂).1 using 2; simpa using (e2 (by
          omega)).2)
      have q3 := isIncPath_glue (cs[k]'(hcl ▸ hk)) q2 p3
        (fun u hu hv => by
          obtain ⟨i₃, hi₃, hle₃, ez₃⟩ := (v3 u).mp hv; rcases List.mem_append.mp hu with h1x | h2
          · rcases List.mem_append.mp h1x with h1 | hx'
            · obtain ⟨i₁, hi₁, hle₁, ez₁⟩ := (v1 u).mp h1
              obtain rfl := hnz.getElem_inj_iff.mp (ez₁.trans ez₃.symm)
              have := coord_1 i₁ hi₁ hle₁; omega
            · exact hxn ((List.mem_singleton.mp hx') ▸ ez₃ ▸ List.getElem_mem _)
          · obtain ⟨i₂, hi₂, hle₂, ez₂⟩ := (v2 u).mp (List.mem_reverse.mp h2)
            obtain rfl := hnz.getElem_inj_iff.mp (ez₂.trans ez₃.symm)
            have := coord_2 i₂ hi₂ hle₂; omega)
        (fun c m12 m3 => by
          obtain ⟨i₃, hi₃, hlt₃, ec₃⟩ := (ed3 c).mp m3; rcases List.mem_append.mp m12 with m1 | m2
          · rcases List.mem_append.mp m1 with h1 | hc1
            · obtain ⟨i₁, hi₁, hlt₁, ec₁⟩ := (ed1 c).mp h1
              obtain rfl := hnc.getElem_inj_iff.mp (ec₁.trans ec₃.symm)
              have := (coord_1_lt i₁ hi₁ hlt₁).1; omega
            · obtain rfl := List.mem_singleton.mp hc1
              obtain rfl := hnc.getElem_inj_iff.mp ec₃; omega
          · rcases List.mem_cons.mp m2 with rfl | h2
            · obtain rfl := hnc.getElem_inj_iff.mp ec₃; omega
            · obtain ⟨i₂, hi₂, hlt₂, ec₂⟩ := (ed2 c).mp (List.mem_reverse.mp h2)
              obtain rfl := hnc.getElem_inj_iff.mp (ec₂.trans ec₃.symm)
              have := coord_2 i₂ hi₂ hlt₂.le; omega)
        (fun m12 => by
          rcases List.mem_append.mp m12 with m1 | m2
          · rcases List.mem_append.mp m1 with h1 | hc1
            · obtain ⟨i, hi, hlt, ec⟩ := (ed1 _).mp h1
              exact c_ne hi hk (fun e => by subst e; have := (coord_1_lt i hi hlt).1; omega) ec
            · exact c_ne hk hj₁ (fun e => by subst e; omega) (List.mem_singleton.mp hc1)
          · rcases List.mem_cons.mp m2 with hc2 | h2
            · exact c_ne hk hj₂ hkj2 hc2
            · obtain ⟨i, hi, hlt, ec⟩ := (ed2 _).mp (List.mem_reverse.mp h2)
              exact c_ne hi hk (fun e => by subst e; have := coord_2 i hi hlt.le; omega) ec)
        (fun m3 => let ⟨i, hi, hlt, ec⟩ := (ed3 _).mp m3
          c_ne hi hk (fun e => by subst e; omega) ec)
        (by convert (hadj k hk).2 using 2
            rw [List.getElem_append_right (by simp [l1, l2]), List.getElem_reverse]
            convert (e2 (by rw [l2]; omega)).1 using 2; simp [l1, l2]; omega)
        (by rw [(e3 (by omega)).1]; exact hall k hk)
      refine ⟨_, _, isIncCycle_of_path_close g q3 (by simp [l1, l2, l3]; omega)
        (fun mg => hgn <| by
          rcases List.mem_append.mp mg with m12 | m3
          · rcases List.mem_append.mp m12 with m1 | m2
            · rcases List.mem_append.mp m1 with h1 | hc1
              · obtain ⟨_, _, _, ec⟩ := (ed1 _).mp h1; exact ec ▸ List.getElem_mem _
              · exact (List.mem_singleton.mp hc1) ▸ List.getElem_mem _
            · rcases List.mem_cons.mp m2 with rfl | h2
              · exact List.getElem_mem _
              · obtain ⟨_, _, _, ec⟩ := (ed2 _).mp (List.mem_reverse.mp h2)
                exact ec ▸ List.getElem_mem _
          · rcases List.mem_cons.mp m3 with rfl | h3
            · exact List.getElem_mem _
            · obtain ⟨_, _, _, ec⟩ := (ed3 _).mp h3; exact ec ▸ List.getElem_mem _)
        (by convert hgk using 2
            rw [List.getElem_append_right (by simp [l1, l2, l3])]
            convert (e3 (by rw [l3]; omega)).2 using 2; simp [l1, l2, l3]; omega)
        (by convert hgj2 using 2
            rw [List.getElem_append_left (by simp [l1, l2]),
              List.getElem_append_left (by simp [l1]), List.getElem_append_left (by simp [l1])]
            exact (e1 (by omega)).1),
        by simp [l1, l2, l3]; omega⟩
  · set dA := cycDist p j₁p j₂ with hdA_def
    set dk := cycDist p j₁p k with hdk_def; set km := (k + p - 1) % p
    have hkm_lt : km < p := Nat.mod_lt _ hp0
    have hkm_succ : (km + 1) % p = k := by
      dsimp [km]; rw [Nat.mod_add_mod, show k + p - 1 + 1 = k + 1 * p by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk]
    have hdk_gt : dA + 1 < dk := by
      have : dA < dk := by omega
      refine lt_of_le_of_ne (by omega) fun e => hk2 <| by
        have h1 : (j₁p + (dA + 1)) % p = j₂p := by
          have h0 := mod_chain (s := 0) (hdA_def ▸ add_cycDist_mod hj₁p hj₂)
          simpa only [Nat.add_zero, ← hj₂p_def, Nat.mod_eq_of_lt hj₂p] using h0
        have h2 : (j₁p + dk) % p = k := add_cycDist_mod hj₁p hk; rw [← h2, ← e, h1]
    have hdk_lt : dk < p := cycDist_lt hp0
    have coord_km : cycDist p j₁p km = dk - 1 := by
      have heq : (j₁p + (dk - 1)) % p = km := by
        have h1 : ((j₁p + (dk - 1)) % p + 1) % p = (km + 1) % p := by
          rw [hkm_succ, Nat.mod_add_mod, show j₁p + (dk - 1) + 1 = j₁p + dk by omega,
            add_cycDist_mod hj₁p hk]
        exact cyc_shift_inj (Nat.mod_lt _ hp0) hkm_lt (by simpa [Nat.add_comm] using h1)
      have := cycDist_step hj₁p (show dk - 1 < p by omega)
      rw [heq] at this; exact this
    have coord_j1 : cycDist p j₁p j₁ = p - 1 := cycDist_pred hj₁; set d1 := cycDist p j₂p km
    set d3 := cycDist p k j₁
    have hd1_eq : dA + 1 + d1 = dk - 1 := by
      have h1 : (j₂p + (dk - 1 - (dA + 1))) % p = km := by
        rw [hj₂p_def, Nat.mod_add_mod, ← add_cycDist_mod hj₁p hj₂, ← hdA_def,
          Nat.add_assoc, Nat.mod_add_mod,
          show j₁p + dA + (1 + (dk - 1 - (dA + 1))) = j₁p + cycDist p j₁p km by omega]
        exact add_cycDist_mod hj₁p hkm_lt
      have := cycDist_step hj₂p (show dk - 1 - (dA + 1) < p by omega)
      rw [h1] at this; omega
    have hd3_eq : dk + d3 = p - 1 := by
      have h1 : (k + (p - 1 - dk)) % p = j₁ := by
        rw [← add_cycDist_mod hj₁p hk, Nat.mod_add_mod,
          show j₁p + dk + (p - 1 - dk) = j₁p + (p - 1) by omega,
          ← coord_j1, add_cycDist_mod hj₁p hj₁]
      have := cycDist_step hk (show p - 1 - dk < p by omega)
      rw [h1] at this; omega
    have c1_of : ∀ i < p, cycDist p j₂p i ≤ d1 →
        cycDist p j₁p i = dA + 1 + cycDist p j₂p i := fun i hi hle => by
      have heq : (j₁p + (dA + 1 + cycDist p j₂p i)) % p = i := by
        have := add_cycDist_mod hj₂p hi
        change (j₂p + cycDist p j₂p i) % p = i at this
        exact (mod_chain (hdA_def ▸ add_cycDist_mod hj₁p hj₂)).trans (hj₂p_def ▸ this)
      have := cycDist_step hj₁p
        (show dA + 1 + cycDist p j₂p i < p by omega)
      rwa [heq] at this
    have c3_of : ∀ i < p, cycDist p k i ≤ d3 →
        cycDist p j₁p i = dk + cycDist p k i := fun i hi hle => by
      have heq : (j₁p + (dk + cycDist p k i)) % p = i := by
        have := add_cycDist_mod hk hi
        rw [← Nat.add_assoc, ← Nat.mod_add_mod, hdk_def, add_cycDist_mod hj₁p hk, this]
      have := cycDist_step hj₁p
        (show dk + cycDist p k i < p by omega)
      rwa [heq] at this
    obtain ⟨_, _, p1, l1, e1, v1, ed1⟩ := isIncCycle_arc hc_full hj₂p hkm_lt
    obtain ⟨_, _, p2, l2, e2, v2, ed2⟩ := isIncCycle_arc hc_full hj₁p hj₂
    obtain ⟨_, _, p3, l3, e3, v3, ed3⟩ := isIncCycle_arc hc_full hk hj₁
    simp only [← hp_def] at l1 e1 v1 ed1 l2 e2 v2 ed2 l3 e3 v3 ed3
    simp only [show cycDist p j₂p km = d1 from rfl] at l1 v1 ed1; simp only [← hdA_def] at l2 v2 ed2
    simp only [show cycDist p k j₁ = d3 from rfl] at l3 v3 ed3
    have q1 := isIncPath_glue (cs[km]'(hcl ▸ hkm_lt)) p1 p2
      (fun u hu hv => by
        obtain ⟨i₁, hi₁, hle₁, ez₁⟩ := (v1 u).mp hu; obtain ⟨i₂, hi₂, hle₂, ez₂⟩ := (v2 u).mp hv
        obtain rfl := hnz.getElem_inj_iff.mp (ez₁.trans ez₂.symm); have := c1_of i₁ hi₁ hle₁; omega)
      (fun c m1 m2 => by
        obtain ⟨i₁, hi₁, hlt₁, ec₁⟩ := (ed1 c).mp m1; obtain ⟨i₂, hi₂, hlt₂, ec₂⟩ := (ed2 c).mp m2
        obtain rfl := hnc.getElem_inj_iff.mp (ec₁.trans ec₂.symm)
        have := c1_of i₁ hi₁ hlt₁.le; omega)
      (fun m1 => let ⟨i, hi, hlt, ec⟩ := (ed1 _).mp m1
        c_ne hi hkm_lt (fun e => by have := c1_of i hi hlt.le; subst e; omega) ec)
      (fun m2 => let ⟨i, hi, hlt, ec⟩ := (ed2 _).mp m2
        c_ne hi hkm_lt (fun e => by subst e; omega) ec)
      (by rw [(e1 (by omega)).2]; exact (hadj km hkm_lt).1)
      (by rw [(e2 (by omega)).1]; exact hall km hkm_lt)
    have q2 := isIncPath_glue (cs[j₂]'(hcl ▸ hj₂)) q1 px
      (fun u hu hv => hxn ((List.mem_singleton.mp hv) ▸ (List.mem_append.mp hu).elim
        (fun h => let ⟨_, _, _, ez⟩ := (v1 u).mp h; ez ▸ List.getElem_mem _)
        fun h => let ⟨_, _, _, ez⟩ := (v2 u).mp h; ez ▸ List.getElem_mem _))
      (by simp)
      (fun m12 => (List.mem_append.mp m12).elim
        (fun m1 => let ⟨i, hi, hlt, ec⟩ := (ed1 _).mp m1
          c_ne hi hj₂ (fun e => by have := c1_of i hi hlt.le; subst e; omega) ec)
        fun m2 => (List.mem_cons.mp m2).elim
          (fun e => c_ne hj₂ hkm_lt (fun q => by rw [← q] at coord_km; omega) e)
          fun h2 => let ⟨i, hi, hlt, ec⟩ := (ed2 _).mp h2
            c_ne hi hj₂ (fun e => by subst e; omega) ec)
      (by simp)
      (by convert (hadj j₂ hj₂).1 using 2
          rw [List.getElem_append_right (by simp [l1, l2])]
          convert (e2 (by rw [l2]; omega)).2 using 2; simp [l1, l2])
      (by simpa using hc2x)
    have q3 := isIncPath_glue (cs[j₁]'(hcl ▸ hj₁)) q2 (isIncPath_reverse p3)
      (fun u hu hv => by
        obtain ⟨i₃, hi₃, hle₃, ez₃⟩ := (v3 u).mp (List.mem_reverse.mp hv)
        have c3 := c3_of i₃ hi₃ hle₃; rcases List.mem_append.mp hu with h12 | hx'
        · rcases List.mem_append.mp h12 with h1 | h2
          · obtain ⟨i₁, hi₁, hle₁, ez₁⟩ := (v1 u).mp h1
            obtain rfl := hnz.getElem_inj_iff.mp (ez₁.trans ez₃.symm)
            have := c1_of i₁ hi₁ hle₁; omega
          · obtain ⟨i₂, hi₂, hle₂, ez₂⟩ := (v2 u).mp h2
            obtain rfl := hnz.getElem_inj_iff.mp (ez₂.trans ez₃.symm); omega
        · exact hxn ((List.mem_singleton.mp hx') ▸ ez₃ ▸ List.getElem_mem _))
      (fun c m12 m3 => by
        obtain ⟨i₃, hi₃, hlt₃, ec₃⟩ := (ed3 c).mp (List.mem_reverse.mp m3)
        have c3 := c3_of i₃ hi₃ hlt₃.le; rcases List.mem_append.mp m12 with m1 | mc2
        · rcases List.mem_append.mp m1 with h1 | m2
          · obtain ⟨i₁, hi₁, hlt₁, ec₁⟩ := (ed1 c).mp h1
            obtain rfl := hnc.getElem_inj_iff.mp (ec₁.trans ec₃.symm)
            have := c1_of i₁ hi₁ hlt₁.le; omega
          · rcases List.mem_cons.mp m2 with rfl | h2
            · obtain rfl := hnc.getElem_inj_iff.mp ec₃; omega
            · obtain ⟨i₂, hi₂, hlt₂, ec₂⟩ := (ed2 c).mp h2
              obtain rfl := hnc.getElem_inj_iff.mp (ec₂.trans ec₃.symm); omega
        · obtain rfl := List.mem_singleton.mp mc2
          obtain rfl := hnc.getElem_inj_iff.mp ec₃; omega)
      (fun m12 => by
        rcases List.mem_append.mp m12 with m1 | mc2
        · rcases List.mem_append.mp m1 with h1 | m2
          · obtain ⟨i, hi, hlt, ec⟩ := (ed1 _).mp h1
            exact c_ne hi hj₁ (fun e => by have := c1_of i hi hlt.le; subst e; omega) ec
          · rcases List.mem_cons.mp m2 with e | h2
            · exact c_ne hj₁ hkm_lt (fun q => by rw [← q] at coord_km; omega) e
            · obtain ⟨i, hi, hlt, ec⟩ := (ed2 _).mp h2
              exact c_ne hi hj₁ (fun e => by subst e; omega) ec
        · exact c_ne hj₁ hj₂ hj12 (List.mem_singleton.mp mc2))
      (fun m3 => let ⟨i, hi, hlt, ec⟩ := (ed3 _).mp (List.mem_reverse.mp m3)
        c_ne hi hj₁ (fun e => by subst e; have := c3_of i hi hlt.le; omega) ec)
      (by convert hc1x using 2; simp)
      (by rw [List.getElem_reverse]; convert (hadj j₁ hj₁).1 using 2
          simpa using (e3 (by omega)).2)
    refine ⟨_, _, isIncCycle_of_path_close g q3 (by simp [l1, l2, l3]; omega)
      (fun mg => hgn <| by
        rcases List.mem_append.mp mg with m12 | m3
        · rcases List.mem_append.mp m12 with m1 | mc2
          · rcases List.mem_append.mp m1 with h1 | m2
            · obtain ⟨_, _, _, ec⟩ := (ed1 _).mp h1; exact ec ▸ List.getElem_mem _
            · rcases List.mem_cons.mp m2 with rfl | h2
              · exact List.getElem_mem _
              · obtain ⟨_, _, _, ec⟩ := (ed2 _).mp h2; exact ec ▸ List.getElem_mem _
          · exact (List.mem_singleton.mp mc2) ▸ List.getElem_mem _
        · rcases List.mem_cons.mp m3 with rfl | h3
          · exact List.getElem_mem _
          · obtain ⟨_, _, _, ec⟩ := (ed3 _).mp (List.mem_reverse.mp h3)
            exact ec ▸ List.getElem_mem _)
      (by convert hgk using 2
          rw [List.getElem_append_right (by simp [l1, l2, l3]; omega), List.getElem_reverse]
          convert (e3 (by rw [l3]; omega)).1 using 2; simp [l1, l2, l3]; omega)
      (by convert hgj2 using 2
          rw [List.getElem_append_left (by simp [l1, l2]),
            List.getElem_append_left (by simp [l1, l2]),
            List.getElem_append_left (by simp [l1])]
          exact (e1 (by omega)).1),
      by simp [l1, l2, l3]; omega⟩

private lemma pick_two_distinct {D : Type*} [DecidableEq D] {P Q : Finset D}
    (hP : P.Nonempty) (hQ : Q.Nonempty) (h2 : 2 ≤ (P ∪ Q).card) :
    ∃ a ∈ P, ∃ b ∈ Q, a ≠ b := by
  by_cases hQ2 : 2 ≤ Q.card
  · obtain ⟨a, ha⟩ := hP
    obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne (by omega : 1 < Q.card) a
    exact ⟨a, ha, b, hb, hba.symm⟩
  · have hQc1 : Q.card = 1 := by have := Finset.Nonempty.card_pos hQ; omega
    obtain ⟨b, hQe⟩ := Finset.card_eq_one.mp hQc1
    have hb : b ∈ Q := hQe ▸ Finset.mem_singleton_self b
    have hPsub : 1 < (insert b P).card := by
      have he : P ∪ Q = insert b P := by rw [hQe, Finset.union_comm, Finset.singleton_union]
      rw [← he]; omega
    have hpos : 0 < (P.erase b).card := by
      by_cases hbP : b ∈ P
      · rw [Finset.insert_eq_of_mem hbP] at hPsub
        rw [Finset.card_erase_of_mem hbP]; omega
      · rw [Finset.erase_eq_of_notMem hbP]; exact hP.card_pos
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    exact ⟨a, Finset.mem_of_mem_erase ha, b, hb, (Finset.mem_erase.mp ha).1⟩

private lemma two_large_s2_absurd {D : Type*} {p q t : ℕ} (ht1 : 1 ≤ t)
    {BC Tx : Finset D} {Tz : Fin p → Finset D} {H J : Finset (Fin p)}
    (nxt : Fin p → Fin p) (i0 ib : Fin p) (h0b : i0 ≠ ib)
    (hBC : BC.card = q + t) (hTx_sub : Tx ⊆ BC)
    (hTz_sub : ∀ i, Tz i ⊆ BC) (hTz_ge : ∀ i, t ≤ (Tz i).card)
    (hT0_ge : t + 1 ≤ (Tz i0).card) (hTb_ge : t + 1 ≤ (Tz ib).card)
    (hH_iff : ∀ k, ∀ d ∈ Tz k, d ∈ Tx → k ∈ H)
    (hs2 : 2 ≤ J.card) (hTx_ge : q - J.card ≤ Tx.card)
    (hM1 : ∀ j ∈ J, Disjoint Tx (Tz (nxt j)) ∧ Disjoint Tx (Tz j))
    (hM3 : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (Tz (nxt j)) (Tz (nxt l)))
    (hM5 : ∀ k ∈ H, ∀ j ∈ J, k ≠ j → t + 1 ≤ (Tz (nxt j)).card)
    (hM7 : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → (Tz (nxt j₁)).card = t →
      ∀ i : Fin p, i ≠ nxt j₂ → Disjoint (Tz i) (Tz (nxt j₂))) : False := by
  classical
  set s := J.card
  let E : Finset D := BC \ Tx
  have hEc_le : E.card ≤ s + t := by
    have h1 := Finset.card_sdiff_add_card_inter BC Tx
    change E.card + _ = _ at h1; rw [Finset.inter_eq_right.mpr hTx_sub, hBC] at h1; omega
  have hJ_E : ∑ j ∈ J, (Tz (nxt j)).card ≤ E.card :=
    card_biUnion_disjoint_ge (I := J) (B := E) (fun j => Tz (nxt j))
      (fun j hj d hd => Finset.mem_sdiff.mpr
        ⟨hTz_sub _ hd, fun hdx => Finset.disjoint_left.mp (hM1 j hj).1 hdx hd⟩) hM3
  have hJ_exc : ∑ j ∈ J, ((Tz (nxt j)).card - t) + s * t = ∑ j ∈ J, (Tz (nxt j)).card := by
    have : s * t = ∑ _j ∈ J, t := by simp [s]
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => Nat.sub_add_cancel (hTz_ge (nxt j))
  have hst_bound : (s - 1) * (t - 1) + ∑ j ∈ J, ((Tz (nxt j)).card - t) ≤ 1 := by
    have e : ((s - 1) + 1) * ((t - 1) + 1) = (s - 1) * (t - 1) + (s - 1) + (t - 1) + 1 := by
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
    rw [show s - 1 + 1 = s by omega, show t - 1 + 1 = t by omega] at e; omega
  obtain ⟨j₁, hj₁J, hj₁t⟩ : ∃ j₁ ∈ J, (Tz (nxt j₁)).card = t := by
    by_contra hg; push Not at hg
    have hs' := Finset.sum_le_sum fun j (hj : j ∈ J) =>
      show 1 ≤ (Tz (nxt j)).card - t by have := hTz_ge (nxt j); have := hg j hj; omega
    rw [Finset.sum_const, smul_eq_mul, Nat.mul_one] at hs'; omega
  have hH_empty : ∀ k : Fin p, Tz k ⊆ E := fun k d hd => Finset.mem_sdiff.mpr
    ⟨hTz_sub k hd, fun hdx => by
      by_cases ek : k = j₁
      · exact Finset.disjoint_left.mp (hM1 j₁ hj₁J).2 hdx (ek ▸ hd)
      · have := hM5 k (hH_iff k d hd hdx) j₁ hj₁J ek; omega⟩
  obtain ⟨i_s, his_ge, his_not⟩ : ∃ i_s : Fin p, t + 1 ≤ (Tz i_s).card ∧ ∀ j ∈ J, i_s ≠ nxt j := by
    by_cases h0n : ∀ j ∈ J, i0 ≠ nxt j
    · exact ⟨i0, hT0_ge, h0n⟩
    · by_cases hbn : ∀ j ∈ J, ib ≠ nxt j
      · exact ⟨ib, hTb_ge, hbn⟩
      · push Not at h0n hbn; obtain ⟨ja, hja, eja⟩ := h0n; obtain ⟨jb, hjb, ejb⟩ := hbn
        have hne : ja ≠ jb := fun e => h0b (eja.trans (e ▸ ejb.symm))
        have hsub2 : ({ja, jb} : Finset (Fin p)) ⊆ J :=
          Finset.insert_subset_iff.mpr ⟨hja, Finset.singleton_subset_iff.mpr hjb⟩
        have := Finset.sum_le_sum_of_subset (f := fun j => (Tz (nxt j)).card - t) hsub2
        rw [Finset.sum_pair hne, ← eja, ← ejb] at this; omega
  have hsum1 : (Tz i_s).card + ∑ j ∈ J.erase j₁, (Tz (nxt j)).card ≤ E.card := by
    let idx1 : Finset (Option (Fin p)) := insert none ((J.erase j₁).image some)
    have h := card_biUnion_disjoint_ge (I := idx1) (B := E)
      (fun o => match o with | none => Tz i_s | some j => Tz (nxt j))
      (fun o _ => by rcases o with _ | j <;> exact hH_empty _)
      (fun o₁ h₁ o₂ h₂ ne => by
        have mJ : ∀ {j}, some j ∈ idx1 → j ∈ J.erase j₁ := fun g => by simpa [idx1] using g
        rcases o₁ with _ | ja <;> rcases o₂ with _ | jb
        · exact (ne rfl).elim
        · obtain ⟨nj, jbJ⟩ := Finset.mem_erase.mp (mJ h₂)
          exact hM7 j₁ hj₁J jb jbJ nj.symm hj₁t i_s (his_not jb jbJ)
        · obtain ⟨nj, jaJ⟩ := Finset.mem_erase.mp (mJ h₁)
          exact (hM7 j₁ hj₁J ja jaJ nj.symm hj₁t i_s (his_not ja jaJ)).symm
        · exact hM3 ja (Finset.mem_of_mem_erase (mJ h₁)) jb
            (Finset.mem_of_mem_erase (mJ h₂)) (fun e => ne (congrArg some e)))
    rwa [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ e => Option.some.inj e)] at h
  obtain ⟨j₂, hj₂e⟩ := Finset.card_pos.mp
    (show 0 < (J.erase j₁).card by rw [Finset.card_erase_of_mem hj₁J]; omega)
  obtain ⟨hj21, hj₂J⟩ := Finset.mem_erase.mp hj₂e
  have hj₂t : (Tz (nxt j₂)).card = t := by
    have hc2 : ((J.erase j₁).erase j₂).card = s - 2 := by
      rw [Finset.card_erase_of_mem hj₂e, Finset.card_erase_of_mem hj₁J]; omega
    have hs' := Finset.sum_le_sum fun j (_ : j ∈ (J.erase j₁).erase j₂) =>
      ht1.trans (hTz_ge (nxt j))
    rw [Finset.sum_const, hc2, smul_eq_mul, Nat.mul_one] at hs'
    have := Finset.sum_erase_add (J.erase j₁) (fun j => (Tz (nxt j)).card) hj₂e
    have := hTz_ge (nxt j₂); omega
  have hdj_s1 := hM7 j₂ hj₂J j₁ hj₁J hj21 hj₂t i_s (his_not j₁ hj₁J)
  have hsum2 : (Tz i_s).card + ∑ j ∈ J, (Tz (nxt j)).card ≤ E.card := by
    let idx2 : Finset (Option (Fin p)) := insert none (J.image some)
    have h := card_biUnion_disjoint_ge (I := idx2) (B := E)
      (fun o => match o with | none => Tz i_s | some j => Tz (nxt j))
      (fun o _ => by rcases o with _ | j <;> exact hH_empty _)
      (fun o₁ h₁ o₂ h₂ ne => by
        have mJ : ∀ {j}, some j ∈ idx2 → j ∈ J := fun g => by simpa [idx2] using g
        rcases o₁ with _ | ja <;> rcases o₂ with _ | jb
        · exact (ne rfl).elim
        · exact if eb : jb = j₁ then eb ▸ hdj_s1
            else hM7 j₁ hj₁J jb (mJ h₂) (Ne.symm eb) hj₁t i_s (his_not jb (mJ h₂))
        · exact if ea : ja = j₁ then ea ▸ hdj_s1.symm
            else (hM7 j₁ hj₁J ja (mJ h₁) (Ne.symm ea) hj₁t i_s (his_not ja (mJ h₁))).symm
        · exact hM3 ja (mJ h₁) jb (mJ h₂) (fun e => ne (congrArg some e)))
    rwa [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ e => Option.some.inj e)] at h
  have hs' := Finset.sum_le_sum fun j (_ : j ∈ J) => ht1.trans (hTz_ge (nxt j))
  rw [Finset.sum_const, smul_eq_mul, Nat.mul_one] at hs'; omega

private lemma two_large_aug_step {U D : Type*} [DecidableEq D]
    {B : Finset D} {S : U → Finset D} {Y others : Finset U} {q p b : ℕ}
    {y₁ y₂ x : U} {zs : List U} {cs : List D}
    (hp3 : 3 ≤ p) (hq : p < q) (hB : B.card = 2 * q)
    (hy1c : (S y₁).card = q + 1) (hy2c : q + 1 ≤ (S y₂).card)
    (hSY : ∀ y ∈ Y, S y ⊆ B ∧ q ≤ (S y).card)
    (one_alpha_eq : ∀ y, S y ⊆ B → q ≤ (S y).card → (S y ∩ S y₁).card ≤ 1 →
      ∃ a₀ ∈ S y₁, S y = insert a₀ (B \ S y₁))
    (hoth_β : ∀ y ∈ others, (S y ∩ (B \ S y₁)).Nonempty)
    (hx_oth : x ∈ others) (hxY : x ∈ Y) (hxB : S x ⊆ B) (hxq : q ≤ (S x).card)
    (hx_mode : (S x ∩ S y₁).card ≤ 1 ∨ ∀ y ∈ others, 2 ≤ (S y ∩ S y₁).card)
    (hc : IsIncCycle Y S zs cs) (hxn : x ∉ zs)
    (hzp : zs.length = p) (hclp : cs.length = p) (hnc : cs.Nodup)
    (hb_lt : b < p) (hb_ne0 : b ≠ 0) (hz0 : zs[0]'(hzp ▸ Nat.zero_lt_of_lt hb_lt) = y₁)
    (hzb : zs[b]'(hzp ▸ hb_lt) = y₂) (hzY : ∀ (i : ℕ) (hi : i < p), zs[i]'(hzp ▸ hi) ∈ Y)
    (hz_oth : ∀ (i : ℕ) (hi : i < p), i ≠ 0 → i ≠ b → zs[i]'(hzp ▸ hi) ∈ others)
    (hno : ¬ ∃ z' c', IsIncCycle Y S z' c' ∧ z'.length = p + 1) : False := by
  set α := S y₁; set β := B \ α
  have hαβ : Disjoint α β := disjoint_sdiff_self_right; let C : Finset D := cs.toFinset
  have hCc : C.card = p := by rw [List.toFinset_card_of_nodup hnc, hclp]
  have hCB : C ⊆ B := fun d hd => by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hd)
    exact (hSY _ (hzY i (hclp ▸ hi))).1 (hc.2.choose_spec.2.2.2 i (hzp ▸ hclp ▸ hi)).1
  set t := q - p; have ht1 : 1 ≤ t := by omega
  have hBC : (B \ C).card = q + t := by
    have := Finset.card_sdiff_add_card_inter B C
    rw [Finset.inter_eq_right.mpr hCB, hB, hCc] at this; omega
  let Tz (i : Fin p) : Finset D := S (zs[i.1]'(hzp ▸ i.2)) \ C; let Tx : Finset D := S x \ C
  let J : Finset (Fin p) := Finset.univ.filter fun j => cs[j.1]'(hclp ▸ j.2) ∈ S x
  let H : Finset (Fin p) := Finset.univ.filter fun k => (Tx ∩ Tz k).Nonempty
  let nxt (j : Fin p) : Fin p := ⟨(j.1 + 1) % p, Nat.mod_lt _ (by omega)⟩
  have nxt_inj : Function.Injective nxt := fun i j e => Fin.ext <|
    cyc_shift_inj i.2 j.2 (by simpa [nxt, Nat.add_comm] using Fin.mk.inj e)
  set s := J.card
  have hs_eq : s = (S x ∩ C).card :=
    Finset.card_bij (fun (j : Fin p) _ => cs[j.1]'(hclp ▸ j.2))
      (fun j hj => Finset.mem_inter.mpr
        ⟨(Finset.mem_filter.mp hj).2, List.mem_toFinset.mpr (List.getElem_mem _)⟩)
      (fun _ _ _ _ e => Fin.ext (hnc.getElem_inj_iff.mp e))
      (fun d hd => by
        obtain ⟨hdx, hdC⟩ := Finset.mem_inter.mp hd
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hdC)
        exact ⟨⟨j, hclp ▸ hj⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdx⟩, rfl⟩)
  have hTx_eq : Tx.card + s = (S x).card := by
    rw [hs_eq]; exact Finset.card_sdiff_add_card_inter (S x) C
  have hTx_sub : Tx ⊆ B \ C := Finset.sdiff_subset_sdiff hxB (Finset.Subset.refl _)
  have hTz_sub : ∀ i : Fin p, Tz i ⊆ B \ C := fun i =>
    Finset.sdiff_subset_sdiff (hSY _ (hzY i.1 i.2)).1 (Finset.Subset.refl _)
  have hTz_ge : ∀ i : Fin p, t ≤ (Tz i).card := fun i => by
    have h1 := Finset.card_sdiff_add_card_inter (S (zs[i.1]'(hzp ▸ i.2))) C
    change (Tz i).card + _ = _ at h1
    have h2 := (Finset.card_le_card (Finset.inter_subset_right
      (s₁ := S (zs[i.1]'(hzp ▸ i.2))) (s₂ := C))).trans (by rw [hCc])
    have h3 := (hSY _ (hzY i.1 i.2)).2; omega
  let i0 : Fin p := ⟨0, by omega⟩
  let ib : Fin p := ⟨b, hb_lt⟩; have hi0_ne_ib : i0 ≠ ib := fun e => hb_ne0 (Fin.mk.inj e).symm
  have hT0_ge : t + 1 ≤ (Tz i0).card := by
    have h1 := Finset.card_sdiff_add_card_inter (S y₁) C
    have h2 := (Finset.card_le_card (Finset.inter_subset_right
      (s₁ := S y₁) (s₂ := C))).trans (by rw [hCc])
    have he : Tz i0 = S y₁ \ C := by simp [Tz, i0, hz0]
    have h3 : (S y₁).card = q + 1 := hy1c
    change (S y₁ \ C).card + _ = _ at h1; rw [he]; omega
  have hTb_ge : t + 1 ≤ (Tz ib).card := by
    have h1 := Finset.card_sdiff_add_card_inter (S y₂) C
    have h2 := (Finset.card_le_card (Finset.inter_subset_right
      (s₁ := S y₂) (s₂ := C))).trans (by rw [hCc])
    have he : Tz ib = S y₂ \ C := by simp [Tz, ib, hzb]
    rw [he]; omega
  have hTz_full : ∀ i : Fin p, (Tz i).card = t →
      ∀ (m : ℕ) (hm : m < zs.length), cs[m]'(hc.2.choose ▸ hm) ∈ S (zs[i.1]'(hzp ▸ i.2)) :=
    fun i heq m hm => by
    have h1 := Finset.card_sdiff_add_card_inter (S (zs[i.1]'(hzp ▸ i.2))) C
    have h2 := (hSY _ (hzY i.1 i.2)).2
    have hCeq : S (zs[i.1]'(hzp ▸ i.2)) ∩ C = C :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        (by change (Tz i).card + _ = _ at h1; have := hCc; omega)
    have hmC : cs[m]'(hc.2.choose ▸ hm) ∈ C := List.mem_toFinset.mpr (List.getElem_mem _)
    rw [← hCeq] at hmC; exact (Finset.mem_inter.mp hmC).1
  have not_C : ∀ {d}, d ∉ C → ∀ (i : ℕ) (hi : i < zs.length), cs[i]'(hc.2.choose ▸ hi) ≠ d :=
    fun hd _ _ e => hd (List.mem_toFinset.mpr (e ▸ List.getElem_mem _))
  have c_only : ∀ (j : Fin p) (i : ℕ) (hi : i < zs.length), i ≠ j.1 →
      cs[i]'(hc.2.choose ▸ hi) ≠ cs[j.1]'(hclp ▸ j.2) :=
    fun _ _ _ ne e => ne (hnc.getElem_inj_iff.mp e)
  have kill : (∃ z' c', IsIncCycle Y S z' c' ∧ z'.length = zs.length + 1) → False :=
    fun ⟨z', c', h', l'⟩ => hno ⟨z', c', h', l'.trans (by rw [hzp])⟩
  have hM1 : ∀ j ∈ J, Disjoint Tx (Tz (nxt j)) ∧ Disjoint Tx (Tz j) := fun j hj => by
    have hcj : cs[j.1]'(hclp ▸ j.2) ∈ S x := (Finset.mem_filter.mp hj).2
    refine ⟨Finset.disjoint_left.mpr fun f hfx hfj => kill <|
      incCycle_splice_adj hc hxY hxn (hzp ▸ j.2) (e₁ := cs[j.1]'(hclp ▸ j.2)) (e₂ := f)
        (not_C (Finset.mem_sdiff.mp hfx).2 j.1 (hzp ▸ j.2))
        (fun i hi ne => c_only j i hi ne) (fun i hi _ => not_C (Finset.mem_sdiff.mp hfx).2 i hi)
        (hc.2.choose_spec.2.2.2 j.1 (hzp ▸ j.2)).1 hcj (Finset.mem_sdiff.mp hfx).1
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp hfj).1),
      Finset.disjoint_left.mpr fun f hfx hfj => kill <|
      incCycle_splice_adj hc hxY hxn (hzp ▸ j.2) (e₁ := f) (e₂ := cs[j.1]'(hclp ▸ j.2))
        (not_C (Finset.mem_sdiff.mp hfx).2 j.1 (hzp ▸ j.2)).symm
        (fun i hi _ => not_C (Finset.mem_sdiff.mp hfx).2 i hi) (fun i hi ne => c_only j i hi ne)
        (Finset.mem_sdiff.mp hfj).1 (Finset.mem_sdiff.mp hfx).1 hcj
        (hc.2.choose_spec.2.2.2 j.1 (hzp ▸ j.2)).2⟩
  have hM2 : ∀ (j : Fin p) {f₁ f₂}, f₁ ≠ f₂ → f₁ ∈ Tx ∩ Tz j → f₂ ∈ Tx ∩ Tz (nxt j) → False :=
    fun j {f₁ f₂} h12 h1 h2 => kill <|
      incCycle_splice_adj hc hxY hxn (hzp ▸ j.2) (e₁ := f₁) (e₂ := f₂) h12
        (fun i hi _ => not_C (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).2 i hi)
        (fun i hi _ => not_C (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).2 i hi)
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).1).1
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).1).1
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).1)
  have hM3 : ∀ j ∈ J, ∀ l ∈ J, j ≠ l → Disjoint (Tz (nxt j)) (Tz (nxt l)) :=
    fun j hj l hl hjl => Finset.disjoint_left.mpr fun g hgj hgl => by
      have hgn := (Finset.mem_sdiff.mp hgj).2; have hjne : j.1 ≠ l.1 := Fin.val_ne_of_ne hjl
      exact kill <| incCycle_crossover hc hxY hxn (hzp ▸ j.2) (hzp ▸ l.2) hjne
        (c_only l j.1 (hzp ▸ j.2) hjne)
        (not_C hgn j.1 (hzp ▸ j.2)) (not_C hgn l.1 (hzp ▸ l.2))
        (fun i hi nj _ => c_only j i hi nj) (fun i hi _ nl => c_only l i hi nl)
        (fun i hi _ _ => not_C hgn i hi)
        (hc.2.choose_spec.2.2.2 j.1 (hzp ▸ j.2)).1 (Finset.mem_filter.mp hj).2
        (Finset.mem_filter.mp hl).2 (hc.2.choose_spec.2.2.2 l.1 (hzp ▸ l.2)).1
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp hgj).1)
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp hgl).1)
  have hM4 : ∀ k ∈ H, ∀ j ∈ J, k ≠ j → Disjoint (Tz (nxt k) \ Tx) (Tz (nxt j)) :=
    fun k hk j hj hkj => Finset.disjoint_left.mpr fun g hgk hgj => by
      obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hk).2; obtain ⟨hfx, hfk⟩ := Finset.mem_inter.mp hf
      obtain ⟨hgk', hgx⟩ := Finset.mem_sdiff.mp hgk; have hfg : f ≠ g := fun e => hgx (e ▸ hfx)
      have hfn := (Finset.mem_sdiff.mp hfx).2; have hgn := (Finset.mem_sdiff.mp hgj).2
      exact kill <| incCycle_crossover hc hxY hxn (hzp ▸ k.2) (hzp ▸ j.2)
        (Fin.val_ne_of_ne hkj) (not_C hfn j.1 (hzp ▸ j.2)).symm hfg (not_C hgn j.1 (hzp ▸ j.2))
        (fun i hi _ _ => not_C hfn i hi) (fun i hi _ nj => c_only j i hi nj)
        (fun i hi _ _ => not_C hgn i hi)
        (Finset.mem_sdiff.mp hfk).1 (Finset.mem_sdiff.mp hfx).1
        (Finset.mem_filter.mp hj).2 (hc.2.choose_spec.2.2.2 j.1 (hzp ▸ j.2)).1
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp hgk').1)
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp hgj).1)
  have hM40 : ∀ k ∈ H, ∀ l ∈ H, k ≠ l → 2 ≤ ((Tx ∩ Tz k) ∪ (Tx ∩ Tz l)).card →
      Disjoint (Tz (nxt k) \ Tx) (Tz (nxt l) \ Tx) :=
    fun k hk l hl hkl h2 => Finset.disjoint_left.mpr fun g hgk hgl => by
      obtain ⟨f₁, hf₁, f₂, hf₂, h12⟩ := pick_two_distinct
        (Finset.mem_filter.mp hk).2 (Finset.mem_filter.mp hl).2 h2
      obtain ⟨h1x, h1k⟩ := Finset.mem_inter.mp hf₁; obtain ⟨h2x, h2l⟩ := Finset.mem_inter.mp hf₂
      obtain ⟨hgk', hgx⟩ := Finset.mem_sdiff.mp hgk; have h1n := (Finset.mem_sdiff.mp h1x).2
      have h2n := (Finset.mem_sdiff.mp h2x).2; have hgn := (Finset.mem_sdiff.mp hgk').2
      exact kill <| incCycle_crossover hc hxY hxn (hzp ▸ k.2) (hzp ▸ l.2)
        (Fin.val_ne_of_ne hkl) h12 (by rintro rfl; exact hgx h1x) (by rintro rfl; exact hgx h2x)
        (fun i hi _ _ => not_C h1n i hi) (fun i hi _ _ => not_C h2n i hi)
        (fun i hi _ _ => not_C hgn i hi)
        (Finset.mem_sdiff.mp h1k).1 (Finset.mem_sdiff.mp h1x).1
        (Finset.mem_sdiff.mp h2x).1 (Finset.mem_sdiff.mp h2l).1
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp hgk').1)
        (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hgl).1).1)
  have hM5 : ∀ k ∈ H, ∀ j ∈ J, k ≠ j → t + 1 ≤ (Tz (nxt j)).card := fun k hk j hj hkj => by
    by_contra hlt
    have heq : (Tz (nxt j)).card = t := by have := hTz_ge (nxt j); omega
    have hck := hTz_full (nxt j) heq k.1 (hzp ▸ k.2); obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hk).2
    obtain ⟨hfx, hfk⟩ := Finset.mem_inter.mp hf; have hfn := (Finset.mem_sdiff.mp hfx).2
    have hkjv : k.1 ≠ j.1 := Fin.val_ne_of_ne hkj
    exact kill <| incCycle_crossover hc hxY hxn (hzp ▸ k.2) (hzp ▸ j.2) hkjv
      (not_C hfn j.1 (hzp ▸ j.2)).symm (not_C hfn k.1 (hzp ▸ k.2)).symm
      (c_only k j.1 (hzp ▸ j.2) hkjv.symm)
      (fun i hi _ _ => not_C hfn i hi) (fun i hi _ nj => c_only j i hi nj)
      (fun i hi nk _ => c_only k i hi nk)
      (Finset.mem_sdiff.mp hfk).1 (Finset.mem_sdiff.mp hfx).1
      (Finset.mem_filter.mp hj).2 (hc.2.choose_spec.2.2.2 j.1 (hzp ▸ j.2)).1
      (hc.2.choose_spec.2.2.2 k.1 (hzp ▸ k.2)).2 (by simpa [nxt, hzp] using hck)
  have hM7 : ∀ j₁ ∈ J, ∀ j₂ ∈ J, j₁ ≠ j₂ → (Tz (nxt j₁)).card = t →
      ∀ k : Fin p, k ≠ nxt j₂ → Disjoint (Tz k) (Tz (nxt j₂)) :=
    fun j₁ hj₁ j₂ hj₂ h12 ht_eq k hk2 => by
      by_cases hk1 : k = nxt j₁
      · subst hk1; exact hM3 j₁ hj₁ j₂ hj₂ h12
      · refine Finset.disjoint_left.mpr fun g hgk hgj2 => kill <|
          incCycle_free_shift hc hxY hxn (hzp ▸ j₁.2) (hzp ▸ j₂.2) (hzp ▸ k.2)
            (Fin.val_ne_of_ne h12)
            (fun e => hk1 (Fin.ext (by simpa [nxt, hzp] using e)))
            (fun e => hk2 (Fin.ext (by simpa [nxt, hzp] using e)))
            (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
            (fun i hi => by simpa [nxt, hzp] using hTz_full (nxt j₁) ht_eq i hi)
            (fun m => (Finset.mem_sdiff.mp hgk).2 (List.mem_toFinset.mpr m))
            (Finset.mem_sdiff.mp hgk).1
            (by simpa [nxt, hzp] using (Finset.mem_sdiff.mp hgj2).1)
  rcases Nat.eq_zero_or_pos s with hs0 | hspos
  · have hTx_S : Tx = S x := Finset.sdiff_eq_self_iff_disjoint.mpr
      (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (hs_eq ▸ hs0)))
    have hT0_eq : Tx ∩ Tz i0 = S x ∩ α := by
      ext d; simp only [Tx, Tz, i0, hz0, hTx_S, Finset.mem_inter, Finset.mem_sdiff]
      exact ⟨fun ⟨a, b, _⟩ => ⟨a, b⟩, fun ⟨a, b⟩ =>
        ⟨a, b, (Finset.mem_sdiff.mp (hTx_S.symm ▸ a)).2⟩⟩
    rcases hx_mode with hx1a | hall_a2
    · obtain ⟨ax, haxα, hxeq⟩ := one_alpha_eq x hxB hxq hx1a
      have hax0 : ax ∈ Tx ∩ Tz i0 := hT0_eq.symm ▸ Finset.mem_inter.mpr
        ⟨hxeq ▸ Finset.mem_insert_self _ _, haxα⟩
      have h1ne : (1 : ℕ) ≠ p - 1 := by omega
      by_cases hb1 : b ≠ 1
      · obtain ⟨d, hd⟩ := hoth_β _ (hz_oth 1 (by omega) (by omega) hb1.symm)
        obtain ⟨hd1, hdβ⟩ := Finset.mem_inter.mp hd
        have hdx : d ∈ Tx := hTx_S.symm ▸ hxeq ▸ Finset.mem_insert_of_mem hdβ
        have hd1T : d ∈ Tx ∩ Tz (nxt i0) := Finset.mem_inter.mpr ⟨hdx,
          Finset.mem_sdiff.mpr ⟨by simpa [nxt, i0, Nat.mod_eq_of_lt (by omega : 1 < p)] using hd1,
            (Finset.mem_sdiff.mp hdx).2⟩⟩
        exact hM2 i0 (by rintro rfl; exact Finset.disjoint_left.mp hαβ haxα hdβ) hax0 hd1T
      · have hbp : p - 1 ≠ b := by omega
        obtain ⟨d, hd⟩ := hoth_β _ (hz_oth (p - 1) (by omega) (by omega) hbp)
        obtain ⟨hdp, hdβ⟩ := Finset.mem_inter.mp hd
        have hdx : d ∈ Tx := hTx_S.symm ▸ hxeq ▸ Finset.mem_insert_of_mem hdβ
        let ip : Fin p := ⟨p - 1, by omega⟩
        have hip_nxt : nxt ip = i0 := Fin.ext (by
          simp [nxt, ip, i0, show p - 1 + 1 = p by omega])
        exact hM2 ip (by rintro rfl; exact Finset.disjoint_left.mp hαβ haxα hdβ)
          (Finset.mem_inter.mpr ⟨hdx, Finset.mem_sdiff.mpr ⟨hdp, (Finset.mem_sdiff.mp hdx).2⟩⟩)
          (hip_nxt.symm ▸ hax0)
    · have h0_2 : 2 ≤ (Tx ∩ Tz i0).card := hT0_eq.symm ▸ hall_a2 x hx_oth
      obtain ⟨a₁, ha₁, a₂, ha₂, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Tx ∩ Tz i0).card)
      have h0H : i0 ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, a₁, ha₁⟩
      have h1_dj : Disjoint Tx (Tz (nxt i0)) := Finset.disjoint_left.mpr fun f hfx hf1 => by
        by_cases ef : f = a₁
        · subst ef; exact hM2 i0 h12.symm ha₂ (Finset.mem_inter.mpr ⟨hfx, hf1⟩)
        · exact hM2 i0 (Ne.symm ef) ha₁ (Finset.mem_inter.mpr ⟨hfx, hf1⟩)
      have hp_notH : (⟨p - 1, by omega⟩ : Fin p) ∉ H := fun hpH => by
        obtain ⟨f, hf⟩ := (Finset.mem_filter.mp hpH).2
        have en : nxt ⟨p - 1, by omega⟩ = i0 := Fin.ext (by
          simp [nxt, i0, show p - 1 + 1 = p by omega])
        by_cases ef : f = a₁
        · subst ef; exact hM2 ⟨p - 1, by omega⟩ h12 hf (en.symm ▸ ha₂)
        · exact hM2 ⟨p - 1, by omega⟩ ef hf (en.symm ▸ ha₁)
      have hbH : ib ∈ H := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pos.mp <| by
        have h1 := Finset.card_union_add_card_inter Tx (Tz ib)
        have h2 := (Finset.card_le_card (Finset.union_subset hTx_sub (hTz_sub ib))).trans hBC.le
        omega⟩
      have stepH : ∀ k ∈ H, k ≠ i0 → nxt k ∈ H := fun k hk hk0 => by
        have h2u : 2 ≤ ((Tx ∩ Tz i0) ∪ (Tx ∩ Tz k)).card :=
          h0_2.trans (Finset.card_le_card Finset.subset_union_left)
        have hdj0k := hM40 i0 h0H k hk hk0.symm h2u
        have hU0 : Tz (nxt i0) \ Tx = Tz (nxt i0) :=
          Finset.sdiff_eq_self_iff_disjoint.mpr h1_dj.symm
        rw [hU0] at hdj0k
        have hsum : Tx.card + (Tz (nxt i0)).card + (Tz (nxt k) \ Tx).card ≤ q + t := by
          have hd1 : Disjoint Tx (Tz (nxt i0) ∪ (Tz (nxt k) \ Tx)) :=
            Finset.disjoint_union_right.mpr ⟨h1_dj, disjoint_sdiff_self_right⟩
          have hsub3 : Tx ∪ (Tz (nxt i0) ∪ (Tz (nxt k) \ Tx)) ⊆ B \ C :=
            Finset.union_subset hTx_sub (Finset.union_subset (hTz_sub (nxt i0))
              (Finset.sdiff_subset.trans (hTz_sub (nxt k))))
          have hle := (Finset.card_le_card hsub3).trans hBC.le
          rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdj0k,
            ← Nat.add_assoc] at hle; exact hle
        have := hTz_ge (nxt i0); have h0c : (Tz (nxt k) \ Tx).card = 0 := by omega
        have hsub' : Tz (nxt k) ⊆ Tx := Finset.sdiff_eq_empty_iff_subset.mp
          (Finset.card_eq_zero.mp h0c)
        obtain ⟨d, hd⟩ := Finset.card_pos.mp
          (show 0 < (Tz (nxt k)).card by have := hTz_ge (nxt k); omega)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, Finset.mem_inter.mpr ⟨hsub' hd, hd⟩⟩
      have walk : ∀ (d : ℕ) (hle : b + d ≤ p - 1), (⟨b + d, by omega⟩ : Fin p) ∈ H := by
        intro d; induction d with
        | zero => intro _; simpa [ib] using hbH
        | succ d ih' =>
          intro hle
          have hsn := stepH _ (ih' (by omega)) fun e => by
            have h : b + d = 0 := Fin.mk.inj e; omega
          have en : nxt ⟨b + d, by omega⟩ = ⟨b + (d + 1), by omega⟩ := Fin.ext (by
            simp [nxt, Nat.mod_eq_of_lt (by omega : b + d + 1 < p)]; omega)
          rwa [en] at hsn
      have hfin := walk (p - 1 - b) (by omega)
      have efin : (⟨b + (p - 1 - b), by omega⟩ : Fin p) = ⟨p - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      exact hp_notH (efin ▸ hfin)
  · rcases eq_or_lt_of_le (show 1 ≤ s by omega) with hs1 | hs2
    · obtain ⟨j₀, hj₀eq⟩ := Finset.card_eq_one.mp hs1.symm
      have hj₀J : j₀ ∈ J := hj₀eq ▸ Finset.mem_singleton_self j₀
      have hHn : H.Nonempty := by
        by_cases h0H : i0 ∈ H
        · exact ⟨i0, h0H⟩
        · have hdj0 : Disjoint Tx (Tz i0) := Finset.not_nonempty_iff_eq_empty.mp
            (fun g => h0H (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g⟩)) |>
            Finset.disjoint_iff_inter_eq_empty.mpr
          have hsub_a : S x ∩ α ⊆ S x ∩ C := fun d hd => by
            obtain ⟨hdx, hdα⟩ := Finset.mem_inter.mp hd
            refine Finset.mem_inter.mpr ⟨hdx, ?_⟩
            by_contra hdC
            exact Finset.disjoint_left.mp hdj0 (Finset.mem_sdiff.mpr ⟨hdx, hdC⟩)
              (Finset.mem_sdiff.mpr ⟨hz0.symm ▸ hdα, hdC⟩)
          have hxa1 : (S x ∩ α).card ≤ 1 :=
            (Finset.card_le_card hsub_a).trans (by rw [← hs_eq]; omega)
          obtain ⟨ax, haxα, hxeq⟩ := one_alpha_eq x hxB hxq hxa1
          have hax_eq : ax = cs[j₀.1]'(hclp ▸ j₀.2) := by
            have haxC : ax ∈ S x ∩ C := hsub_a (Finset.mem_inter.mpr
              ⟨hxeq ▸ Finset.mem_insert_self _ _, haxα⟩)
            obtain ⟨m, hm, em⟩ := List.getElem_of_mem (List.mem_toFinset.mp
              (Finset.mem_inter.mp haxC).2)
            have hmJ : (⟨m, hclp ▸ hm⟩ : Fin p) ∈ J := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, em ▸ (Finset.mem_inter.mp haxC).1⟩
            have := Finset.mem_singleton.mp (hj₀eq ▸ hmJ)
            exact em.symm.trans (by have := congrArg Fin.val this; congr 1)
          have hβTx : β ⊆ Tx := fun d hd => Finset.mem_sdiff.mpr
            ⟨hxeq ▸ Finset.mem_insert_of_mem hd, fun hdC => by
              obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem (List.mem_toFinset.mp hdC)
              have hmJ : (⟨m, hclp ▸ hm⟩ : Fin p) ∈ J := Finset.mem_filter.mpr
                ⟨Finset.mem_univ _, hxeq ▸ Finset.mem_insert_of_mem hd⟩
              have em : m = j₀.1 := congrArg Fin.val (Finset.mem_singleton.mp (hj₀eq ▸ hmJ))
              subst em; exact Finset.disjoint_left.mp hαβ haxα (hax_eq ▸ hd)⟩
          obtain ⟨i, hi⟩ := Finset.card_pos.mp
            (show 0 < ((Finset.univ.erase i0).erase ib).card by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi0_ne_ib.symm,
                    Finset.mem_univ _⟩), Finset.card_erase_of_mem (Finset.mem_univ _),
                Finset.card_fin]; omega)
          have hib : i ≠ ib := (Finset.mem_erase.mp hi).1
          have hi0 : i ≠ i0 := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hi)).1
          obtain ⟨d, hd⟩ :=
            hoth_β _ (hz_oth i.1 i.2 (Fin.val_ne_of_ne hi0) (Fin.val_ne_of_ne hib))
          obtain ⟨hdi, hdβ⟩ := Finset.mem_inter.mp hd
          exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, d, Finset.mem_inter.mpr
            ⟨hβTx hdβ, Finset.mem_sdiff.mpr ⟨hdi, (Finset.mem_sdiff.mp (hβTx hdβ)).2⟩⟩⟩⟩
      obtain ⟨k₀, hk₀H⟩ := hHn
      have hj₀_notH : j₀ ∉ H := fun g =>
        let ⟨d, hd⟩ := (Finset.mem_filter.mp g).2
        Finset.disjoint_left.mp (hM1 j₀ hj₀J).2 (Finset.mem_inter.mp hd).1
          (Finset.mem_inter.mp hd).2
      have hex_edge : ∀ d : ℕ, (⟨(k₀.1 + d) % p, Nat.mod_lt _ (by omega)⟩ : Fin p) ∉ H →
          ∃ k₁ ∈ H, nxt k₁ ∉ H := fun d => by
        induction d with
        | zero => intro hn; exact (hn (by simpa [Nat.mod_eq_of_lt k₀.2] using hk₀H)).elim
        | succ d ih' =>
          intro hn; let cur : Fin p := ⟨(k₀.1 + d) % p, Nat.mod_lt _ (by omega)⟩
          by_cases hcH : cur ∈ H
          · refine ⟨cur, hcH, ?_⟩
            have en : nxt cur = ⟨(k₀.1 + (d + 1)) % p, Nat.mod_lt _ (by omega)⟩ := Fin.ext (by
              simp [nxt, cur, Nat.mod_add_mod, Nat.add_assoc])
            rwa [en]
          · exact ih' hcH
      obtain ⟨k₁, hk₁H, hk₁n⟩ := hex_edge (cycDist p k₀.1 j₀.1)
        (by simpa [add_cycDist_mod k₀.2 j₀.2] using hj₀_notH)
      have hk1_ne : k₁ ≠ j₀ := fun e => hj₀_notH (e ▸ hk₁H)
      have hdj_k1 : Disjoint Tx (Tz (nxt k₁)) := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp fun g =>
          hk₁n (Finset.mem_filter.mpr ⟨Finset.mem_univ _, g⟩))
      have hdj_4 := hM4 k₁ hk₁H j₀ hj₀J hk1_ne
      rw [Finset.sdiff_eq_self_iff_disjoint.mpr hdj_k1.symm] at hdj_4
      have hsum : Tx.card + (Tz (nxt k₁)).card + (Tz (nxt j₀)).card ≤ q + t := by
        have hd1 : Disjoint Tx (Tz (nxt k₁) ∪ Tz (nxt j₀)) :=
          Finset.disjoint_union_right.mpr ⟨hdj_k1, (hM1 j₀ hj₀J).1⟩
        have hle := (Finset.card_le_card (Finset.union_subset hTx_sub
          (Finset.union_subset (hTz_sub (nxt k₁)) (hTz_sub (nxt j₀))))).trans hBC.le
        rw [Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hdj_4,
          ← Nat.add_assoc] at hle; exact hle
      have := hM5 k₁ hk₁H j₀ hj₀J hk1_ne; have := hTz_ge (nxt k₁)
      omega
    · exact two_large_s2_absurd (H := H) ht1 nxt i0 ib (fun e => hb_ne0 (Fin.mk.inj e).symm)
        hBC hTx_sub hTz_sub hTz_ge hT0_ge hTb_ge
        (fun k d hd hdx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, d,
          Finset.mem_inter.mpr ⟨hdx, hd⟩⟩)
        (by omega) (by omega) hM1 hM3 hM5 hM7

private lemma halfDensity_two_large_hamiltonCycle {U D : Type*} [DecidableEq D]
    {B : Finset D} {S : U → Finset D} {q : ℕ} {y₁ y₂ : U} (hy12 : y₁ ≠ y₂)
    (hB : B.card = 2 * q) (hy1B : S y₁ ⊆ B) (hy1c : (S y₁).card = q + 1)
    (hy2c : q + 1 ≤ (S y₂).card) :
    ∀ (r : ℕ) (Y : Finset U), 3 ≤ r → r ≤ q → Y.card = r → y₁ ∈ Y → y₂ ∈ Y →
      (∀ y ∈ Y, S y ⊆ B ∧ q ≤ (S y).card) →
      (∃ zs cs, IsIncCycle Y S zs cs ∧ zs.length = r) ∨
        ∃ a₀ ∈ S y₁, S y₂ ⊆ S y₁ ∧ (∃ y ∈ Y, S y = insert a₀ (B \ S y₁)) ∧
          ∀ y ∈ Y, S y ⊆ S y₁ ∨ S y = insert a₀ (B \ S y₁) := by
  suffices h : ∀ [DecidableEq U], _ from @h (Classical.typeDecidableEq U); intro _
  set α := S y₁; set β := B \ α
  have hβc : β.card = q - 1 := by
    have h1 := Finset.card_sdiff_add_card_inter B α
    change β.card + (B ∩ α).card = B.card at h1
    rw [Finset.inter_eq_right.mpr hy1B, hB, hy1c] at h1; omega
  have hαβ : Disjoint α β := disjoint_sdiff_self_right
  have hBpart : α ∪ β = B := Finset.union_sdiff_of_subset hy1B
  have s_split : ∀ y, S y ⊆ B → (S y ∩ α).card + (S y ∩ β).card = (S y).card := fun y hy => by
    have hd : Disjoint (S y ∩ α) (S y ∩ β) := Finset.disjoint_left.mpr fun d h1 h2 =>
      Finset.disjoint_left.mp hαβ (Finset.mem_inter.mp h1).2 (Finset.mem_inter.mp h2).2
    rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left, hBpart,
      Finset.inter_eq_left.mpr hy]
  have one_alpha_eq : ∀ y, S y ⊆ B → q ≤ (S y).card → (S y ∩ α).card ≤ 1 →
      ∃ a₀ ∈ α, S y = insert a₀ β := fun y hyB hyq hle1 => by
    have hsp := s_split y hyB
    have hβle := Finset.card_le_card (Finset.inter_subset_right (s₁ := S y) (s₂ := β))
    have hq1 : 1 ≤ q := by have := (Finset.card_le_card hy1B).trans hB.le; omega
    have hc1 : (S y ∩ α).card = 1 := by omega
    have hcβ : (S y ∩ β).card = β.card := by omega
    obtain ⟨a₀, ha₀⟩ := Finset.card_eq_one.mp hc1
    have ha₀α : a₀ ∈ α := (Finset.mem_inter.mp (ha₀ ▸ Finset.mem_singleton_self a₀)).2
    have hβeq : S y ∩ β = β := Finset.eq_of_subset_of_card_le Finset.inter_subset_right hcβ.ge
    refine ⟨a₀, ha₀α, ?_⟩
    have hun : S y = (S y ∩ α) ∪ (S y ∩ β) := by
      rw [← Finset.inter_union_distrib_left, hBpart, Finset.inter_eq_left.mpr hyB]
    rw [hun, ha₀, hβeq, Finset.singleton_union]
  have inter_pos : ∀ x y, S x ⊆ B → S y ⊆ B → 2 * q < (S x).card + (S y).card →
      (S x ∩ S y).Nonempty := fun x y hx hy hgt => Finset.card_pos.mp <| by
    have h1 := Finset.card_union_add_card_inter (S x) (S y)
    have h2 := Finset.card_le_card (Finset.union_subset hx hy); omega
  have mk3 : ∀ (z : U) (Y : Finset U) (c₀ c₁ c₂ : D),
      y₁ ∈ Y → y₂ ∈ Y → z ∈ Y → z ≠ y₁ → z ≠ y₂ →
      c₀ ≠ c₁ → c₀ ≠ c₂ → c₁ ≠ c₂ →
      c₀ ∈ α → c₀ ∈ S y₂ → c₁ ∈ S y₂ → c₁ ∈ S z → c₂ ∈ S z → c₂ ∈ α →
      IsIncCycle Y S [y₁, y₂, z] [c₀, c₁, c₂] :=
    fun z Y c₀ c₁ c₂ h1 h2 hz z1 z2 n01 n02 n12 a0 b0 a1 b1 a2 b2 =>
      ⟨by simp, by simp, by simp [hy12, z1.symm, z2.symm], by simp [n01, n02, n12],
       fun u hu => (List.mem_cons.mp hu).elim (· ▸ h1) fun g =>
         (List.mem_cons.mp g).elim (· ▸ h2) fun g' => (List.mem_singleton.mp g') ▸ hz,
       fun i hi => by
         simp only [List.length_cons, List.length_nil] at hi
         rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2) with rfl | rfl | rfl
         · exact ⟨a0, b0⟩
         · exact ⟨a1, b1⟩
         · exact ⟨a2, by simpa using b2⟩⟩
  intro r
  induction r with
  | zero => intro _ h; omega
  | succ p ih =>
    intro Y hr hq hYc hy₁Y hy₂Y hSY; have hy2B : S y₂ ⊆ B := (hSY y₂ hy₂Y).1
    have hy2_a2 : 2 ≤ (S y₂ ∩ α).card := by
      have := s_split y₂ hy2B
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := S y₂) (s₂ := β)); omega
    rcases eq_or_lt_of_le hr with hr3 | hr4
    · have ep : p = 2 := by omega
      subst ep
      have hrem : ((Y.erase y₁).erase y₂).card = 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy₂Y⟩),
          Finset.card_erase_of_mem hy₁Y, hYc]
      obtain ⟨z, hze⟩ := Finset.card_eq_one.mp hrem
      have hz_mem : z ∈ (Y.erase y₁).erase y₂ := hze ▸ Finset.mem_singleton_self z
      have hz2 : z ≠ y₂ := (Finset.mem_erase.mp hz_mem).1
      have hz1 : z ≠ y₁ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hz_mem)).1
      have hzY : z ∈ Y := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz_mem)
      obtain ⟨hzB, hzq⟩ := hSY z hzY; by_cases hzα : S z ⊆ α
      · obtain ⟨c₁, hc₁⟩ := inter_pos y₂ z hy2B hzB (by omega)
        obtain ⟨hc₁2, hc₁z⟩ := Finset.mem_inter.mp hc₁
        obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp
          (show 0 < ((S y₂ ∩ α).erase c₁).card by
            by_cases hm : c₁ ∈ S y₂ ∩ α
            · rw [Finset.card_erase_of_mem hm]; omega
            · rw [Finset.erase_eq_of_notMem hm]; omega)
        obtain ⟨hc₀1, hc₀m⟩ := Finset.mem_erase.mp hc₀
        obtain ⟨c₂, hc₂⟩ := Finset.card_pos.mp
          (show 0 < ((S z).erase c₀ |>.erase c₁).card by
            have h1 := Finset.pred_card_le_card_erase (s := (S z).erase c₀) (a := c₁)
            have h2 := Finset.pred_card_le_card_erase (s := S z) (a := c₀)
            omega)
        have hc₂1 : c₂ ≠ c₁ := (Finset.mem_erase.mp hc₂).1
        have hc₂0 : c₂ ≠ c₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase hc₂)).1
        have hc₂z : c₂ ∈ S z := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hc₂)
        exact .inl ⟨[y₁, y₂, z], [c₀, c₁, c₂], mk3 z Y c₀ c₁ c₂ hy₁Y hy₂Y hzY hz1 hz2
          hc₀1 hc₂0.symm hc₂1.symm (Finset.mem_inter.mp hc₀m).2 (Finset.mem_inter.mp hc₀m).1
          hc₁2 hc₁z hc₂z (hzα hc₂z), rfl⟩
      · have hzβ : (S z ∩ β).Nonempty := by
          obtain ⟨d, hdz, hdα⟩ := Finset.not_subset.mp hzα
          exact ⟨d, Finset.mem_inter.mpr ⟨hdz, Finset.mem_sdiff.mpr ⟨hzB hdz, hdα⟩⟩⟩
        by_cases hza2 : 2 ≤ (S z ∩ α).card
        · obtain ⟨c₁, hc₁⟩ := inter_pos y₂ z hy2B hzB (by omega)
          obtain ⟨hc₁2, hc₁z⟩ := Finset.mem_inter.mp hc₁; let P := (S y₂ ∩ α).erase c₁
          let Q := (S z ∩ α).erase c₁
          have hPn : P.Nonempty := Finset.card_pos.mp (by
            by_cases hm : c₁ ∈ S y₂ ∩ α
            · dsimp only [P]; rw [Finset.card_erase_of_mem hm]; omega
            · dsimp only [P]; rw [Finset.erase_eq_of_notMem hm]; omega)
          have hQn : Q.Nonempty := Finset.card_pos.mp (by
            by_cases hm : c₁ ∈ S z ∩ α
            · dsimp only [Q]; rw [Finset.card_erase_of_mem hm]; omega
            · dsimp only [Q]; rw [Finset.erase_eq_of_notMem hm]; omega)
          by_cases hPQ2 : 2 ≤ (P ∪ Q).card
          · obtain ⟨c₀, hc₀, c₂, hc₂, h02⟩ := pick_two_distinct hPn hQn hPQ2
            obtain ⟨n01, m0⟩ := Finset.mem_erase.mp hc₀; obtain ⟨n21, m2⟩ := Finset.mem_erase.mp hc₂
            exact .inl ⟨[y₁, y₂, z], [c₀, c₁, c₂], mk3 z Y c₀ c₁ c₂ hy₁Y hy₂Y hzY hz1 hz2
              n01 h02 n21.symm (Finset.mem_inter.mp m0).2 (Finset.mem_inter.mp m0).1 hc₁2 hc₁z
              (Finset.mem_inter.mp m2).1 (Finset.mem_inter.mp m2).2, rfl⟩
          · have hPpos : 0 < P.card := Finset.Nonempty.card_pos hPn
            obtain ⟨a₁, ha₁⟩ := hPn
            have hPc_le := Finset.card_le_card (Finset.subset_union_left (s₁ := P) (s₂ := Q))
            have hP1 : (P ∪ Q).card = 1 := by omega
            have hPc : P.card = 1 := by omega
            have hc₁α : c₁ ∈ α := by
              by_contra hn
              have : P = S y₂ ∩ α := Finset.erase_eq_of_notMem
                (fun g => hn (Finset.mem_inter.mp g).2)
              rw [this] at hPc; omega
            have ha₁Q : a₁ ∈ Q := by
              obtain ⟨u, hu⟩ := Finset.card_eq_one.mp hP1
              have eu : a₁ = u := Finset.mem_singleton.mp
                (hu ▸ Finset.mem_union_left Q ha₁)
              obtain ⟨v, hv⟩ := hQn
              have ev : v = u := Finset.mem_singleton.mp
                (hu ▸ Finset.mem_union_right P hv)
              exact (eu.trans ev.symm) ▸ hv
            have h2a_eq : (S y₂ ∩ α).card = 2 := by
              have := Finset.card_erase_add_one (Finset.mem_inter.mpr ⟨hc₁2, hc₁α⟩)
              change P.card + 1 = (S y₂ ∩ α).card at this; omega
            have h2β_full : β ⊆ S y₂ := by
              have hsp := s_split y₂ hy2B
              have : S y₂ ∩ β = β := Finset.eq_of_subset_of_card_le Finset.inter_subset_right
                (by omega)
              exact fun d hd => (Finset.mem_inter.mp (this.symm ▸ hd)).1
            obtain ⟨b₀, hb₀⟩ := hzβ; obtain ⟨hb₀z, hb₀β⟩ := Finset.mem_inter.mp hb₀
            have hne_cb : c₁ ≠ b₀ := fun e => Finset.disjoint_left.mp hαβ hc₁α (e ▸ hb₀β)
            have ha₁α : a₁ ∈ α := (Finset.mem_inter.mp (Finset.mem_of_mem_erase ha₁)).2
            have hne_ab : a₁ ≠ b₀ := fun e => Finset.disjoint_left.mp hαβ ha₁α (e ▸ hb₀β)
            exact .inl ⟨[y₁, y₂, z], [c₁, b₀, a₁], mk3 z Y c₁ b₀ a₁ hy₁Y hy₂Y hzY hz1 hz2
              hne_cb (Finset.mem_erase.mp ha₁).1.symm hne_ab.symm hc₁α hc₁2 (h2β_full hb₀β) hb₀z
              (Finset.mem_inter.mp (Finset.mem_of_mem_erase ha₁Q)).1 ha₁α, rfl⟩
        · obtain ⟨a₀, ha₀α, hzeq⟩ := one_alpha_eq z hzB hzq (by omega)
          by_cases hy2α : S y₂ ⊆ α
          · refine .inr ⟨a₀, ha₀α, hy2α, ⟨z, hzY, hzeq⟩, fun y hy => ?_⟩
            by_cases e1 : y = y₁
            · exact .inl (e1 ▸ fun _ h => h)
            · by_cases e2 : y = y₂
              · exact .inl (e2 ▸ hy2α)
              · have : y = z := Finset.mem_singleton.mp
                  (hze ▸ Finset.mem_erase.mpr ⟨e2, Finset.mem_erase.mpr ⟨e1, hy⟩⟩)
                exact .inr (this ▸ hzeq)
          · obtain ⟨b₀, hb₀2, hb₀n⟩ := Finset.not_subset.mp hy2α
            have hb₀β : b₀ ∈ β := Finset.mem_sdiff.mpr ⟨hy2B hb₀2, hb₀n⟩
            obtain ⟨a₁, ha₁⟩ := Finset.card_pos.mp
              (show 0 < ((S y₂ ∩ α).erase a₀).card by
                have := Finset.pred_card_le_card_erase (s := S y₂ ∩ α) (a := a₀); omega)
            obtain ⟨na10, ma1⟩ := Finset.mem_erase.mp ha₁; have ha₁α := (Finset.mem_inter.mp ma1).2
            exact .inl ⟨[y₁, y₂, z], [a₁, b₀, a₀], mk3 z Y a₁ b₀ a₀ hy₁Y hy₂Y hzY hz1 hz2
              (fun e => hb₀n (e ▸ ha₁α)) na10 (fun e => hb₀n (e ▸ ha₀α))
              ha₁α (Finset.mem_inter.mp ma1).1 hb₀2 (hzeq ▸ Finset.mem_insert_of_mem hb₀β)
              (hzeq ▸ Finset.mem_insert_self a₀ β) ha₀α, rfl⟩
    have hp3 : 3 ≤ p := by omega
    let others : Finset U := (Y.erase y₁).erase y₂
    have hoth_c : others.card = p - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hy12.symm, hy₂Y⟩),
        Finset.card_erase_of_mem hy₁Y, hYc]; omega
    have hoth_mem : ∀ {x}, x ∈ others ↔ x ∈ Y ∧ x ≠ y₁ ∧ x ≠ y₂ := fun {x} => by
      simp only [others, Finset.mem_erase]
      exact ⟨fun ⟨a, b, c⟩ => ⟨c, b, a⟩, fun ⟨c, b, a⟩ => ⟨a, b, c⟩⟩
    have lift_ih : ∀ x ∈ others,
        (∃ zs cs, IsIncCycle (Y.erase x) S zs cs ∧ zs.length = p) ∨
          ∃ a₀ ∈ α, S y₂ ⊆ α ∧ (∃ y ∈ Y.erase x, S y = insert a₀ β) ∧
            ∀ y ∈ Y.erase x, S y ⊆ α ∨ S y = insert a₀ β := fun x hx => by
      obtain ⟨hxY, hx1, hx2⟩ := hoth_mem.mp hx
      exact ih (Y.erase x) hp3 (by omega) (by rw [Finset.card_erase_of_mem hxY, hYc]; rfl)
        (Finset.mem_erase.mpr ⟨hx1.symm, hy₁Y⟩) (Finset.mem_erase.mpr ⟨hx2.symm, hy₂Y⟩)
        (fun y hy => hSY y (Finset.mem_of_mem_erase hy))
    have cyc_mono : ∀ {x} {zs cs}, IsIncCycle (Y.erase x) S zs cs →
        IsIncCycle Y S zs cs ∧ x ∉ zs := fun hc =>
      ⟨⟨hc.1, hc.2.choose, hc.2.choose_spec.1, hc.2.choose_spec.2.1,
        fun z hz => Finset.mem_of_mem_erase (hc.2.choose_spec.2.2.1 z hz), hc.2.choose_spec.2.2.2⟩,
       fun g => (Finset.mem_erase.mp (hc.2.choose_spec.2.2.1 _ g)).1 rfl⟩
    have mem_of_full : ∀ {x} {zs cs}, IsIncCycle (Y.erase x) S zs cs → zs.length = p →
        x ∈ Y → ∀ y ∈ Y.erase x, y ∈ zs := fun {x zs _} hc hl hxY' y hy => by
      have heq : zs.toFinset = Y.erase x := Finset.eq_of_subset_of_card_le
        (fun z hz => hc.2.choose_spec.2.2.1 z (List.mem_toFinset.mp hz))
        (by rw [List.toFinset_card_of_nodup hc.2.choose_spec.1, hl,
              Finset.card_erase_of_mem hxY', hYc]; omega)
      exact List.mem_toFinset.mp (heq.symm ▸ hy)
    by_cases hcase1 : ∃ x ∈ others, S x ⊆ α
    · obtain ⟨x, hx, hxα⟩ := hcase1
      obtain ⟨hxY, hx1, hx2⟩ := hoth_mem.mp hx
      rcases lift_ih x hx with ⟨zs₀, cs₀, hc₀, hl₀⟩ | ⟨a₀, ha₀, hy2α, ⟨w, hw, hweq⟩, hall⟩
      · have hy₁z : y₁ ∈ zs₀ := mem_of_full hc₀ hl₀ hxY y₁ (Finset.mem_erase.mpr ⟨hx1.symm, hy₁Y⟩)
        obtain ⟨zs, cs, hcE, hlenE, hz0E⟩ := isIncCycle_rotate hc₀ hy₁z
        obtain ⟨hcY', hxn'⟩ := cyc_mono hcE; have hzp' : zs.length = p := hlenE.trans hl₀
        have hcl' : cs.length = p := hcY'.2.choose.trans hzp'
        obtain ⟨f, hf⟩ := Finset.card_pos.mp (show 0 < (S x \ cs.toFinset).card by
          have := Finset.card_sdiff_add_card_inter (S x) cs.toFinset
          have := (Finset.card_le_card (Finset.inter_subset_right (s₁ := S x)
            (s₂ := cs.toFinset))).trans
            (by rw [List.toFinset_card_of_nodup hcY'.2.choose_spec.2.1, hcl'])
          have := (hSY x hxY).2; omega)
        obtain ⟨hfx, hfn⟩ := Finset.mem_sdiff.mp hf
        have hfn' : ∀ (i : ℕ) (hi : i < zs.length), cs[i]'(hcY'.2.choose ▸ hi) ≠ f := fun i _ e =>
          hfn (List.mem_toFinset.mpr (e ▸ List.getElem_mem _))
        have h0eq : zs[0]'(by omega) = y₁ := hz0E (by omega)
        have hc0_α : cs[0]'(by omega) ∈ α := by
          have h := (hcY'.2.choose_spec.2.2.2 0 (by omega)).1; rwa [h0eq] at h
        have hcl_α : cs[p - 1]'(by omega) ∈ α := by
          have := (hcY'.2.choose_spec.2.2.2 (p - 1) (by omega)).2
          simp only [hzp', show p - 1 + 1 = p by omega, Nat.mod_self, h0eq] at this; exact this
        have hc0_ne : cs[0]'(by omega) ≠ cs[p - 1]'(by omega) := fun e => by
          have := hcY'.2.choose_spec.2.1.getElem_inj_iff.mp e; omega
        by_cases hc0x : cs[0]'(by omega) ∈ S x
        · obtain ⟨z', c', h', l'⟩ := incCycle_splice_adj hcY' hxY hxn' (j := 0) (by omega)
            (e₁ := f) (e₂ := cs[0]'(by omega)) (hfn' 0 (by omega)).symm
            (fun i hi _ => hfn' i hi)
            (fun i hi ne e => ne (hcY'.2.choose_spec.2.1.getElem_inj_iff.mp e))
            (by rw [h0eq]; exact hxα hfx) hfx hc0x (hcY'.2.choose_spec.2.2.2 0 (by omega)).2
          exact .inl ⟨z', c', h', l'.trans (by omega)⟩
        · have hclx : cs[p - 1]'(by omega) ∈ S x := by
            by_contra hcln
            have hsub' : S x ⊆ (α.erase (cs[0]'(by omega))).erase (cs[p - 1]'(by omega)) :=
              fun d hd => Finset.mem_erase.mpr ⟨fun e => hcln (e ▸ hd),
                Finset.mem_erase.mpr ⟨fun e => hc0x (e ▸ hd), hxα hd⟩⟩
            have hle := Finset.card_le_card hsub'
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc0_ne.symm, hcl_α⟩),
              Finset.card_erase_of_mem hc0_α, hy1c] at hle
            have := (hSY x hxY).2; omega
          obtain ⟨z', c', h', l'⟩ := incCycle_splice_adj hcY' hxY hxn' (j := p - 1) (by omega)
            (e₁ := cs[p - 1]'(by omega)) (e₂ := f) (hfn' (p - 1) (by omega))
            (fun i hi ne e => ne (hcY'.2.choose_spec.2.1.getElem_inj_iff.mp e))
            (fun i hi _ => hfn' i hi)
            (hcY'.2.choose_spec.2.2.2 (p - 1) (by omega)).1 hclx hfx
            (by simp only [hzp', show p - 1 + 1 = p by omega, Nat.mod_self, h0eq]; exact hxα hfx)
          exact .inl ⟨z', c', h', l'.trans (by omega)⟩
      · exact .inr ⟨a₀, ha₀, hy2α, ⟨w, Finset.mem_of_mem_erase hw, hweq⟩, fun y hy =>
          if ey : y = x then .inl (ey ▸ hxα) else hall y (Finset.mem_erase.mpr ⟨ey, hy⟩)⟩
    push Not at hcase1
    have hoth_β : ∀ y ∈ others, (S y ∩ β).Nonempty := fun y hy => by
      obtain ⟨d, hdy, hdα⟩ := Finset.not_subset.mp (hcase1 y hy)
      exact ⟨d, Finset.mem_inter.mpr ⟨hdy, Finset.mem_sdiff.mpr ⟨(hSY y (hoth_mem.mp hy).1).1 hdy,
        hdα⟩⟩⟩
    have hx_choice : ∃ x ∈ others,
        ((S x ∩ α).card ≤ 1) ∨ ∀ y ∈ others, 2 ≤ (S y ∩ α).card := by
      by_cases h1 : ∃ x ∈ others, (S x ∩ α).card ≤ 1
      · obtain ⟨x, hx, hle⟩ := h1; exact ⟨x, hx, .inl hle⟩
      · push Not at h1
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < others.card); exact ⟨x, hx, .inr h1⟩
    obtain ⟨x, hx_oth, hx_mode⟩ := hx_choice; obtain ⟨hxY, hx1, hx2⟩ := hoth_mem.mp hx_oth
    obtain ⟨hxB, hxq⟩ := hSY x hxY
    rcases lift_ih x hx_oth with ⟨zs₀, cs₀, hc₀, hl₀⟩ | ⟨a₀, ha₀, hy2α, ⟨w₀, hw₀, hw₀eq⟩, hall⟩
    swap
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (others.erase x).card by
        rw [Finset.card_erase_of_mem hx_oth]; omega)
      have hw_oth : w ∈ others := Finset.mem_of_mem_erase hw
      have hall_oth : ∀ u ∈ others.erase x, S u = insert a₀ β := fun u hu =>
        (hall u (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hu).1,
          (hoth_mem.mp (Finset.mem_of_mem_erase hu)).1⟩)).resolve_left
          (hcase1 u (Finset.mem_of_mem_erase hu))
      have hwa1 : (S w ∩ α).card = 1 := by
        have : S w ∩ α = {a₀} := by
          ext d; simp only [hall_oth w hw, Finset.mem_inter, Finset.mem_insert,
            Finset.mem_singleton]
          exact ⟨fun ⟨h, hdα⟩ => h.resolve_right fun g => Finset.disjoint_left.mp hαβ hdα g,
            fun e => ⟨.inl e, e ▸ ha₀⟩⟩
        rw [this, Finset.card_singleton]
      have hx1a : (S x ∩ α).card ≤ 1 := hx_mode.resolve_right fun g => by have := g w hw_oth; omega
      obtain ⟨ax, haxα, hxeq⟩ := one_alpha_eq x hxB hxq hx1a; by_cases hax0 : ax = a₀
      · subst hax0
        exact .inr ⟨ax, haxα, hy2α, ⟨x, hxY, hxeq⟩, fun y hy =>
          if ey : y = x then .inr (ey ▸ hxeq) else hall y (Finset.mem_erase.mpr ⟨ey, hy⟩)⟩
      · have hy2_eq : S y₂ = α := Finset.eq_of_subset_of_card_le hy2α (by omega)
        obtain ⟨a₂, ha₂⟩ := Finset.card_pos.mp
          (show 0 < ((α.erase a₀).erase ax).card by
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hax0, haxα⟩),
              Finset.card_erase_of_mem ha₀, hy1c]; omega)
        have ha₂x : a₂ ≠ ax := (Finset.mem_erase.mp ha₂).1
        have ha₂0 : a₂ ≠ a₀ := (Finset.mem_erase.mp (Finset.mem_of_mem_erase ha₂)).1
        have ha₂α : a₂ ∈ α := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha₂)
        let ws : List U := (others.erase x).toList
        have hwsl : ws.length = p - 2 := by
          rw [Finset.length_toList, Finset.card_erase_of_mem hx_oth, hoth_c]; omega
        have hwsnd : ws.Nodup := Finset.nodup_toList _
        have hws_mem : ∀ u ∈ ws, u ∈ others.erase x := fun u hu => (Finset.mem_toList.mp hu)
        obtain ⟨βsub, hβsub, hβsc⟩ := Finset.exists_subset_card_eq (s := β)
          (n := p - 2) (by omega)
        let bs : List D := βsub.toList
        have hbsl : bs.length = p - 2 := by rw [Finset.length_toList, hβsc]
        have hbsnd : bs.Nodup := Finset.nodup_toList _
        have hbsβ : ∀ d ∈ bs, d ∈ β := fun d hd => hβsub (Finset.mem_toList.mp hd)
        let fv : List U := y₁ :: y₂ :: (ws ++ [x]); let fc : List D := a₂ :: a₀ :: (bs ++ [ax])
        have hfvl : fv.length = p + 1 := by simp [fv, hwsl]; omega
        have hfcl : fc.length = p + 1 := by simp [fc, hbsl]; omega
        have hfvnd : fv.Nodup := by
          have hwx : (ws ++ [x]).Nodup := List.nodup_append.mpr
            ⟨hwsnd, List.nodup_singleton x, fun u hu v hv e =>
              (Finset.mem_erase.mp (hws_mem u hu)).1 (e.trans (List.mem_singleton.mp hv))⟩
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hwx⟩⟩
          · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
            exact ⟨hy12, fun g => (hoth_mem.mp (Finset.mem_of_mem_erase (hws_mem _ g))).2.1 rfl,
              Ne.symm hx1⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨fun g => (hoth_mem.mp (Finset.mem_of_mem_erase (hws_mem _ g))).2.2 rfl,
              hx2.symm⟩
        have hfcnd : fc.Nodup := by
          have notβ : ∀ {d}, d ∈ α → d ∉ bs := fun hd g =>
            Finset.disjoint_left.mp hαβ hd (hbsβ _ g)
          have hbx : (bs ++ [ax]).Nodup := List.nodup_append.mpr
            ⟨hbsnd, List.nodup_singleton ax, fun u hu v hv e =>
              notβ haxα ((List.mem_singleton.mp hv ▸ e) ▸ hu)⟩
          refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hbx⟩⟩
          · simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, not_or]
            exact ⟨ha₂0, notβ ha₂α, fun e => ha₂x e⟩
          · simp only [List.mem_append, List.mem_singleton, not_or]
            exact ⟨notβ ha₀, Ne.symm hax0⟩
        have hwsS : ∀ (t : ℕ) (ht : t < (ws ++ [x]).length),
            β ⊆ S ((ws ++ [x])[t]'ht) := fun t ht => by
          by_cases hlt : t < ws.length
          · rw [List.getElem_append_left hlt, hall_oth _ (hws_mem _ (List.getElem_mem _))]
            exact Finset.subset_insert _ _
          · have et : t = ws.length := by simp at ht; omega
            subst et; simp [hxeq, Finset.subset_insert]
        refine .inl ⟨fv, fc, ⟨by omega, hfcl.trans hfvl.symm, hfvnd, hfcnd, fun u hu => by
          simp only [fv, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | hu | rfl
          exacts [hy₁Y, hy₂Y, (hoth_mem.mp (Finset.mem_of_mem_erase (hws_mem u hu))).1, hxY],
          fun i hi => ?_⟩, hfvl⟩
        rw [hfvl] at hi; rcases Nat.eq_zero_or_pos i with rfl | hi1
        · have hm : (0 + 1) % fv.length = 1 := by rw [hfvl]; exact Nat.mod_eq_of_lt (by omega)
          exact ⟨ha₂α, by simp only [hm, fv, fc, List.getElem_cons_zero,
            List.getElem_cons_succ, hy2_eq]; exact ha₂α⟩
        · rcases eq_or_lt_of_le (show 1 ≤ i by omega) with rfl | hi2
          · have : (1 + 1) % fv.length = 2 := by rw [hfvl]; exact Nat.mod_eq_of_lt (by omega)
            have hw0_a : a₀ ∈ S (ws[0]'(by omega)) := by
              rw [hall_oth _ (hws_mem _ (List.getElem_mem _))]; exact Finset.mem_insert_self _ _
            simp only [fv, fc, this, List.getElem_cons_succ, List.getElem_cons_zero, hy2_eq]
            rw [List.getElem_append_left (by omega)]; exact ⟨ha₀, hw0_a⟩
          · by_cases hilt : i < p
            · have hm : (i + 1) % fv.length = i + 1 := by
                rw [hfvl]; exact Nat.mod_eq_of_lt (by omega)
              have hb_mem : bs[i - 2]'(by omega) ∈ β := hbsβ _ (List.getElem_mem _)
              have efc : fc[i]'(by omega) = bs[i - 2]'(by omega) :=
                ((getCons _ _ i (i - 1) _ (by omega)).trans
                  (getCons _ _ (i - 1) (i - 2) _ (by omega))).trans
                  (List.getElem_append_left (by omega))
              have efv1 : fv[i]'(by omega) = (ws ++ [x])[i - 2]'(by simp [hwsl]; omega) :=
                (getCons _ _ i (i - 1) _ (by omega)).trans
                  (getCons _ _ (i - 1) (i - 2) _ (by omega))
              have efv2 : fv[i + 1]'(by omega) = (ws ++ [x])[i - 1]'(by simp [hwsl]; omega) :=
                (getCons _ _ (i + 1) i _ rfl).trans (getCons _ _ i (i - 1) _ (by omega))
              simp only [efc, hm, efv1, efv2]; exact ⟨hwsS _ _ hb_mem, hwsS _ _ hb_mem⟩
            · have ei : i = p := by omega
              have hm : (i + 1) % fv.length = 0 := by rw [ei, hfvl, Nat.mod_self]
              have efc : fc[i]'(by omega) = ax := by
                refine ((getCons _ _ i (p - 1) _ (by omega)).trans
                  (getCons _ _ (p - 1) (p - 2) _ (by omega))).trans ?_
                rw [List.getElem_append_right (by omega)]
                simp [show p - 2 - bs.length = 0 by omega]
              have efv : fv[i]'(by omega) = x := by
                refine ((getCons _ _ i (p - 1) _ (by omega)).trans
                  (getCons _ _ (p - 1) (p - 2) _ (by omega))).trans ?_
                rw [List.getElem_append_right (by omega)]
                simp [show p - 2 - ws.length = 0 by omega]
              simp only [efc, hm, efv, show fv[0]'(by omega) = y₁ from rfl, hxeq]
              exact ⟨Finset.mem_insert_self _ _, haxα⟩
    left
    by_contra hno
    have hy₁z : y₁ ∈ zs₀ := mem_of_full hc₀ hl₀ hxY y₁ (Finset.mem_erase.mpr ⟨hx1.symm, hy₁Y⟩)
    obtain ⟨zs, cs, hcE, hlenE, hz0E⟩ := isIncCycle_rotate hc₀ hy₁z
    obtain ⟨hc, hxn⟩ := cyc_mono hcE; have hzp : zs.length = p := hlenE.trans hl₀
    have hclp : cs.length = p := hc.2.choose.trans hzp; have hnz : zs.Nodup := hc.2.choose_spec.1
    have hnc : cs.Nodup := hc.2.choose_spec.2.1; have hz0 : zs[0]'(by omega) = y₁ := hz0E (by omega)
    have hy₂z : y₂ ∈ zs := mem_of_full hcE hzp hxY y₂ (Finset.mem_erase.mpr ⟨hx2.symm, hy₂Y⟩)
    obtain ⟨b, hb_lt, hzb⟩ := List.getElem_of_mem hy₂z; rw [hzp] at hb_lt
    have hb_ne0 : b ≠ 0 := fun e => hy12 (hz0.symm.trans (e ▸ hzb))
    have hzY : ∀ (i : ℕ) (hi : i < p), zs[i]'(hzp ▸ hi) ∈ Y :=
      fun i hi => hc.2.choose_spec.2.2.1 _ (List.getElem_mem _)
    have hz_oth : ∀ (i : ℕ) (hi : i < p), i ≠ 0 → i ≠ b → zs[i]'(hzp ▸ hi) ∈ others :=
      fun i hi i0 ib => hoth_mem.mpr ⟨hzY i hi,
        fun e => i0 (hnz.getElem_inj_iff.mp (e.trans hz0.symm)),
        fun e => ib (hnz.getElem_inj_iff.mp (e.trans hzb.symm))⟩
    exact two_large_aug_step hp3 (by omega) hB hy1c hy2c hSY one_alpha_eq hoth_β
      hx_oth hxY hxB hxq hx_mode hc hxn hzp hclp hnc hb_lt hb_ne0 hz0 hzb hzY hz_oth hno

private lemma alpha_path_or_star_split {V : Type*} [DecidableEq V]
    {U α β : Finset V} {S : V → Finset V} {m q : ℕ}
    (hm : 3 ≤ m) (hq : m ≤ q) (hUc : U.card = m)
    (hαc : α.card = q + 1) (hβc : β.card = q - 1) (hαβ : Disjoint α β)
    (hsub : ∀ u ∈ U, S u ⊆ α ∪ β) (hdeg : ∀ u ∈ U, q ≤ (S u).card)
    {u_star : V} (hustar : u_star ∈ U) (hbig : q + 1 ≤ (S u_star).card) :
    (∃ (us ds : List V) (a₁ a₂ : V),
      IsIncPath U S us ds ∧ us.length = m - 1 ∧
        a₁ ∈ α ∧ a₂ ∈ α ∧ a₁ ≠ a₂ ∧ a₁ ∉ ds ∧ a₂ ∉ ds ∧
        (∀ p : 0 < us.length, a₁ ∈ S (us[0]'p) ∧ a₂ ∈ S (us[us.length - 1]'(
          by omega)))) ∨
      ∃ a₀ ∈ α, 2 ≤ (U.filter fun u => S u = insert a₀ β).card ∧
        ∀ u ∈ U, S u = insert a₀ β ∨ S u ⊆ α := by
  let B : Finset V := α ∪ β
  have hBc : B.card = 2 * q := by rw [Finset.card_union_of_disjoint hαβ, hαc, hβc]; omega
  have hβ_eq : B \ α = β := by
    ext d; simp only [B, Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h, hn⟩ => h.resolve_left hn,
      fun h => ⟨.inr h, fun g => Finset.disjoint_left.mp hαβ g h⟩⟩
  let S' : Option V → Finset V
    | none => α
    | some u => S u
  have run_drop : ∀ w ∈ U.erase u_star,
      (∃ (us ds : List V) (a₁ a₂ : V),
        IsIncPath U S us ds ∧ us.length = m - 1 ∧
          a₁ ∈ α ∧ a₂ ∈ α ∧ a₁ ≠ a₂ ∧ a₁ ∉ ds ∧ a₂ ∉ ds ∧
          (∀ p : 0 < us.length, a₁ ∈ S (us[0]'p) ∧ a₂ ∈ S (us[us.length - 1]'(
            by omega)))) ∨
        ∃ a₀ ∈ α, S u_star ⊆ α ∧ (∃ y ∈ U.erase w, S y = insert a₀ β) ∧
          ∀ y ∈ U.erase w, S y ⊆ α ∨ S y = insert a₀ β := fun w hw => by
    obtain ⟨hw_ne, hwU⟩ := Finset.mem_erase.mp hw
    let Y : Finset (Option V) := insert none ((U.erase w).image some)
    have hYc : Y.card = m := by
      rw [Finset.card_insert_of_notMem (by simp),
        Finset.card_image_of_injective _ (Option.some_injective V),
        Finset.card_erase_of_mem hwU, hUc]; omega
    rcases halfDensity_two_large_hamiltonCycle (S := S') (B := B) (q := q)
      (y₁ := none) (y₂ := some u_star) (by simp) hBc Finset.subset_union_left hαc hbig
      m Y hm hq hYc (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
        (Finset.mem_erase.mpr ⟨hw_ne.symm, hustar⟩)))
      (fun o ho => by
        rcases Finset.mem_insert.mp ho with rfl | ho'
        · exact ⟨Finset.subset_union_left, by dsimp [S']; omega⟩
        · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ho'
          exact ⟨hsub y (Finset.mem_of_mem_erase hy), hdeg y (Finset.mem_of_mem_erase hy)⟩)
      with ⟨zs₀, cs₀, hc₀, hl₀⟩ | ⟨a₀, ha₀, huα, ⟨o, ho, hoeq⟩, hall⟩
    · left
      have hnone : (none : Option V) ∈ zs₀ := by
        have heq : zs₀.toFinset = Y := Finset.eq_of_subset_of_card_le
          (fun z hz => hc₀.2.choose_spec.2.2.1 z (List.mem_toFinset.mp hz))
          (by rw [List.toFinset_card_of_nodup hc₀.2.choose_spec.1, hl₀, hYc])
        exact List.mem_toFinset.mp (heq.symm ▸ Finset.mem_insert_self _ _)
      obtain ⟨zs, cs, hc, hlen, hz0⟩ := isIncCycle_rotate hc₀ hnone
      have hzm : zs.length = m := hlen.trans hl₀; have hcm : cs.length = m := hc.2.choose.trans hzm
      have hsome : ∀ (i : ℕ) (hi : i < m - 1),
          ∃ u ∈ U, zs[i + 1]'(by omega) = some u := fun i hi => by
        have hne : zs[i + 1]'(by omega) ≠ none := fun e => by
          have := hc.2.choose_spec.1.getElem_inj_iff.mp (e.trans (hz0 (by omega)).symm); omega
        have hmY := hc.2.choose_spec.2.2.1 _ (List.getElem_mem (l := zs) (n := i + 1) (by omega))
        obtain ⟨u, hu, eu⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp hmY).resolve_left hne)
        exact ⟨u, Finset.mem_of_mem_erase hu, eu.symm⟩
      let us : List V := (List.range (m - 1)).attach.map fun ⟨i, hi⟩ =>
        (hsome i (List.mem_range.mp hi)).choose
      have hus_spec : ∀ (i : ℕ) (hi : i < m - 1),
          us[i]'(by simp [us]; omega) ∈ U ∧
            zs[i + 1]'(by omega) = some (us[i]'(by simp [us]; omega)) :=
        fun i hi => by
          have := (hsome i hi).choose_spec
          simpa [us] using this
      let ds : List V := (cs.drop 1).take (m - 2)
      have hds_eq : ∀ (j : ℕ) (hj : j < m - 2),
          ds[j]'(by simp [ds, hcm]; omega) = cs[j + 1]'(by omega) := fun j hj => by
        simp only [ds, List.getElem_take, List.getElem_drop]; congr 1; omega
      let a₁ : V := cs[0]'(by omega); let a₂ : V := cs[m - 1]'(by omega)
      have hus_nd : us.Nodup := List.nodup_iff_injective_getElem.mpr fun i j e => by
        have hi : i.1 < m - 1 := by simpa [us] using i.2
        have hj : j.1 < m - 1 := by simpa [us] using j.2
        have ez := (hus_spec i.1 hi).2.trans ((congrArg some e).trans (hus_spec j.1 hj).2.symm)
        have := hc.2.choose_spec.1.getElem_inj_iff.mp ez; exact Fin.ext (by omega)
      have hds_nd : ds.Nodup := (hc.2.choose_spec.2.1.sublist (List.drop_sublist _ _)).sublist
        (List.take_sublist _ _)
      have hp : IsIncPath U S us ds :=
        ⟨by simp [us]; omega, by simp [us, ds, hcm]; omega, hus_nd, hds_nd,
          fun u hu => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
            exact (hus_spec i (by simpa [us] using hi)).1,
          fun j hj => by
            have hj' : j < m - 2 := by simp [ds, hcm] at hj; omega
            obtain ⟨ga, gb⟩ := hc.2.choose_spec.2.2.2 (j + 1) (by omega)
            have eg : zs[(j + 1 + 1) % zs.length]'(Nat.mod_lt _ (by omega)) =
                some (us[j + 1]'(by simp [us]; omega)) :=
              (show _ = zs[j + 2]'(hzm.symm ▸ Nat.add_lt_of_lt_sub hj') by
                congr 1; rw [hzm]; exact Nat.mod_eq_of_lt (by omega)).trans
                (hus_spec (j + 1) (by omega)).2
            rw [(hus_spec j (by omega)).2] at ga; rw [eg] at gb
            simpa only [hds_eq j hj'] using And.intro ga gb⟩
      have ha1_d : a₁ ∉ ds := fun g => by
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem g
        have hj' : j < m - 2 := by simp [ds, hcm] at hj; omega
        rw [hds_eq j hj'] at ej; have := hc.2.choose_spec.2.1.getElem_inj_iff.mp ej; omega
      have ha2_d : a₂ ∉ ds := fun g => by
        obtain ⟨j, hj, ej⟩ := List.getElem_of_mem g
        have hj' : j < m - 2 := by simp [ds, hcm] at hj; omega
        rw [hds_eq j hj'] at ej; have := hc.2.choose_spec.2.1.getElem_inj_iff.mp ej; omega
      have h0e := hc.2.choose_spec.2.2.2 0 (by omega)
      have hle := hc.2.choose_spec.2.2.2 (m - 1) (by omega)
      have hm0 : (0 + 1) % zs.length = 1 := by rw [hzm]; exact Nat.mod_eq_of_lt (by omega)
      have hml : (m - 1 + 1) % zs.length = 0 := by
        rw [hzm, show m - 1 + 1 = m by omega, Nat.mod_self]
      refine ⟨us, ds, a₁, a₂, hp, by simp [us],
        by simpa [a₁, S', hz0 (by omega)] using h0e.1,
        by simpa [a₂, S', hml, hz0 (by omega)] using hle.2,
        fun e => by have := hc.2.choose_spec.2.1.getElem_inj_iff.mp e; omega,
        ha1_d, ha2_d, fun _ => ⟨?_, ?_⟩⟩
      · have h1lt : 1 < zs.length := by omega
        have eg : zs[(0 + 1) % zs.length]'(Nat.mod_lt _ (by omega)) = some (us[0]'(by omega)) :=
          (show _ = zs[1]'h1lt by congr 1).trans (hus_spec 0 (by omega)).2
        have h := h0e.2; rw [eg] at h; exact h
      · have hmlt : (m - 2) + 1 < zs.length := by omega
        have eg : zs[m - 1]'(by omega) = some (us[us.length - 1]'(by simp [us]; omega)) := by
          refine (show _ = zs[(m - 2) + 1]'hmlt by congr 1; omega).trans ?_
          convert (hus_spec (m - 2) (by omega)).2 using 3; simp [us]; omega
        have h := hle.1; rw [eg] at h; exact h
    · right
      rw [hβ_eq] at hoeq hall
      have hon : o ≠ none := fun e => by
        subst e; have := congrArg Finset.card hoeq
        rw [Finset.card_insert_of_notMem (fun g => Finset.disjoint_left.mp hαβ ha₀ g), hβc] at this
        change α.card = _ at this; omega
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp ((Finset.mem_insert.mp ho).resolve_left hon)
      exact ⟨a₀, ha₀, huα, ⟨y, hy, hoeq⟩, fun z hz =>
        hall (some z) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))⟩
  obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp
    (show 0 < (U.erase u_star).card by rw [Finset.card_erase_of_mem hustar, hUc]; omega)
  rcases run_drop w₁ hw₁ with hA | ⟨a₀, ha₀, huα, ⟨w₂, hw₂, hw₂eq⟩, hall₁⟩
  · exact .inl hA
  obtain ⟨hw1_ne, hw₁U⟩ := Finset.mem_erase.mp hw₁; obtain ⟨hw21, hw₂U⟩ := Finset.mem_erase.mp hw₂
  have hw2_ne : w₂ ≠ u_star := fun e => by
    subst e; have := congrArg Finset.card hw₂eq
    rw [Finset.card_insert_of_notMem (fun g => Finset.disjoint_left.mp hαβ ha₀ g), hβc] at this
    omega
  by_cases hw₁_eq : S w₁ = insert a₀ β
  · refine .inr ⟨a₀, ha₀, ?_, fun u hu =>
      if eu : u = w₁ then .inl (eu ▸ hw₁_eq)
      else (hall₁ u (Finset.mem_erase.mpr ⟨eu, hu⟩)).symm⟩
    have hsub2 : ({w₁, w₂} : Finset V) ⊆ U.filter (fun u => S u = insert a₀ β) := by
      intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [Finset.mem_filter.mpr ⟨hw₁U, hw₁_eq⟩, Finset.mem_filter.mpr ⟨hw₂U, hw₂eq⟩]
    exact (by rw [Finset.card_pair hw21.symm] : 2 ≤ ({w₁, w₂} : Finset V).card).trans
      (Finset.card_le_card hsub2)
  let Sig1 : Finset V := (U.erase w₁).filter fun u => S u = insert a₀ β
  have hw₂Sig : w₂ ∈ Sig1 := Finset.mem_filter.mpr ⟨hw₂, hw₂eq⟩; by_cases hSig2 : 2 ≤ Sig1.card
  · by_cases hw₁_α : S w₁ ⊆ α
    · refine .inr ⟨a₀, ha₀, hSig2.trans (Finset.card_le_card
        (Finset.filter_subset_filter _ (Finset.erase_subset _ _))), fun u hu =>
        if eu : u = w₁ then .inr (eu ▸ hw₁_α)
        else (hall₁ u (Finset.mem_erase.mpr ⟨eu, hu⟩)).symm⟩
    · obtain ⟨w₃, hw₃⟩ := Finset.exists_mem_ne (by omega : 1 < Sig1.card) w₂
      have hw₃eq : S w₃ = insert a₀ β := (Finset.mem_filter.mp hw₃.1).2
      have hw₃U : w₃ ∈ U.erase w₂ := Finset.mem_erase.mpr
        ⟨hw₃.2, Finset.mem_of_mem_erase (Finset.mem_filter.mp hw₃.1).1⟩
      rcases run_drop w₂ (Finset.mem_erase.mpr ⟨hw2_ne, hw₂U⟩) with hA | ⟨a₁, ha₁, _, _, hall₂⟩
      · exact .inl hA
      exfalso
      have hw₁_eq1 : S w₁ = insert a₁ β :=
        (hall₂ w₁ (Finset.mem_erase.mpr ⟨hw21.symm, hw₁U⟩)).resolve_left hw₁_α
      have hw₃_eq1 : S w₃ = insert a₁ β := (hall₂ w₃ hw₃U).resolve_left fun h3α => by
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < β.card)
        exact Finset.disjoint_left.mp hαβ (h3α (hw₃eq ▸ Finset.mem_insert_of_mem hd)) hd
      have ea : a₀ = a₁ := by
        have : a₀ ∈ insert a₁ β := hw₃_eq1 ▸ hw₃eq ▸ Finset.mem_insert_self a₀ β
        exact (Finset.mem_insert.mp this).resolve_right fun g => Finset.disjoint_left.mp hαβ ha₀ g
      exact hw₁_eq (ea ▸ hw₁_eq1)
  · have hall_α : ∀ z ∈ (U.erase w₁).erase w₂, S z ⊆ α := fun z hz => by
      obtain ⟨nz2, hz1⟩ := Finset.mem_erase.mp hz
      refine (hall₁ z hz1).resolve_right fun hzeq => ?_
      have : ({w₂, z} : Finset V) ⊆ Sig1 := Finset.insert_subset_iff.mpr
        ⟨hw₂Sig, Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hz1, hzeq⟩)⟩
      have hle := Finset.card_le_card this; rw [Finset.card_pair nz2.symm] at hle; omega
    rcases run_drop w₂ (Finset.mem_erase.mpr ⟨hw2_ne, hw₂U⟩) with
        hA | ⟨a₁, ha₁, _, ⟨y, hy, hye⟩, hall₂⟩
    · exact .inl hA
    have hw₁_eq1 : S w₁ = insert a₁ β := by
      rcases hall₂ w₁ (Finset.mem_erase.mpr ⟨hw21.symm, hw₁U⟩) with h1α | h1e
      · exfalso
        obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < β.card)
        have hyα : S y ⊆ α := if ey : y = w₁ then ey ▸ h1α
          else hall_α y (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1,
            Finset.mem_erase.mpr ⟨ey, Finset.mem_of_mem_erase hy⟩⟩)
        exact Finset.disjoint_left.mp hαβ (hyα (hye ▸ Finset.mem_insert_of_mem hd)) hd
      · exact h1e
    have ha01 : a₀ ≠ a₁ := fun e => hw₁_eq (e ▸ hw₁_eq1)
    have hu_eq : S u_star = α := Finset.eq_of_subset_of_card_le huα (by omega)
    obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < β.card)
    have hne_b : ∀ {a}, a ∈ α → a ≠ b₀ := fun ha e => Finset.disjoint_left.mp hαβ ha (e ▸ hb₀)
    left
    rcases eq_or_lt_of_le hm with rfl | hm4
    · refine ⟨[w₂, w₁], [b₀], a₀, a₁,
        ⟨by simp, by simp, by simp [hw21], List.nodup_singleton b₀,
         by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> assumption,
         fun j hj => by
           have ej : j = 0 := by simp at hj; omega
           subst ej; simp [hw₂eq, hw₁_eq1, hb₀]⟩,
        by simp, ha₀, ha₁, ha01,
        by simp [hne_b ha₀], by simp [hne_b ha₁],
        fun _ => by simp [hw₂eq, hw₁_eq1]⟩
    · let R : Finset V := ((U.erase w₁).erase w₂).erase u_star
      have hRc : R.card = m - 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hw2_ne.symm,
              Finset.mem_erase.mpr ⟨hw1_ne.symm, hustar⟩⟩),
          Finset.card_erase_of_mem hw₂, Finset.card_erase_of_mem hw₁U, hUc]; omega
      obtain ⟨R₀, hR₀sub, hR₀c⟩ := Finset.exists_subset_card_eq (s := R) (n := m - 4) (by omega)
      let xs : List V := u_star :: R₀.toList
      have hxsl : xs.length = m - 3 := by simp [xs, hR₀c]; omega
      have hxs_nd : xs.Nodup := List.nodup_cons.mpr
        ⟨fun g => (Finset.mem_erase.mp (hR₀sub (Finset.mem_toList.mp g))).1 rfl,
         Finset.nodup_toList _⟩
      have hxs_α : ∀ x ∈ xs, x ∈ U ∧ S x ⊆ α ∧ q ≤ (S x).card := fun x hx => by
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact ⟨hustar, huα, hdeg x hustar⟩
        · have hxR := hR₀sub (Finset.mem_toList.mp hx')
          have hx12 := Finset.mem_of_mem_erase hxR
          have hxU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx12)
          exact ⟨hxU, hall_α x hx12, hdeg x hxU⟩
      let F : Finset V := {a₀, a₁}; have hFc : F.card = 2 := Finset.card_pair ha01
      let Ffn (i : ℕ) : Finset V :=
        if hi0 : i < m - 4 then (S (xs[i]'(by omega)) ∩ S (xs[i + 1]'(by omega))) \ F
        else S (xs[m - 4]'(by omega)) \ F
      let Fs : List (Finset V) := (List.range (m - 3)).map Ffn
      have hFsl : Fs.length = m - 3 := by simp [Fs]
      obtain ⟨fs, hfsl, hfs_nd, hfs_mem⟩ := exists_distinct_reps_list Fs fun i hi => by
        have hi' : i < m - 3 := by simpa [Fs] using hi
        simp only [Fs, List.getElem_map, List.getElem_range, Ffn]
        split_ifs with hlt
        · obtain ⟨_, h1a, h1q⟩ := hxs_α _ (List.getElem_mem (l := xs) (n := i) (by omega))
          obtain ⟨_, h2a, h2q⟩ := hxs_α _ (List.getElem_mem (l := xs) (n := i + 1) (by omega))
          have hi1 := Finset.card_union_add_card_inter (S (xs[i]'(by omega)))
            (S (xs[i + 1]'(by omega)))
          have hi2 := (Finset.card_le_card (Finset.union_subset h1a h2a)).trans hαc.le
          have hs1 := Finset.card_sdiff_add_card_inter
            (S (xs[i]'(by omega)) ∩ S (xs[i + 1]'(by omega))) F
          have hs2 := (Finset.card_le_card (Finset.inter_subset_right
            (s₁ := S (xs[i]'(by omega)) ∩ S (xs[i + 1]'(by omega))) (s₂ := F))).trans hFc.le
          omega
        · obtain ⟨_, _, h1q⟩ := hxs_α _ (List.getElem_mem (l := xs) (n := m - 4) (by omega))
          have hs1 := Finset.card_sdiff_add_card_inter (S (xs[m - 4]'(by omega))) F
          have hs2 := (Finset.card_le_card (Finset.inter_subset_right
            (s₁ := S (xs[m - 4]'(by omega))) (s₂ := F))).trans hFc.le
          omega
      have hfsl' : fs.length = m - 3 := hfsl.trans hFsl; let a₂ : V := fs[m - 4]'(by omega)
      let fmid : List V := fs.take (m - 4)
      have ha₂_mem : a₂ ∈ S (xs[m - 4]'(by omega)) \ F := by
        have h0 := hfs_mem (m - 4) (by simp [Fs]; omega)
        simpa [a₂, Fs, Ffn] using h0
      obtain ⟨ha₂S, ha₂F⟩ := Finset.mem_sdiff.mp ha₂_mem
      have ha₂α : a₂ ∈ α := (hxs_α _ (List.getElem_mem _)).2.1 ha₂S
      have ha₂0 : a₂ ≠ a₀ := fun e => ha₂F (by simp [F, e])
      have ha₂1 : a₂ ≠ a₁ := fun e => ha₂F (by simp [F, e])
      have hfmid_spec : ∀ (i : ℕ) (hi : i < m - 4),
          fmid[i]'(by simp [fmid, hfsl']; omega) ∈
            (S (xs[i]'(by omega)) ∩ S (xs[i + 1]'(by omega))) \ F := fun i hi => by
        have h0 := hfs_mem i (by simp [Fs]; omega)
        simp only [Fs, List.getElem_map, List.getElem_range, Ffn, dif_pos hi] at h0
        simpa [fmid] using h0
      have p_left : IsIncPath U S [w₂, w₁] [b₀] :=
        ⟨by simp, by simp, by simp [hw21], List.nodup_singleton b₀,
         by intro z hz; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
            rcases hz with rfl | rfl <;> assumption,
         fun j hj => by
           have ej : j = 0 := by simp at hj; omega
           subst ej; simp [hw₂eq, hw₁_eq1, hb₀]⟩
      have p_right : IsIncPath U S xs fmid :=
        ⟨by omega, by simp [fmid, hfsl', hxsl]; omega, hxs_nd, hfs_nd.take,
         fun x hx => (hxs_α x hx).1, fun i hi => by
           have hi' : i < m - 4 := by simp [fmid, hfsl'] at hi; omega
           exact Finset.mem_inter.mp (Finset.mem_sdiff.mp (hfmid_spec i hi')).1⟩
      have p_all := isIncPath_glue a₁ p_left p_right
        (fun u hu hv => by
          have hne : ∀ z ∈ xs, z ≠ w₁ ∧ z ≠ w₂ := fun z hz => by
            rcases List.mem_cons.mp hz with rfl | hz'
            · exact ⟨hw1_ne.symm, hw2_ne.symm⟩
            · have hz12 := Finset.mem_of_mem_erase (hR₀sub (Finset.mem_toList.mp hz'))
              exact ⟨(Finset.mem_erase.mp (Finset.mem_of_mem_erase hz12)).1,
                (Finset.mem_erase.mp hz12).1⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu; rcases hu with rfl | rfl
          exacts [(hne u hv).2 rfl, (hne u hv).1 rfl])
        (fun d hd1 hd2 => by
          obtain rfl := List.mem_singleton.mp hd1; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd2
          have hi' : i < m - 4 := by simp [fmid, hfsl'] at hi; omega
          have hdα := (hxs_α _ (List.getElem_mem _)).2.1
            (Finset.mem_inter.mp (Finset.mem_sdiff.mp (hfmid_spec i hi')).1).1
          exact (hne_b hdα) rfl)
        (by simp [hne_b ha₁])
        (fun g => by
          obtain ⟨i, hi, ei⟩ := List.getElem_of_mem g
          have hi' : i < m - 4 := by simp [fmid, hfsl'] at hi; omega
          have hF : fmid[i]'hi ∈ F := by rw [ei]; simp [F]
          exact (Finset.mem_sdiff.mp (hfmid_spec i hi')).2 hF)
        (by simp [hw₁_eq1])
        (by simp [xs, hu_eq, ha₁])
      refine ⟨[w₂, w₁] ++ xs, [b₀] ++ a₁ :: fmid, a₀, a₂, p_all,
        by simp [hxsl]; omega, ha₀, ha₂α, ha₂0.symm, ?_, ?_, fun _ => ⟨?_, ?_⟩⟩
      · simp only [List.singleton_append, List.mem_cons, not_or]
        refine ⟨hne_b ha₀, ha01, fun g => ?_⟩
        obtain ⟨i, hi, ei⟩ := List.getElem_of_mem g
        have hi' : i < m - 4 := by simp [fmid, hfsl'] at hi; omega
        have hF : fmid[i]'hi ∈ F := by rw [ei]; simp [F]
        exact (Finset.mem_sdiff.mp (hfmid_spec i hi')).2 hF
      · simp only [List.singleton_append, List.mem_cons, not_or]
        refine ⟨hne_b ha₂α, ha₂1, fun g => ?_⟩
        obtain ⟨i, hi, ei⟩ := List.getElem_of_mem g
        have hi' : i < m - 4 := by simp [fmid, hfsl'] at hi; omega
        rw [List.getElem_take] at ei; have := hfs_nd.getElem_inj_iff.mp ei; omega
      · simp [hw₂eq]
      · convert ha₂S using 2
        rw [List.getElem_append_right (by simp; omega)]
        congr 1; simp [hxsl]; omega

private lemma complete_bip_odd_path {V : Type*} {G : SimpleGraph V}
    {P Q : Finset V} {r : ℕ} (hr : 1 ≤ r) (hP : r ≤ P.card) (hQ : r - 1 ≤ Q.card)
    (hdj : Disjoint P Q) (hadj : ∀ x ∈ P, ∀ y ∈ Q, G.Adj x y) :
    ∃ L : List V, L.length = 2 * r - 1 ∧ L.Nodup ∧ (∀ z ∈ L, z ∈ P ∨ z ∈ Q) ∧
      L.IsChain G.Adj ∧
      (∀ h : 0 < L.length, L[0]'h ∈ P ∧ L[L.length - 1]'(by omega) ∈ P) := by
  classical
  obtain ⟨P₀, hP₀, hP₀c⟩ := Finset.exists_subset_card_eq hP
  obtain ⟨Q₀, hQ₀, hQ₀c⟩ := Finset.exists_subset_card_eq hQ; let xs := P₀.toList
  let ys := Q₀.toList; have hxl : xs.length = r := by simp [xs, hP₀c]
  have hyl : ys.length = r - 1 := by simp [ys, hQ₀c]
  have hxP : ∀ x ∈ xs, x ∈ P := fun x hx => hP₀ (Finset.mem_toList.mp hx)
  have hyQ : ∀ y ∈ ys, y ∈ Q := fun y hy => hQ₀ (Finset.mem_toList.mp hy)
  obtain ⟨hl, hnd, hmem, hch, hends⟩ := interleaveOdd_props (G := G) xs ys (by omega) (by omega)
    (Finset.nodup_toList _) (Finset.nodup_toList _)
    (fun x hx hy => Finset.disjoint_left.mp hdj (hxP x hx) (hyQ x hy))
    (fun i hi => ⟨hadj _ (hxP _ (List.getElem_mem _)) _ (hyQ _ (List.getElem_mem _)),
      G.adj_symm (hadj _ (hxP _ (List.getElem_mem _)) _ (hyQ _ (List.getElem_mem _)))⟩)
  exact ⟨interleaveOdd xs ys, by omega, hnd,
    fun z hz => ((hmem z).mp hz).imp (hxP z) (hyQ z), hch,
    fun p => ⟨(hends p).1 ▸ hxP _ (List.getElem_mem _), (hends p).2 ▸ hxP _ (List.getElem_mem _)⟩⟩

private lemma complete_bip_odd_path_start_end {V : Type*} {G : SimpleGraph V}
    {P Q : Finset V} {r : ℕ} {x₀ x₁ : V} (hr : 1 ≤ r) (hP : r ≤ P.card) (hQ : r - 1 ≤ Q.card)
    (hx₀ : x₀ ∈ P) (hx₁ : x₁ ∈ P) (h01 : (r = 1 ∧ x₀ = x₁) ∨ (2 ≤ r ∧ x₀ ≠ x₁))
    (hdj : Disjoint P Q) (hadj : ∀ x ∈ P, ∀ y ∈ Q, G.Adj x y) :
    ∃ L : List V, L.length = 2 * r - 1 ∧ L.Nodup ∧ (∀ z ∈ L, z ∈ P ∨ z ∈ Q) ∧
      L.IsChain G.Adj ∧
      (∀ h : 0 < L.length, L[0]'h = x₀ ∧ L[L.length - 1]'(by omega) = x₁) := by
  classical
  rcases h01 with ⟨rfl, rfl⟩ | ⟨hr2, hne⟩
  · exact ⟨[x₀], rfl, List.nodup_singleton x₀, fun z hz => .inl (List.mem_singleton.mp hz ▸ hx₀),
      List.isChain_singleton x₀, fun _ => ⟨rfl, rfl⟩⟩
  · obtain ⟨Pm, hPm, hPmc⟩ := Finset.exists_subset_card_eq (s := (P.erase x₀).erase x₁)
      (n := r - 2) (by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hx₁⟩),
          Finset.card_erase_of_mem hx₀]; omega)
    obtain ⟨Q₀, hQ₀, hQ₀c⟩ := Finset.exists_subset_card_eq hQ
    let xs : List V := x₀ :: (Pm.toList ++ [x₁]); let ys : List V := Q₀.toList
    have hxl : xs.length = r := by simp [xs, hPmc]; omega
    have hyl : ys.length = r - 1 := by simp [ys, hQ₀c]
    have hndX : xs.Nodup := List.nodup_cons.mpr
      ⟨fun g => (List.mem_append.mp g).elim
        (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase
          (hPm (Finset.mem_toList.mp h)))).1 rfl)
        fun h => hne (List.mem_singleton.mp h),
       List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton x₁,
        fun u hu v hv e => (Finset.mem_erase.mp (hPm (Finset.mem_toList.mp hu))).1
          (e.trans (List.mem_singleton.mp hv))⟩⟩
    have hxP : ∀ x ∈ xs, x ∈ P := fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hx₀
      · rcases List.mem_append.mp hx' with hm | hx1
        · exact Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hPm (Finset.mem_toList.mp hm)))
        · exact List.mem_singleton.mp hx1 ▸ hx₁
    have hyQ : ∀ y ∈ ys, y ∈ Q := fun y hy => hQ₀ (Finset.mem_toList.mp hy)
    obtain ⟨hl, hnd, hmem, hch, hends⟩ := interleaveOdd_props (G := G) xs ys (by omega) (by omega)
      hndX (Finset.nodup_toList _)
      (fun x hx hy => Finset.disjoint_left.mp hdj (hxP x hx) (hyQ x hy))
      (fun i hi => ⟨hadj _ (hxP _ (List.getElem_mem _)) _ (hyQ _ (List.getElem_mem _)),
        G.adj_symm (hadj _ (hxP _ (List.getElem_mem _)) _ (hyQ _ (List.getElem_mem _)))⟩)
    refine ⟨interleaveOdd xs ys, by omega, hnd,
      fun z hz => ((hmem z).mp hz).imp (hxP z) (hyQ z), hch,
      fun p => ⟨(hends p).1, (hends p).2.trans ?_⟩⟩
    have hs : xs.length - 1 = (r - 2) + 1 := by omega
    simp only [hs, xs, List.getElem_cons_succ]; rw [List.getElem_append_right (by simp [hPmc])]
    simp [hPmc]

private lemma complete_bip_even_path_start {V : Type*} {G : SimpleGraph V}
    {P Q : Finset V} {r : ℕ} {x₀ : V} (hr : 1 ≤ r) (hP : r ≤ P.card) (hQ : r ≤ Q.card)
    (hx₀ : x₀ ∈ P) (hdj : Disjoint P Q) (hadj : ∀ x ∈ P, ∀ y ∈ Q, G.Adj x y) :
    ∃ L : List V, L.length = 2 * r ∧ L.Nodup ∧ (∀ z ∈ L, z ∈ P ∨ z ∈ Q) ∧
      L.IsChain G.Adj ∧
      (∀ h : 0 < L.length, L[0]'h = x₀ ∧ L[L.length - 1]'(by omega) ∈ Q) := by
  classical
  obtain ⟨Pm, hPm, hPmc⟩ := Finset.exists_subset_card_eq (s := P.erase x₀) (n := r - 1)
    (by rw [Finset.card_erase_of_mem hx₀]; omega)
  obtain ⟨Q₀, hQ₀, hQ₀c⟩ := Finset.exists_subset_card_eq hQ; let xs : List V := x₀ :: Pm.toList
  let ys : List V := Q₀.toList; have hxl : xs.length = r := by simp [xs, hPmc]; omega
  have hyl : ys.length = r := by simp [ys, hQ₀c]
  have hndX : xs.Nodup := List.nodup_cons.mpr
    ⟨fun g => (Finset.mem_erase.mp (hPm (Finset.mem_toList.mp g))).1 rfl, Finset.nodup_toList _⟩
  have hxP : ∀ x ∈ xs, x ∈ P := fun x hx => (List.mem_cons.mp hx).elim (· ▸ hx₀)
    fun g => Finset.mem_of_mem_erase (hPm (Finset.mem_toList.mp g))
  have hyQ : ∀ y ∈ ys, y ∈ Q := fun y hy => hQ₀ (Finset.mem_toList.mp hy)
  obtain ⟨hl, hnd, hmem, hch, hends⟩ := interleaveEven_props (G := G) xs ys (by omega) (by omega)
    hndX (Finset.nodup_toList _)
    (fun x hx hy => Finset.disjoint_left.mp hdj (hxP x hx) (hyQ x hy))
    (fun _ _ => hadj _ (hxP _ (List.getElem_mem _)) _ (hyQ _ (List.getElem_mem _)))
    (fun _ _ => G.adj_symm (hadj _ (hxP _ (List.getElem_mem _)) _ (hyQ _ (List.getElem_mem _))))
  exact ⟨interleaveEven xs ys, by omega, hnd,
    fun z hz => ((hmem z).mp hz).imp (hxP z) (hyQ z), hch,
    fun p => ⟨(hends p).1, (hends p).2 ▸ hyQ _ (List.getElem_mem _)⟩⟩

private lemma graphPath_of_isIncPath {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {U D : Finset V} (hUD : Disjoint U D) {us ds : List V}
    (hp : IsIncPath U (fun u => D.filter (G.Adj u)) us ds) :
    let L := interleaveOdd us ds
    L.length = 2 * us.length - 1 ∧ L.Nodup ∧ (∀ z, z ∈ L ↔ z ∈ us ∨ z ∈ ds) ∧
      L.IsChain G.Adj ∧
      (∀ d ∈ ds, d ∈ D) ∧
      (∀ q : 0 < L.length, L[0]'q = us[0]'(by have := hp.1; omega) ∧
        L[L.length - 1]'(by omega) = us[us.length - 1]'(by have := hp.1; omega)) := by
  rcases hp with ⟨h1, h2, nu, nd, huU, hadj⟩
  have hdD : ∀ d ∈ ds, d ∈ D := fun d hd => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hd; exact (Finset.mem_filter.mp (hadj j hj).1).1
  obtain ⟨hl, hnd, hmem, hch, hends⟩ := interleaveOdd_props (G := G) us ds h1 h2 nu nd
    (fun x hx hy => Finset.disjoint_left.mp hUD (huU x hx) (hdD x hy))
    (fun j hj => ⟨(Finset.mem_filter.mp (hadj j hj).1).2,
      G.adj_symm (Finset.mem_filter.mp (hadj j hj).2).2⟩)
  exact ⟨hl, hnd, hmem, hch, hdD, hends⟩

private lemma unbalanced_disconnected {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m k : ℕ} (hm : 3 ≤ m) (hk : m + 1 ≤ k)
    (hnoRed : ¬ HasSubgraphCopy (pendantCycle (2 * m) k) G)
    (hnoBlue : ¬ HasSubgraphCopy (pendantCycle (2 * m) k) Gᶜ)
    {v : V} {A₀ B₀ X U : Finset V}
    (hAB₀ : Disjoint A₀ B₀) (hXsub : X ⊆ A₀) (hUsub : U ⊆ B₀)
    (hXc : X.card = m) (hUc : U.card = m)
    (hvA₀ : v ∉ A₀) (hvB₀ : v ∉ B₀) (hA₀_adj : ∀ a ∈ A₀, G.Adj v a)
    (hαc : (A₀ \ X).card = k - 1 + 1) (hβc : (B₀ \ U).card = k - 1 - 1)
    (finish_red : ∀ (M : List V), M.length = 2 * m - 1 → M.Nodup → v ∉ M → M.IsChain G.Adj →
      (∀ p : 0 < M.length, G.Adj v (M[0]'p) ∧
        G.Adj v (M[M.length - 1]'(Nat.sub_lt p Nat.one_pos))) →
      (A₀ ∩ M.toFinset).card ≤ m → HasSubgraphCopy (pendantCycle (2 * m) k) G)
    (hS_props : ∀ z ∈ X ∪ U,
      k - 1 ≤ (((A₀ \ X) ∪ (B₀ \ U)).filter (G.Adj z)).card ∧
      ((((A₀ \ X) ∪ (B₀ \ U)).filter (G.Adj z)).card = k - 1 → G.Adj v z) ∧
      ((((A₀ \ X) ∪ (B₀ \ U)).filter (G.Adj z)) ∩ (A₀ \ X)).Nonempty)
    (hconn : ¬ ∀ u ∈ U, ∀ w ∈ U, Relation.ReflTransGen
      (fun x y => x ∈ U ∧ y ∈ U ∧
        (overlapGraph (fun z => ((A₀ \ X) ∪ (B₀ \ U)).filter (G.Adj z))).Adj x y) u w) :
    False := by
  have _ := hk
  have djSub : ∀ {P₁ P₂ Q₁ Q₂ : Finset V}, P₁ ⊆ Q₁ → P₂ ⊆ Q₂ → Disjoint Q₁ Q₂ →
      Disjoint P₁ P₂ := fun s1 s2 h => Finset.disjoint_left.mpr fun _ a b =>
    Finset.disjoint_left.mp h (s1 a) (s2 b)
  set α : Finset V := A₀ \ X; set β : Finset V := B₀ \ U
  set D : Finset V := α ∪ β; set q := k - 1
  have hαβ : Disjoint α β := djSub Finset.sdiff_subset Finset.sdiff_subset hAB₀
  have hDc : D.card = 2 * q := by rw [Finset.card_union_of_disjoint hαβ, hαc, hβc]; omega
  have hvD : v ∉ D := fun g => (Finset.mem_union.mp g).elim
    (fun h => hvA₀ (Finset.sdiff_subset h)) (fun h => hvB₀ (Finset.sdiff_subset h))
  have hXD : Disjoint X D := Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right, djSub hXsub Finset.sdiff_subset hAB₀⟩
  have hUD : Disjoint U D := Finset.disjoint_union_right.mpr
    ⟨(djSub Finset.sdiff_subset hUsub hAB₀).symm, disjoint_sdiff_self_right⟩
  have hXU : Disjoint X U := djSub hXsub hUsub hAB₀; have hvX : v ∉ X := fun g => hvA₀ (hXsub g)
  have hvU : v ∉ U := fun g => hvB₀ (hUsub g)
  set S : V → Finset V := fun z => D.filter (G.Adj z)
  have hS_sub : ∀ z, S z ⊆ D := fun _ => Finset.filter_subset _ _
  have hS_adj : ∀ {z d}, d ∈ S z → G.Adj z d := fun h => (Finset.mem_filter.mp h).2
  have hα_v : ∀ a ∈ α, G.Adj v a := fun a ha => hA₀_adj a (Finset.sdiff_subset ha)
  have hX_v : ∀ x ∈ X, G.Adj v x := fun x hx => hA₀_adj x (hXsub hx)
  obtain ⟨U₁, U₂, D₁, D₂, hU₁n, hU₂n, hdjU, huU, hdjD, huD, hD₁c, hD₂c, hSU₁, hSU₂⟩ :=
    halfDensity_disconnected_split hDc.le (fun u _ => hS_sub u)
      (fun u hu => (hS_props u (Finset.mem_union_right X hu)).1) hconn
  have hU₁U : U₁ ⊆ U := huU ▸ Finset.subset_union_left
  have hU₂U : U₂ ⊆ U := huU ▸ Finset.subset_union_right
  have hD₁D : D₁ ⊆ D := huD ▸ Finset.subset_union_left
  have hD₂D : D₂ ⊆ D := huD ▸ Finset.subset_union_right
  have hU_v : ∀ u ∈ U, G.Adj v u := fun u hu => by
    refine (hS_props u (Finset.mem_union_right X hu)).2.1 ?_
    rcases Finset.mem_union.mp (huU ▸ hu) with h1 | h2
    exacts [(congrArg Finset.card (hSU₁ u h1)).trans hD₁c,
      (congrArg Finset.card (hSU₂ u h2)).trans hD₂c]
  have hU₁_adj : ∀ u ∈ U₁, ∀ d ∈ D₁, G.Adj u d := fun u hu d hd => hS_adj (hSU₁ u hu ▸ hd)
  have hU₂_adj : ∀ u ∈ U₂, ∀ d ∈ D₂, G.Adj u d := fun u hu d hd => hS_adj (hSU₂ u hu ▸ hd)
  have hUc_sum : U₁.card + U₂.card = m := by
    rw [← Finset.card_union_of_disjoint hdjU, huU, hUc]
  have hU₁_pos : 1 ≤ U₁.card := hU₁n.card_pos; have hU₂_pos : 1 ≤ U₂.card := hU₂n.card_pos
  by_cases h1a : ∃ x ∈ X, (S x ∩ D₁).Nonempty ∧ (S x ∩ D₂).Nonempty
  · obtain ⟨x, hxX, ⟨d₁, hd₁⟩, ⟨d₂, hd₂⟩⟩ := h1a
    obtain ⟨hd₁x, hd₁D⟩ := Finset.mem_inter.mp hd₁; obtain ⟨hd₂x, hd₂D⟩ := Finset.mem_inter.mp hd₂
    let r₁ : ℕ := if 2 ≤ U₁.card then U₁.card - 1 else 1; let r₂ : ℕ := m - 1 - r₁
    have hr12 : 1 ≤ r₁ ∧ r₁ ≤ U₁.card ∧ 1 ≤ r₂ ∧ r₂ ≤ U₂.card ∧ r₁ + r₂ = m - 1 := by
      dsimp [r₁, r₂]; split_ifs <;> omega
    clear_value r₁ r₂
    obtain ⟨L₁, hl₁, hnd₁, hm₁, hch₁, he₁⟩ := complete_bip_odd_path (G := G)
      (P := U₁) (Q := D₁.erase d₁) hr12.1 hr12.2.1
      (by rw [Finset.card_erase_of_mem hd₁D, hD₁c]; omega)
      (djSub hU₁U ((Finset.erase_subset _ _).trans hD₁D) hUD)
      (fun u hu d hd => hU₁_adj u hu d (Finset.mem_of_mem_erase hd))
    obtain ⟨L₂, hl₂, hnd₂, hm₂, hch₂, he₂⟩ := complete_bip_odd_path (G := G)
      (P := U₂) (Q := D₂.erase d₂) hr12.2.2.1 hr12.2.2.2.1
      (by rw [Finset.card_erase_of_mem hd₂D, hD₂c]; omega)
      (djSub hU₂U ((Finset.erase_subset _ _).trans hD₂D) hUD)
      (fun u hu d hd => hU₂_adj u hu d (Finset.mem_of_mem_erase hd))
    let M : List V := L₁ ++ ([d₁, x, d₂] ++ L₂)
    have hmid_ch : [d₁, x, d₂].IsChain G.Adj :=
      List.isChain_cons_cons.mpr ⟨G.adj_symm (hS_adj hd₁x),
        List.isChain_cons_cons.mpr ⟨hS_adj hd₂x, List.isChain_singleton d₂⟩⟩
    have hMch : M.IsChain G.Adj := isChain_two_append hch₁
      (isChain_two_append hmid_ch hch₂ fun _ p₂ =>
        by simpa using G.adj_symm (hU₂_adj _ (he₂ p₂).1 d₂ hd₂D))
      fun p₁ _ => by simpa using hU₁_adj _ (he₁ p₁).2 d₁ hd₁D
    have in1 : ∀ z ∈ L₁, z ∈ U₁ ∨ z ∈ D₁.erase d₁ := hm₁
    have in2 : ∀ z ∈ L₂, z ∈ U₂ ∨ z ∈ D₂.erase d₂ := hm₂
    have d12 : d₁ ≠ d₂ := Finset.disjoint_left.mp hdjD hd₁D |> fun f e => f (e ▸ hd₂D)
    have xd1 : x ≠ d₁ := fun e => Finset.disjoint_left.mp hXD hxX (e ▸ hD₁D hd₁D)
    have xd2 : x ≠ d₂ := fun e => Finset.disjoint_left.mp hXD hxX (e ▸ hD₂D hd₂D)
    have dj_mid2 : ∀ z ∈ [d₁, x, d₂], z ∉ L₂ := fun z hz g => by
      have h2 := in2 z g
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz; rcases hz with rfl | rfl | rfl
      · exact h2.elim (fun h => Finset.disjoint_left.mp hUD (hU₂U h) (hD₁D hd₁D))
          fun h => Finset.disjoint_left.mp hdjD hd₁D (Finset.mem_of_mem_erase h)
      · exact h2.elim (fun h => Finset.disjoint_left.mp hXU hxX (hU₂U h))
          fun h => Finset.disjoint_left.mp hXD hxX (hD₂D (Finset.mem_of_mem_erase h))
      · exact h2.elim (fun h => Finset.disjoint_left.mp hUD (hU₂U h) (hD₂D hd₂D))
          fun h => (Finset.mem_erase.mp h).1 rfl
    have hMnd : M.Nodup := List.nodup_append.mpr ⟨hnd₁,
      List.nodup_append.mpr ⟨by simp [xd1.symm, d12, xd2], hnd₂,
        fun a ha b hb e => dj_mid2 a ha (e ▸ hb)⟩,
      fun a ha b hb e => by
        subst e; rcases in1 a ha with hu1 | hd1'
        · rcases List.mem_append.mp hb with hm | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            exacts [Finset.disjoint_left.mp hUD (hU₁U hu1) (hD₁D hd₁D),
              Finset.disjoint_left.mp hXU hxX (hU₁U hu1),
              Finset.disjoint_left.mp hUD (hU₁U hu1) (hD₂D hd₂D)]
          · exact (in2 a h2).elim (Finset.disjoint_left.mp hdjU hu1)
              fun h => Finset.disjoint_left.mp hUD (hU₁U hu1) (hD₂D (Finset.mem_of_mem_erase h))
        · rcases List.mem_append.mp hb with hm | h2
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            exacts [(Finset.mem_erase.mp hd1').1 rfl,
              Finset.disjoint_left.mp hXD hxX (hD₁D (Finset.mem_of_mem_erase hd1')),
              Finset.disjoint_left.mp hdjD (Finset.mem_of_mem_erase hd1') hd₂D]
          · exact (in2 a h2).elim
              (fun h => Finset.disjoint_left.mp hUD (hU₂U h) (hD₁D (Finset.mem_of_mem_erase
                hd1')))
              fun h => Finset.disjoint_left.mp hdjD (Finset.mem_of_mem_erase hd1')
                (Finset.mem_of_mem_erase h)⟩
    have hMl : M.length = 2 * m - 1 := by simp [M, hl₁, hl₂]; omega
    have hvM : v ∉ M := fun g => by
      rcases List.mem_append.mp g with h1 | hr
      · exact (in1 v h1).elim (fun h => hvU (hU₁U h))
          fun h => hvD (hD₁D (Finset.mem_of_mem_erase h))
      · rcases List.mem_append.mp hr with hm | h2
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl | rfl
          exacts [hvD (hD₁D hd₁D), hvX hxX, hvD (hD₂D hd₂D)]
        · exact (in2 v h2).elim (fun h => hvU (hU₂U h))
            fun h => hvD (hD₂D (Finset.mem_of_mem_erase h))
    obtain ⟨Q₁, hQ₁, hQ₁c⟩ := Finset.exists_subset_card_eq (s := D₁.erase d₁) (n := r₁ - 1)
      (by rw [Finset.card_erase_of_mem hd₁D, hD₁c]; omega)
    obtain ⟨Q₂, hQ₂, hQ₂c⟩ := Finset.exists_subset_card_eq (s := D₂.erase d₂) (n := r₂ - 1)
      (by rw [Finset.card_erase_of_mem hd₂D, hD₂c]; omega)
    obtain ⟨K₁, kl₁, knd₁, km₁, kch₁, ke₁⟩ := complete_bip_odd_path (G := G) (P := U₁) (Q := Q₁)
      hr12.1 hr12.2.1 hQ₁c.ge
      (djSub hU₁U (hQ₁.trans ((Finset.erase_subset _ _).trans hD₁D)) hUD)
      (fun u hu d hd => hU₁_adj u hu d (Finset.mem_of_mem_erase (hQ₁ hd)))
    obtain ⟨K₂, kl₂, knd₂, km₂, kch₂, ke₂⟩ := complete_bip_odd_path (G := G) (P := U₂) (Q := Q₂)
      hr12.2.2.1 hr12.2.2.2.1 hQ₂c.ge
      (djSub hU₂U (hQ₂.trans ((Finset.erase_subset _ _).trans hD₂D)) hUD)
      (fun u hu d hd => hU₂_adj u hu d (Finset.mem_of_mem_erase (hQ₂ hd)))
    let K : List V := K₁ ++ ([d₁, x, d₂] ++ K₂)
    have ksubA : A₀ ∩ K.toFinset ⊆ Q₁ ∪ Q₂ ∪ {d₁, x, d₂} := fun z hz => by
      obtain ⟨hzA, hzK⟩ := Finset.mem_inter.mp hz
      have notU : z ∉ U := fun g => Finset.disjoint_left.mp hAB₀ hzA (hUsub g)
      rcases List.mem_append.mp (List.mem_toFinset.mp hzK) with h1 | hr
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          ((km₁ z h1).resolve_left fun g => notU (hU₁U g)))
      · rcases List.mem_append.mp hr with hm | h2
        · exact Finset.mem_union_right _ (by simpa using hm)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            ((km₂ z h2).resolve_left fun g => notU (hU₂U g)))
    have khit : (A₀ ∩ K.toFinset).card ≤ m := by
      have hle := (Finset.card_le_card ksubA).trans (Finset.card_union_le _ _)
      have hle2 := Finset.card_union_le Q₁ Q₂
      have hle3 : ({d₁, x, d₂} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_le_two))
      omega
    have km1' : ∀ z ∈ K₁, z ∈ U₁ ∨ z ∈ D₁.erase d₁ := fun z h => (km₁ z h).imp_right (hQ₁ ·)
    have km2' : ∀ z ∈ K₂, z ∈ U₂ ∨ z ∈ D₂.erase d₂ := fun z h => (km₂ z h).imp_right (hQ₂ ·)
    have kdj_m2 : ∀ z ∈ [d₁, x, d₂], z ∉ K₂ := fun z hz g => by
      have h2 := km2' z g; simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact h2.elim (fun h => Finset.disjoint_left.mp hUD (hU₂U h) (hD₁D hd₁D))
          fun h => Finset.disjoint_left.mp hdjD hd₁D (Finset.mem_of_mem_erase h)
      · exact h2.elim (fun h => Finset.disjoint_left.mp hXU hxX (hU₂U h))
          fun h => Finset.disjoint_left.mp hXD hxX (hD₂D (Finset.mem_of_mem_erase h))
      · exact h2.elim (fun h => Finset.disjoint_left.mp hUD (hU₂U h) (hD₂D hd₂D))
          fun h => (Finset.mem_erase.mp h).1 rfl
    exact hnoRed <| finish_red K (by simp [K, kl₁, kl₂]; omega)
      (List.nodup_append.mpr ⟨knd₁,
        List.nodup_append.mpr ⟨by simp [xd1.symm, d12, xd2], knd₂,
          fun a ha b hb e => kdj_m2 a ha (e ▸ hb)⟩,
        fun a ha b hb e => by
          subst e; rcases km1' a ha with hu1 | hd1'
          · rcases List.mem_append.mp hb with hm | h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl
              exacts [Finset.disjoint_left.mp hUD (hU₁U hu1) (hD₁D hd₁D),
                Finset.disjoint_left.mp hXU hxX (hU₁U hu1),
                Finset.disjoint_left.mp hUD (hU₁U hu1) (hD₂D hd₂D)]
            · exact (km2' a h2).elim (Finset.disjoint_left.mp hdjU hu1)
                fun h => Finset.disjoint_left.mp hUD (hU₁U hu1) (hD₂D (Finset.mem_of_mem_erase h))
          · rcases List.mem_append.mp hb with hm | h2
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
              rcases hm with rfl | rfl | rfl
              exacts [(Finset.mem_erase.mp hd1').1 rfl,
                Finset.disjoint_left.mp hXD hxX (hD₁D (Finset.mem_of_mem_erase hd1')),
                Finset.disjoint_left.mp hdjD (Finset.mem_of_mem_erase hd1') hd₂D]
            · exact (km2' a h2).elim
                (fun h => Finset.disjoint_left.mp hUD (hU₂U h)
                  (hD₁D (Finset.mem_of_mem_erase hd1')))
                fun h => Finset.disjoint_left.mp hdjD (Finset.mem_of_mem_erase hd1')
                  (Finset.mem_of_mem_erase h)⟩)
      (fun g => (List.mem_append.mp g).elim
        (fun h => (km1' v h).elim (fun u => hvU (hU₁U u))
          fun d => hvD (hD₁D (Finset.mem_of_mem_erase d)))
        fun hr => (List.mem_append.mp hr).elim
          (fun hm => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
            rcases hm with rfl | rfl | rfl
            exacts [hvD (hD₁D hd₁D), hvX hxX, hvD (hD₂D hd₂D)])
          fun h => (km2' v h).elim (fun u => hvU (hU₂U u))
            fun d => hvD (hD₂D (Finset.mem_of_mem_erase d)))
      (isChain_two_append kch₁
        (isChain_two_append hmid_ch kch₂ fun _ p₂ =>
          by simpa using G.adj_symm (hU₂_adj _ (ke₂ p₂).1 d₂ hd₂D))
        fun p₁ _ => by simpa using hU₁_adj _ (ke₁ p₁).2 d₁ hd₁D)
      (fun _ => ⟨by
        rw [List.getElem_append_left (by omega)]
        exact hU_v _ (hU₁U (ke₁ (by omega)).1), by
        have : K[K.length - 1]'(by simp [K]) = K₂[K₂.length - 1]'(by omega) := by
          dsimp only [K]
          rw [List.getElem_append_right (by simp [kl₁, kl₂]),
            List.getElem_append_right (by simp [kl₂]; omega)]
          congr 1; simp [kl₁, kl₂]
        rw [this]; exact hU_v _ (hU₂U (ke₂ (by omega)).2)⟩)
      khit
  push Not at h1a
  have hX_split : ∀ x ∈ X, S x = D₁ ∨ S x = D₂ := fun x hx => by
    have hxq : q ≤ (S x).card := (hS_props x (Finset.mem_union_left U hx)).1
    by_cases h1 : (S x ∩ D₁).Nonempty
    · have hd2 : Disjoint (S x) D₂ := Finset.disjoint_iff_inter_eq_empty.mpr (h1a x hx h1)
      have hsub1 : S x ⊆ D₁ := fun d hd => (Finset.mem_union.mp (huD ▸ hS_sub x hd)).resolve_right
        (Finset.disjoint_left.mp hd2 hd)
      exact .inl (Finset.eq_of_subset_of_card_le hsub1 (by omega))
    · have hd1 : Disjoint (S x) D₁ := Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.not_nonempty_iff_eq_empty.mp h1)
      have hsub2 : S x ⊆ D₂ := fun d hd => (Finset.mem_union.mp (huD ▸ hS_sub x hd)).resolve_left
        (Finset.disjoint_left.mp hd1 hd)
      exact .inr (Finset.eq_of_subset_of_card_le hsub2 (by omega))
  by_cases hredD : ∃ d₁ ∈ D₁, ∃ d₂ ∈ D₂, G.Adj d₁ d₂
  · obtain ⟨d₁, hd₁, d₂, hd₂, hd12⟩ := hredD
    have hα_sum : (D₁ ∩ α).card + (D₂ ∩ α).card = q + 1 := by
      rw [← Finset.card_union_of_disjoint
          (djSub Finset.inter_subset_left Finset.inter_subset_left hdjD),
        ← Finset.union_inter_distrib_right, huD,
        Finset.inter_eq_right.mpr Finset.subset_union_left, hαc]
    have hD₁α : 1 ≤ (D₁ ∩ α).card := by
      obtain ⟨u, hu⟩ := hU₁n
      have hne : (S u ∩ α).Nonempty := (hS_props u (Finset.mem_union_right X (hU₁U hu))).2.2
      rw [hSU₁ u hu] at hne; exact hne.card_pos
    have hD₂α : 1 ≤ (D₂ ∩ α).card := by
      obtain ⟨u, hu⟩ := hU₂n
      have hne : (S u ∩ α).Nonempty := (hS_props u (Finset.mem_union_right X (hU₂U hu))).2.2
      rw [hSU₂ u hu] at hne; exact hne.card_pos
    have close_b : ∀ (Ua Ub Da Db : Finset V) (da db a₀ : V),
        1 ≤ Ua.card → 1 ≤ Ub.card → Ua.card + Ub.card = m →
        Ua ⊆ U → Ub ⊆ U → Disjoint Ua Ub →
        Da ⊆ D → Db ⊆ D → Disjoint Da Db → Da.card = q → Db.card = q →
        (∀ u ∈ Ua, ∀ d ∈ Da, G.Adj u d) → (∀ u ∈ Ub, ∀ d ∈ Db, G.Adj u d) →
        da ∈ Da → db ∈ Db → G.Adj da db → a₀ ∈ Da ∩ α →
        ((Ua.card = 1 ∧ a₀ = da) ∨ (2 ≤ Ua.card ∧ a₀ ≠ da)) →
        False := fun Ua Ub Da Db da db a₀ pa pb psum sUa sUb djU' sDa sDb djD' cDa cDb
          adjA adjB hda hdb hadj_ab ha₀ hcond => by
      obtain ⟨Da₀, sDa₀, cDa₀, ha₀0, hda0⟩ :
          ∃ Da₀ ⊆ Da, Da₀.card = Ua.card ∧ a₀ ∈ Da₀ ∧ da ∈ Da₀ := by
        rcases hcond with ⟨h1, rfl⟩ | ⟨h2, hne⟩
        · exact ⟨{a₀}, Finset.singleton_subset_iff.mpr hda, by simp [h1], by simp, by simp⟩
        · obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq (s := (Da.erase a₀).erase da)
            (n := Ua.card - 2) (by
              rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hda⟩),
                Finset.card_erase_of_mem (Finset.mem_inter.mp ha₀).1]; omega)
          have haR : a₀ ∉ R := fun g =>
            (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hR g))).1 rfl
          have hdR : da ∉ R := fun g => (Finset.mem_erase.mp (hR g)).1 rfl
          refine ⟨insert a₀ (insert da R),
            Finset.insert_subset_iff.mpr ⟨(Finset.mem_inter.mp ha₀).1,
              Finset.insert_subset_iff.mpr ⟨hda, fun z hz =>
                Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (hR hz))⟩⟩,
            by rw [Finset.card_insert_of_notMem (by simp [hne, haR]),
                 Finset.card_insert_of_notMem hdR, hRc]; omega,
            by simp, by simp⟩
      obtain ⟨Db₀, sDb₀, cDb₀, hdb0⟩ : ∃ Db₀ ⊆ Db, Db₀.card = Ub.card ∧ db ∈ Db₀ := by
        obtain ⟨R, hR, hRc⟩ := Finset.exists_subset_card_eq (s := Db.erase db)
          (n := Ub.card - 1) (by rw [Finset.card_erase_of_mem hdb]; omega)
        exact ⟨insert db R, Finset.insert_subset_iff.mpr ⟨hdb,
            (hR.trans (Finset.erase_subset _ _))⟩,
          by rw [Finset.card_insert_of_notMem (fun g => (Finset.mem_erase.mp (hR g)).1 rfl), hRc]
             omega, by simp⟩
      obtain ⟨La, hla, hnda, hma, hcha, hea⟩ := complete_bip_odd_path_start_end (G := G)
        (P := Da₀) (Q := Ua) pa cDa₀.ge (by omega) ha₀0 hda0 hcond
        (djSub sUa (sDa₀.trans sDa) hUD).symm
        (fun d hd u hu => G.adj_symm (adjA u hu d (sDa₀ hd)))
      obtain ⟨Lb, hlb, hndb, hmb, hchb, heb⟩ := complete_bip_even_path_start (G := G)
        (P := Db₀) (Q := Ub) pb cDb₀.ge le_rfl hdb0
        (djSub sUb (sDb₀.trans sDb) hUD).symm
        (fun d hd u hu => G.adj_symm (adjB u hu d (sDb₀ hd)))
      let M := La ++ Lb
      have hsubA : A₀ ∩ M.toFinset ⊆ Da₀ ∪ Db₀ := fun z hz => by
        obtain ⟨hzA, hzM⟩ := Finset.mem_inter.mp hz
        rcases List.mem_append.mp (List.mem_toFinset.mp hzM) with ha | hb
        · exact Finset.mem_union_left _ ((hma z ha).resolve_right
            fun g => Finset.disjoint_left.mp hAB₀ hzA (hUsub (sUa g)))
        · exact Finset.mem_union_right _ ((hmb z hb).resolve_right
            fun g => Finset.disjoint_left.mp hAB₀ hzA (hUsub (sUb g)))
      have hhit : (A₀ ∩ M.toFinset).card ≤ m :=
        (Finset.card_le_card hsubA).trans ((Finset.card_union_le _ _).trans (by omega))
      exact hnoRed <| finish_red M (by simp [M, hla, hlb]; omega)
        (List.nodup_append.mpr ⟨hnda, hndb, fun x hx y hy e => by
          subst e; rcases hma x hx with da' | ua
          · exact (hmb x hy).elim (fun db' => Finset.disjoint_left.mp djD' (sDa₀ da') (sDb₀ db'))
              fun ub => Finset.disjoint_left.mp hUD (sUb ub) (sDa (sDa₀ da'))
          · exact (hmb x hy).elim (fun db' =>
            Finset.disjoint_left.mp hUD (sUa ua) (sDb (sDb₀ db')))
              (Finset.disjoint_left.mp djU' ua)⟩)
        (fun g => (List.mem_append.mp g).elim
          (fun h => (hma v h).elim (fun d => hvD (sDa (sDa₀ d))) (fun u => hvU (sUa u)))
          fun h => (hmb v h).elim (fun d => hvD (sDb (sDb₀ d))) (fun u => hvU (sUb u)))
        (isChain_two_append hcha hchb fun p₁ p₂ => by
          rw [(hea p₁).2, (heb p₂).1]; exact hadj_ab)
        (fun _ => ⟨by
          rw [List.getElem_append_left (by omega), (hea (by omega)).1]
          exact hα_v a₀ (Finset.mem_inter.mp ha₀).2, by
          dsimp only [M]; rw [List.getElem_append_right (by simp [hla, hlb]; omega)]
          convert hU_v _ (sUb (heb (by omega)).2) using 2; simp [hla, hlb]; omega⟩)
        hhit
    by_cases h2_1 : 2 ≤ U₁.card ∧ 0 < ((D₁ ∩ α).erase d₁).card
    · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp h2_1.2
      exact close_b U₁ U₂ D₁ D₂ d₁ d₂ a₀ hU₁_pos hU₂_pos hUc_sum hU₁U hU₂U hdjU hD₁D hD₂D
        hdjD hD₁c hD₂c hU₁_adj hU₂_adj hd₁ hd₂ hd12 (Finset.mem_of_mem_erase ha₀)
        (.inr ⟨h2_1.1, (Finset.mem_erase.mp ha₀).1⟩)
    · by_cases h1_1 : U₁.card = 1 ∧ d₁ ∈ α
      · exact close_b U₁ U₂ D₁ D₂ d₁ d₂ d₁ hU₁_pos hU₂_pos hUc_sum hU₁U hU₂U hdjU hD₁D hD₂D
          hdjD hD₁c hD₂c hU₁_adj hU₂_adj hd₁ hd₂ hd12 (Finset.mem_inter.mpr ⟨hd₁, h1_1.2⟩)
          (.inl ⟨h1_1.1, rfl⟩)
      · rcases eq_or_lt_of_le hU₁_pos with he1 | hgt1
        · have hd₁n : d₁ ∉ α := fun g => h1_1 ⟨he1.symm, g⟩
          have h1_le : (D₁ ∩ α).card ≤ q - 1 := (Finset.card_le_card
            (show D₁ ∩ α ⊆ D₁.erase d₁ from fun z hz => Finset.mem_erase.mpr
              ⟨fun e => hd₁n (e ▸ (Finset.mem_inter.mp hz).2), (Finset.mem_inter.mp hz).1⟩)).trans
            (by rw [Finset.card_erase_of_mem hd₁, hD₁c])
          have h2_ge : 2 ≤ (D₂ ∩ α).card := by omega
          obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
            (show 0 < ((D₂ ∩ α).erase d₂).card by
              have := Finset.pred_card_le_card_erase (s := D₂ ∩ α) (a := d₂); omega)
          exact close_b U₂ U₁ D₂ D₁ d₂ d₁ a₀ hU₂_pos hU₁_pos (by omega) hU₂U hU₁U hdjU.symm
            hD₂D hD₁D hdjD.symm hD₂c hD₁c hU₂_adj hU₁_adj hd₂ hd₁ (G.adj_symm hd12)
            (Finset.mem_of_mem_erase ha₀) (.inr ⟨by omega, (Finset.mem_erase.mp ha₀).1⟩)
        · have h1_le : (D₁ ∩ α).card ≤ 1 := by
            have := Finset.pred_card_le_card_erase (s := D₁ ∩ α) (a := d₁); omega
          have h2_ge : q ≤ (D₂ ∩ α).card := by omega
          rcases eq_or_lt_of_le hU₂_pos with he2 | hgt2
          · have hD₂_eq : D₂ ∩ α = D₂ :=
              Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
            have hd₂α : d₂ ∈ α := (Finset.mem_inter.mp (hD₂_eq.symm ▸ hd₂)).2
            exact close_b U₂ U₁ D₂ D₁ d₂ d₁ d₂ hU₂_pos hU₁_pos (by omega) hU₂U hU₁U hdjU.symm
              hD₂D hD₁D hdjD.symm hD₂c hD₁c hU₂_adj hU₁_adj hd₂ hd₁ (G.adj_symm hd12)
              (Finset.mem_inter.mpr ⟨hd₂, hd₂α⟩) (.inl ⟨he2.symm, rfl⟩)
          · obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp
              (show 0 < ((D₂ ∩ α).erase d₂).card by
                have := Finset.pred_card_le_card_erase (s := D₂ ∩ α) (a := d₂); omega)
            exact close_b U₂ U₁ D₂ D₁ d₂ d₁ a₀ hU₂_pos hU₁_pos (by omega) hU₂U hU₁U hdjU.symm
              hD₂D hD₁D hdjD.symm hD₂c hD₁c hU₂_adj hU₁_adj hd₂ hd₁ (G.adj_symm hd12)
              (Finset.mem_of_mem_erase ha₀) (.inr ⟨hgt2, (Finset.mem_erase.mp ha₀).1⟩)
  push Not at hredD; let X₁ := X.filter (fun x => S x = D₁)
  let X₂ := X.filter (fun x => S x = D₂)
  have hD12_ne : D₁ ≠ D₂ := fun e => by
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < D₁.card)
    exact Finset.disjoint_left.mp hdjD hd (e ▸ hd)
  have hdjX : Disjoint X₁ X₂ :=
    Finset.disjoint_filter.mpr fun _ _ e1 e2 => hD12_ne (e1.symm.trans e2)
  have huX : X₁ ∪ X₂ = X := Finset.Subset.antisymm
    (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    fun x hx => (hX_split x hx).elim (fun e =>
      Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, e⟩))
      fun e => Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, e⟩)
  let Z₁ := U₁ ∪ X₁; let Z₂ := U₂ ∪ X₂
  have hZ1c : Z₁.card = U₁.card + X₁.card := Finset.card_union_of_disjoint
    (djSub hU₁U (Finset.filter_subset _ _) hXU.symm)
  have hZ2c : Z₂.card = U₂.card + X₂.card := Finset.card_union_of_disjoint
    (djSub hU₂U (Finset.filter_subset _ _) hXU.symm)
  have hZ_sum : Z₁.card + Z₂.card = 2 * m := by
    have := Finset.card_union_of_disjoint hdjX; rw [huX, hXc] at this; omega
  have blue_K : ∀ (Za Da Db : Finset V), m + 1 ≤ Za.card → Da.card = q → Db.card = q →
      Disjoint Za Da → Disjoint Za Db → Disjoint Da Db →
      (∀ z ∈ Za, ∀ d ∈ Db, Gᶜ.Adj z d) → (∀ a ∈ Da, ∀ b ∈ Db, Gᶜ.Adj a b) → False :=
    fun Za Da Db hZa cDa cDb djZa djZb djab h1 h2 => by
      let Left := Za ∪ Da
      have hLc : k + m ≤ Left.card := by
        rw [Finset.card_union_of_disjoint djZa]; omega
      have hdjLR : Disjoint Left Db := Finset.disjoint_union_left.mpr ⟨djZb, djab⟩
      have hblue : ∀ l ∈ Left, ∀ r ∈ Db, Gᶜ.Adj l r := fun l hl r hr =>
        (Finset.mem_union.mp hl).elim (fun g => h1 l g r hr) fun g => h2 l g r hr
      obtain ⟨r₀, hr₀⟩ := Finset.card_pos.mp (by omega : 0 < Db.card)
      obtain ⟨L, hl, hnd, hmem, hch, hends⟩ := complete_bip_odd_path (G := Gᶜ)
        (P := Left) (Q := Db.erase r₀) (r := m) (by omega) (by omega)
        (by rw [Finset.card_erase_of_mem hr₀]; omega)
        (djSub (Finset.Subset.refl _) (Finset.erase_subset _ _) hdjLR)
        (fun l hl r hr => hblue l hl r (Finset.mem_of_mem_erase hr))
      have hr₀L : r₀ ∉ L := fun g => (hmem r₀ g).elim
        (fun h => Finset.disjoint_left.mp hdjLR h hr₀) fun h => (Finset.mem_erase.mp h).1 rfl
      have hhit : (Left ∩ L.toFinset).card ≤ m := by
        obtain ⟨L₀, sL₀, cL₀⟩ := Finset.exists_subset_card_eq (s := Left) (n := m) (by omega)
        obtain ⟨K', kl', knd', km', kch', ke'⟩ := complete_bip_odd_path (G := Gᶜ)
          (P := L₀) (Q := Db.erase r₀) (by omega) cL₀.ge
          (by rw [Finset.card_erase_of_mem hr₀]; omega)
          (djSub sL₀ (Finset.erase_subset _ _) hdjLR)
          (fun l hl r hr => hblue l (sL₀ hl) r (Finset.mem_of_mem_erase hr))
        have khit : (Left ∩ K'.toFinset).card ≤ m := (Finset.card_le_card (s :=
          Left ∩ K'.toFinset)
          (t := L₀) fun z hz =>
            (km' z (List.mem_toFinset.mp (Finset.mem_inter.mp hz).2)).resolve_right
            fun g => Finset.disjoint_left.mp hdjLR (Finset.mem_inter.mp hz).1
              (Finset.mem_of_mem_erase g)).trans cL₀.le
        exact absurd (hasSubgraphCopy_of_anchored <| anchored_of_path_around (G := Gᶜ)
          (v := r₀) (n := 2 * m) (k := k) (r := m) (by omega)
          (fun l hl => Gᶜ.adj_symm (hblue l hl r₀ hr₀)) hLc (by omega) knd'
          (fun g => (km' r₀ g).elim (fun h => Finset.disjoint_left.mp hdjLR (sL₀ h) hr₀)
            fun h => (Finset.mem_erase.mp h).1 rfl)
          kch' (Gᶜ.adj_symm (hblue _ (sL₀ (ke' (by omega)).1) r₀ hr₀))
          (hblue _ (sL₀ (ke' (by omega)).2) r₀ hr₀) khit) hnoBlue
      exact hnoBlue (hasSubgraphCopy_of_anchored <| anchored_of_path_around (G := Gᶜ)
        (v := r₀) (n := 2 * m) (k := k) (r := m) (by omega)
        (fun l hl => Gᶜ.adj_symm (hblue l hl r₀ hr₀)) hLc (by omega) hnd hr₀L hch
        (Gᶜ.adj_symm (hblue _ (hends (by omega)).1 r₀ hr₀))
        (hblue _ (hends (by omega)).2 r₀ hr₀) hhit)
  have hZ₁_D₂ : ∀ z ∈ Z₁, ∀ d ∈ D₂, Gᶜ.Adj z d := fun z hz d hd => by
    have hSz : S z = D₁ := (Finset.mem_union.mp hz).elim (hSU₁ z)
      fun g => (Finset.mem_filter.mp g).2
    have hne : z ≠ d := fun e => (Finset.mem_union.mp hz).elim
      (fun g => Finset.disjoint_left.mp hUD (hU₁U g) (e ▸ hD₂D hd))
      fun g => Finset.disjoint_left.mp hXD (Finset.mem_filter.mp g).1 (e ▸ hD₂D hd)
    exact ⟨hne, fun hadj => Finset.disjoint_left.mp hdjD
      (hSz ▸ Finset.mem_filter.mpr ⟨hD₂D hd, hadj⟩) hd⟩
  have hZ₂_D₁ : ∀ z ∈ Z₂, ∀ d ∈ D₁, Gᶜ.Adj z d := fun z hz d hd => by
    have hSz : S z = D₂ := (Finset.mem_union.mp hz).elim (hSU₂ z)
      fun g => (Finset.mem_filter.mp g).2
    have hne : z ≠ d := fun e => (Finset.mem_union.mp hz).elim
      (fun g => Finset.disjoint_left.mp hUD (hU₂U g) (e ▸ hD₁D hd))
      fun g => Finset.disjoint_left.mp hXD (Finset.mem_filter.mp g).1 (e ▸ hD₁D hd)
    exact ⟨hne, fun hadj => Finset.disjoint_left.mp hdjD hd
      (hSz ▸ Finset.mem_filter.mpr ⟨hD₁D hd, hadj⟩)⟩
  have hD12_blue : ∀ a ∈ D₁, ∀ b ∈ D₂, Gᶜ.Adj a b := fun a ha b hb =>
    ⟨fun e => Finset.disjoint_left.mp hdjD ha (e ▸ hb), hredD a ha b hb⟩
  have djZD : ∀ {Ua Xa Da}, Ua ⊆ U → Xa ⊆ X → Da ⊆ D → Disjoint (Ua ∪ Xa) Da :=
    fun sU sX sD => Finset.disjoint_union_left.mpr
      ⟨djSub sU sD hUD, djSub sX sD hXD⟩
  by_cases hZ1gt : m + 1 ≤ Z₁.card
  · exact blue_K Z₁ D₁ D₂ hZ1gt hD₁c hD₂c
      (djZD hU₁U (Finset.filter_subset _ _) hD₁D) (djZD hU₁U (Finset.filter_subset _ _) hD₂D)
      hdjD hZ₁_D₂ hD12_blue
  by_cases hZ2gt : m + 1 ≤ Z₂.card
  · exact blue_K Z₂ D₂ D₁ hZ2gt hD₂c hD₁c
      (djZD hU₂U (Finset.filter_subset _ _) hD₂D) (djZD hU₂U (Finset.filter_subset _ _) hD₁D)
      hdjD.symm hZ₂_D₁ (fun a ha b hb => Gᶜ.adj_symm (hD12_blue b hb a ha))
  have hβ_sum : (D₁ ∩ β).card + (D₂ ∩ β).card = q - 1 := by
    rw [← Finset.card_union_of_disjoint
        (djSub Finset.inter_subset_left Finset.inter_subset_left hdjD),
      ← Finset.union_inter_distrib_right, huD,
      Finset.inter_eq_right.mpr Finset.subset_union_right, hβc]
  have red_Zi : ∀ (Ua Xa Da : Finset V), Ua ⊆ U → Xa ⊆ X → Da ⊆ D →
      (Ua ∪ Xa).card = m → Da.card = q → m - 1 ≤ Ua.card + (Da ∩ β).card →
      (∀ z ∈ Ua ∪ Xa, ∀ d ∈ Da, G.Adj z d) → False :=
    fun Ua Xa Da sU sX sD cZ cD hge hadjZ => by
      set db := (Da ∩ β).card; set tβ := min (m - 1) db
      have htβ_def : tβ ≤ m - 1 ∧ tβ ≤ db ∧ (tβ = m - 1 ∨ tβ = db) :=
        ⟨Nat.min_le_left _ _, Nat.min_le_right _ _, min_cases (m - 1) db |>.imp And.left And.left⟩
      clear_value tβ
      obtain ⟨Qβ, sQβ, cQβ⟩ := Finset.exists_subset_card_eq (s := Da ∩ β) (n := tβ) htβ_def.2.1
      obtain ⟨Qrest, sQr, cQr⟩ := Finset.exists_subset_card_eq (s := Da \ Qβ)
        (n := m - 1 - tβ) (by
          set dR := Da \ Qβ; have h1 := Finset.card_sdiff_add_card_inter Da Qβ
          change dR.card + _ = _ at h1
          rw [Finset.inter_eq_right.mpr (sQβ.trans Finset.inter_subset_left), cD, cQβ] at h1
          omega)
      set Q := Qβ ∪ Qrest
      have hQc : Q.card = m - 1 := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_left.mpr fun _ h1 h2 =>
          (Finset.mem_sdiff.mp (sQr h2)).2 h1), cQβ, cQr]; omega
      have hQDa : Q ⊆ Da := Finset.union_subset (sQβ.trans Finset.inter_subset_left)
        (sQr.trans Finset.sdiff_subset)
      obtain ⟨L, hl, hnd, hmem, hch, hends⟩ := complete_bip_odd_path (G := G)
        (P := Ua ∪ Xa) (Q := Q) (by omega) cZ.ge hQc.ge (djZD sU sX (hQDa.trans sD))
        (fun z hz d hd => hadjZ z hz d (hQDa hd))
      have hsubA : A₀ ∩ L.toFinset ⊆ Xa ∪ Qrest := fun z hz => by
        obtain ⟨hzA, hzL⟩ := Finset.mem_inter.mp hz
        rcases hmem z (List.mem_toFinset.mp hzL) with hzZ | hzQ
        · exact Finset.mem_union_left _ ((Finset.mem_union.mp hzZ).resolve_left
            fun g => Finset.disjoint_left.mp hAB₀ hzA (hUsub (sU g)))
        · exact Finset.mem_union_right _ ((Finset.mem_union.mp hzQ).resolve_left
            fun g => Finset.disjoint_left.mp hAB₀ hzA
              (Finset.sdiff_subset (Finset.mem_inter.mp (sQβ g)).2))
      have hcZ' : Ua.card + Xa.card = m := by
        rw [← Finset.card_union_of_disjoint
          (djSub sU sX hXU.symm), cZ]
      have hhit : (A₀ ∩ L.toFinset).card ≤ m :=
        (Finset.card_le_card hsubA).trans ((Finset.card_union_le _ _).trans (by
          rw [cQr]; rcases htβ_def.2.2 with _ | _ <;> omega))
      have hvZ : ∀ z ∈ Ua ∪ Xa, G.Adj v z := fun z hz =>
        (Finset.mem_union.mp hz).elim (fun g => hU_v z (sU g)) fun g => hX_v z (sX g)
      exact hnoRed <| finish_red L hl hnd
        (fun g => (hmem v g).elim (fun h => (Finset.mem_union.mp h).elim
          (fun u => hvU (sU u)) (fun x => hvX (sX x))) fun d => hvD (sD (hQDa d)))
        hch (fun p => ⟨hvZ _ (hends p).1, hvZ _ (hends p).2⟩) hhit
  have hZ₁_adj : ∀ z ∈ Z₁, ∀ d ∈ D₁, G.Adj z d := fun z hz d hd =>
    (Finset.mem_union.mp hz).elim (fun g => hU₁_adj z g d hd)
      fun g => hS_adj ((Finset.mem_filter.mp g).2 ▸ hd)
  have hZ₂_adj : ∀ z ∈ Z₂, ∀ d ∈ D₂, G.Adj z d := fun z hz d hd =>
    (Finset.mem_union.mp hz).elim (fun g => hU₂_adj z g d hd)
      fun g => hS_adj ((Finset.mem_filter.mp g).2 ▸ hd)
  by_cases h1ge : m - 1 ≤ U₁.card + (D₁ ∩ β).card
  · exact red_Zi U₁ X₁ D₁ hU₁U (Finset.filter_subset _ _) hD₁D
      (show Z₁.card = m by omega) hD₁c h1ge hZ₁_adj
  · exact red_Zi U₂ X₂ D₂ hU₂U (Finset.filter_subset _ _) hD₂D
      (show Z₂.card = m by omega) hD₂c (by omega) hZ₂_adj

/-- **Pillar 3 — Unbalanced Half-Density Theorem**: for every `m ≥ 3` and every `k ≥ m + 1`, in
every two-coloring `(G, Gᶜ)` of the complete graph on `2 * k + 2 * m - 1` vertices containing a
vertex `v` with `k + m ≤ G.degree v`, there is a monochromatic subgraph copy of `C_{2m}^k`. -/
theorem pendantCycle_unbalanced_monochromatic {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {m k : ℕ}
    (hm : 3 ≤ m) (hk : m + 1 ≤ k) (hcard : Fintype.card V = 2 * k + 2 * m - 1)
    (hdeg : ∃ v : V, k + m ≤ G.degree v) :
    HasSubgraphCopy (pendantCycle (2 * m) k) G ∨ HasSubgraphCopy (pendantCycle (2 * m) k) Gᶜ := by
  suffices ∀ [DecidableEq V], HasSubgraphCopy (pendantCycle (2 * m) k) G ∨
      HasSubgraphCopy (pendantCycle (2 * m) k) Gᶜ from @this (Classical.typeDecidableEq V)
  intro _
  obtain ⟨v, hvdeg⟩ := hdeg
  obtain ⟨A₀, hA₀sub, hA₀c⟩ := Finset.exists_subset_card_eq
    (s := G.neighborFinset v) (n := k + m) (by rwa [G.card_neighborFinset_eq_degree])
  have hA₀_adj : ∀ a ∈ A₀, G.Adj v a := fun a ha => (G.mem_neighborFinset _ _).mp (hA₀sub ha)
  have hvA₀ : v ∉ A₀ := fun g => G.loopless.irrefl v (hA₀_adj v g)
  set B₀ : Finset V := Finset.univ \ insert v A₀
  have hB₀c : B₀.card = k + m - 2 := by
    have h1 := Finset.card_sdiff_add_card_inter (Finset.univ : Finset V) (insert v A₀)
    change B₀.card + _ = _ at h1
    rw [Finset.inter_eq_right.mpr (Finset.subset_univ _), Finset.card_insert_of_notMem hvA₀,
      hA₀c, Finset.card_univ, hcard] at h1; omega
  have hvB₀ : v ∉ B₀ := fun g => (Finset.mem_sdiff.mp g).2 (Finset.mem_insert_self _ _)
  have hAB₀ : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun a ha hb =>
    (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem ha)
  have finish_red : ∀ (M : List V), M.length = 2 * m - 1 → M.Nodup → v ∉ M → M.IsChain G.Adj →
      (∀ p : 0 < M.length, G.Adj v (M[0]'p) ∧ G.Adj v (M[M.length - 1]'(by omega))) →
      (A₀ ∩ M.toFinset).card ≤ m → HasSubgraphCopy (pendantCycle (2 * m) k) G :=
    fun M hl hnd hvn hch hends hhit => hasSubgraphCopy_of_anchored <|
      anchored_of_path_around (n := 2 * m) (k := k) (r := m) (by omega) hA₀_adj (by omega)
        (by omega) hnd hvn hch (hends (by omega)).1 (G.adj_symm (hends (by omega)).2) hhit
  have hit_le_of_notA : ∀ (M : List V) (W : Finset V), M.Nodup → M.length = 2 * m - 1 →
      W ⊆ M.toFinset → Disjoint A₀ W → m - 1 ≤ W.card → (A₀ ∩ M.toFinset).card ≤ m :=
    fun M W hnd hl hW hdj hWc => by
      have hsub : A₀ ∩ M.toFinset ⊆ M.toFinset \ W := fun z hz => Finset.mem_sdiff.mpr
        ⟨(Finset.mem_inter.mp hz).2, fun g =>
          Finset.disjoint_left.mp hdj (Finset.mem_inter.mp hz).1 g⟩
      have h1 := Finset.card_le_card hsub; have h2 := Finset.card_sdiff_add_card_inter M.toFinset W
      rw [Finset.inter_eq_right.mpr hW, List.toFinset_card_of_nodup hnd, hl] at h2; omega
  rcases bipartite_leftPath_or_evenCycle G (L := A₀) (M := B₀) hm hAB₀ (by omega) (by omega) with
    ⟨a, b, haA, hbB, hadjP⟩ | ⟨xEmb, uEmb, hxA, huB, hadjC⟩
  · left
    let xs : List V := (List.finRange m).map a; let ys : List V := (List.finRange (m - 1)).map b
    obtain ⟨hl, hnd, hmem, hch, hends⟩ := interleaveOdd_props (G := G) xs ys
      (by simp [xs]; omega) (by simp [xs, ys]; omega)
      ((List.nodup_finRange m).map a.injective) ((List.nodup_finRange (m - 1)).map b.injective)
      (fun z hzx hzy => by
        obtain ⟨i, _, rfl⟩ := List.mem_map.mp hzx; obtain ⟨j, _, ej⟩ := List.mem_map.mp hzy
        exact Finset.disjoint_left.mp hAB₀ (haA i) (ej ▸ hbB j))
      (fun i hi => by
        have hi' : i < m - 1 := by simpa [ys] using hi
        simpa [xs, ys] using And.intro (hadjP ⟨i, by omega⟩ ⟨i, hi'⟩ (.inl rfl))
          (G.adj_symm (hadjP ⟨i + 1, by omega⟩ ⟨i, hi'⟩ (.inr rfl))))
    refine finish_red (interleaveOdd xs ys) (by simp [xs] at hl; omega) hnd
      (fun g => ((hmem v).mp g).elim
        (fun h => by obtain ⟨i, _, e⟩ := List.mem_map.mp h; exact hvA₀ (e ▸ haA i))
        fun h => by obtain ⟨j, _, e⟩ := List.mem_map.mp h; exact hvB₀ (e ▸ hbB j))
      hch
      (fun p => ⟨(hends p).1 ▸ by
          simp only [xs, List.getElem_map, List.getElem_finRange]
          exact hA₀_adj _ (haA ⟨0, by omega⟩),
        (hends p).2 ▸ by
          simp only [xs, List.length_map, List.length_finRange, List.getElem_map,
            List.getElem_finRange]
          exact hA₀_adj _ (haA ⟨m - 1, by omega⟩)⟩)
      (hit_le_of_notA _ ys.toFinset hnd (by simp [xs] at hl; omega)
        (fun z hz => List.mem_toFinset.mpr ((hmem z).mpr (.inr (List.mem_toFinset.mp hz))))
        (Finset.disjoint_left.mpr fun z hzA hzy => by
          obtain ⟨j, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hzy)
          exact Finset.disjoint_left.mp hAB₀ hzA (hbB j))
        (by rw [List.toFinset_card_of_nodup ((List.nodup_finRange _).map b.injective)]; simp))
  by_contra hnone
  push Not at hnone; obtain ⟨hnoRed, hnoBlue⟩ := hnone
  let X : Finset V := Finset.univ.map xEmb; let U : Finset V := Finset.univ.map uEmb
  have hXsub : X ⊆ A₀ := fun z hz => by obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hz; exact hxA i
  have hUsub : U ⊆ B₀ := fun z hz => by obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hz; exact huB j
  have hXc : X.card = m := by simp [X]
  have hUc : U.card = m := by simp [U]
  set α : Finset V := A₀ \ X; set β : Finset V := B₀ \ U
  set D : Finset V := α ∪ β; set q := k - 1
  have hqm : m ≤ q := by omega
  have hαc : α.card = q + 1 := by
    have h1 := Finset.card_sdiff_add_card_inter A₀ X
    change α.card + _ = _ at h1; rw [Finset.inter_eq_right.mpr hXsub, hA₀c, hXc] at h1; omega
  have hβc : β.card = q - 1 := by
    have h1 := Finset.card_sdiff_add_card_inter B₀ U
    change β.card + _ = _ at h1; rw [Finset.inter_eq_right.mpr hUsub, hB₀c, hUc] at h1; omega
  have hαβ : Disjoint α β :=
    djSub Finset.sdiff_subset Finset.sdiff_subset hAB₀
  have hDc : D.card = 2 * q := by rw [Finset.card_union_of_disjoint hαβ, hαc, hβc]; omega
  have hvD : v ∉ D := fun g => (Finset.mem_union.mp g).elim
    (fun h => hvA₀ (Finset.sdiff_subset h)) (fun h => hvB₀ (Finset.sdiff_subset h))
  have hXD : Disjoint X D := Finset.disjoint_union_right.mpr
    ⟨disjoint_sdiff_self_right, djSub hXsub Finset.sdiff_subset hAB₀⟩
  have hUD : Disjoint U D := Finset.disjoint_union_right.mpr
    ⟨(djSub Finset.sdiff_subset hUsub hAB₀).symm, disjoint_sdiff_self_right⟩
  have hXU : Disjoint X U := djSub hXsub hUsub hAB₀; have hvX : v ∉ X := fun g => hvA₀ (hXsub g)
  have hvU : v ∉ U := fun g => hvB₀ (hUsub g)
  have blue_hub : ∀ z ∈ X ∪ U, ((insert v D).filter (Gᶜ.Adj z)).card ≤ q := fun z hz => by
    by_contra hgt
    have hk_le : k ≤ ((insert v D).filter (Gᶜ.Adj z)).card := by omega
    have hC_blue : ∃ (L : List V) (hLl : L.length = 2 * m), L.Nodup ∧
        (∀ w ∈ L, w ∈ X ∪ U) ∧ (∀ h0 : 0 < L.length, L[0]'h0 = z) ∧
        ∀ (i : ℕ) (hi : i < 2 * m),
          Gᶜ.Adj (L[i]'(by omega)) (L[(i + 1) % (2 * m)]'(hLl ▸ Nat.mod_lt _ (by omega))) := by
      let base : List V := (List.range (2 * m)).map fun t =>
        if ht : t < 2 * m then
          if t % 2 = 0 then xEmb ⟨t / 2, by omega⟩ else uEmb ⟨t / 2, by omega⟩
        else z
      have hbl : base.length = 2 * m := by simp [base]
      have hbnd : base.Nodup := List.nodup_iff_injective_getElem.mpr fun i j e => by
        have hi : i.1 < 2 * m := by simpa [base] using i.2
        have hj : j.1 < 2 * m := by simpa [base] using j.2
        simp only [base, List.getElem_map, List.getElem_range, dif_pos hi, dif_pos hj] at e
        split_ifs at e with c1 c2 c2
        · have h : i.1 / 2 = j.1 / 2 := congrArg Fin.val (xEmb.injective e)
          exact Fin.ext (by omega)
        · exfalso; exact Finset.disjoint_left.mp hXU
            (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
            (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, e.symm⟩)
        · exfalso; exact Finset.disjoint_left.mp hXU
            (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, e.symm⟩)
            (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
        · have h : i.1 / 2 = j.1 / 2 := congrArg Fin.val (uEmb.injective e)
          exact Fin.ext (by omega)
      have hb_adj : ∀ (t : ℕ) (ht : t < 2 * m),
          Gᶜ.Adj (base[t]'(by omega)) (base[(t + 1) % (2 * m)]'(hbl ▸ Nat.mod_lt _ (by omega))) :=
        fun t ht => by
        simp only [base, List.getElem_map, List.getElem_range, dif_pos ht,
          dif_pos (Nat.mod_lt (t + 1) (by omega : 0 < 2 * m))]
        by_cases hev : t % 2 = 0
        · have hmod : (t + 1) % (2 * m) = t + 1 := Nat.mod_eq_of_lt (by omega)
          have hodd : (t + 1) % 2 ≠ 0 := by omega
          have hdiv : (t + 1) / 2 = t / 2 := by omega
          simp only [hev, ↓reduceIte, hmod, hodd, hdiv]
          exact hadjC ⟨t / 2, by omega⟩ ⟨t / 2, by omega⟩ (.inl rfl)
        · by_cases hlast : t + 1 = 2 * m
          · have h0 : (t + 1) % (2 * m) = 0 := by rw [hlast, Nat.mod_self]
            simp only [hev, ↓reduceIte, h0, Nat.zero_mod, Nat.zero_div]
            exact Gᶜ.adj_symm (hadjC ⟨0, by omega⟩ ⟨t / 2, by omega⟩
              (.inr (by dsimp; rw [show t / 2 + 1 = m by omega, Nat.mod_self])))
          · have hmod : (t + 1) % (2 * m) = t + 1 := Nat.mod_eq_of_lt (by omega)
            have hev' : (t + 1) % 2 = 0 := by omega
            simp only [hev, ↓reduceIte, hmod, hev']
            exact Gᶜ.adj_symm (hadjC ⟨(t + 1) / 2, by omega⟩ ⟨t / 2, by omega⟩
              (.inr (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)))
      have hzb : z ∈ base := by
        rcases Finset.mem_union.mp hz with hzX | hzU
        · obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hzX
          exact List.mem_map.mpr ⟨2 * i.1, List.mem_range.mpr (by omega), by simp⟩
        · obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hzU
          exact List.mem_map.mpr ⟨2 * j.1 + 1, List.mem_range.mpr (by omega),
            by simp [Nat.add_mod, show 2 * j.1 + 1 = 1 + j.1 * 2 by omega, Nat.add_mul_div_right]⟩
      obtain ⟨r, hr, hzr⟩ := List.getElem_of_mem hzb; have hr' : r < 2 * m := hbl ▸ hr
      let L : List V := (List.range (2 * m)).map fun i =>
        base[(r + i) % (2 * m)]'(by rw [hbl]; exact Nat.mod_lt _ (by omega))
      refine ⟨L, by simp [L], List.nodup_iff_injective_getElem.mpr fun i j e => by
        have hi : i.1 < 2 * m := by simpa [L] using i.2
        have hj : j.1 < 2 * m := by simpa [L] using j.2
        simp only [L, List.getElem_map, List.getElem_range] at e
        exact Fin.ext (cyc_shift_inj hi hj (hbnd.getElem_inj_iff.mp e)),
        fun w hw => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp hw
          simp only [base, List.getElem_map, List.getElem_range,
            dif_pos (Nat.mod_lt (r + i) (by omega : 0 < 2 * m))]
          split_ifs
          · exact Finset.mem_union_left _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩)
          · exact Finset.mem_union_right _ (Finset.mem_map.mpr ⟨_, Finset.mem_univ _, rfl⟩),
        fun _ => by simp [L, Nat.mod_eq_of_lt hr', hzr],
        fun i hi => by
          have hst : ((r + i) % (2 * m) + 1) % (2 * m) = (r + (i + 1) % (2 * m)) % (2 * m) := by
            rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
          simpa only [L, List.getElem_map, List.getElem_range, ← hst] using
            hb_adj ((r + i) % (2 * m)) (Nat.mod_lt _ (by omega))⟩
    obtain ⟨L, hLl, hLnd, hLsub, hL0, hLadj⟩ := hC_blue; let Pset := (insert v D).filter (Gᶜ.Adj z)
    have hdjPL : Disjoint Pset L.toFinset := Finset.disjoint_left.mpr fun w hwP hwL => by
      have hw1 := (Finset.mem_filter.mp hwP).1
      rcases hLsub w (List.mem_toFinset.mp hwL) |> Finset.mem_union.mp with hwX | hwU
      · rcases Finset.mem_insert.mp hw1 with rfl | hwD
        exacts [hvX hwX, Finset.disjoint_left.mp hXD hwX hwD]
      · rcases Finset.mem_insert.mp hw1 with rfl | hwD
        exacts [hvU hwU, Finset.disjoint_left.mp hUD hwU hwD]
    have hhit0 : (Pset ∩ L.toFinset).card ≤ 0 := by
      rw [Finset.disjoint_iff_inter_eq_empty.mp hdjPL, Finset.card_empty]
    exact hnoBlue <| hasSubgraphCopy_of_anchored <|
      anchored_of_cycle_list (G := Gᶜ) (v := z) (n := 2 * m) (k := k) (r := 0) (by omega)
        (fun w hw => (Finset.mem_filter.mp hw).2) (by omega) hLl hLnd (hL0 (by omega))
        (fun i hi => hLadj i (hLl ▸ hi)) hhit0
  set S : V → Finset V := fun z => D.filter (G.Adj z)
  have hS_sub : ∀ z, S z ⊆ D := fun _ => Finset.filter_subset _ _
  have hS_props : ∀ z ∈ X ∪ U,
      q ≤ (S z).card ∧ ((S z).card = q → G.Adj v z) ∧ (S z ∩ α).Nonempty := fun z hz => by
    have hzn : z ∉ insert v D := fun g => by
      rcases Finset.mem_union.mp hz with hzX | hzU
      · exact (Finset.mem_insert.mp g).elim (fun e => hvX (e ▸ hzX))
          (Finset.disjoint_left.mp hXD hzX)
      · exact (Finset.mem_insert.mp g).elim (fun e => hvU (e ▸ hzU))
          (Finset.disjoint_left.mp hUD hzU)
    have hpart : ((insert v D).filter (G.Adj z)).card +
        ((insert v D).filter (Gᶜ.Adj z)).card = 2 * q + 1 := by
      have h1 := Finset.card_filter_add_card_filter_not (s := insert v D) (G.Adj z)
      have heq : (insert v D).filter (fun w => ¬ G.Adj z w) = (insert v D).filter (Gᶜ.Adj z) := by
        ext w; simp only [Finset.mem_filter, SimpleGraph.compl_adj]
        exact ⟨fun ⟨hw, hn⟩ => ⟨hw, fun e => hzn (e ▸ hw), hn⟩, fun ⟨hw, _, hn⟩ => ⟨hw, hn⟩⟩
      rw [heq, Finset.card_insert_of_notMem hvD, hDc] at h1; exact h1
    have hbl := blue_hub z hz
    have hred_ge : q + 1 ≤ ((insert v D).filter (G.Adj z)).card := by omega
    have hfi : (insert v D).filter (G.Adj z) =
        if G.Adj z v then insert v (S z) else S z := Finset.filter_insert _ _ _
    have hq_le : q ≤ (S z).card := by
      rw [hfi] at hred_ge; split_ifs at hred_ge
      · rw [Finset.card_insert_of_notMem (fun g => hvD (hS_sub z g))] at hred_ge; omega
      · omega
    have hq_adj : (S z).card = q → G.Adj v z := fun heq => by
      by_contra hnv
      have hnv' : ¬ G.Adj z v := fun g => hnv (G.adj_symm g)
      rw [hfi, if_neg hnv', heq] at hred_ge; omega
    have hα_ne : (S z ∩ α).Nonempty := Finset.card_pos.mp <| by
      have hd : Disjoint (S z ∩ α) (S z ∩ β) :=
        djSub Finset.inter_subset_right Finset.inter_subset_right hαβ
      have hu : (S z ∩ α) ∪ (S z ∩ β) = S z := by
        rw [← Finset.inter_union_distrib_left, Finset.inter_eq_left.mpr (hS_sub z)]
      have h1 : (S z ∩ α).card + (S z ∩ β).card = (S z).card := by
        rw [← Finset.card_union_of_disjoint hd, hu]
      have h2 := (Finset.card_le_card (Finset.inter_subset_right (s₁ := S z) (s₂ :=
        β))).trans hβc.le
      omega
    exact ⟨hq_le, hq_adj, hα_ne⟩
  have hS_adj : ∀ {z d}, d ∈ S z → G.Adj z d := fun h => (Finset.mem_filter.mp h).2
  have hα_v : ∀ a ∈ α, G.Adj v a := fun a ha => hA₀_adj a (Finset.sdiff_subset ha)
  have hX_v : ∀ x ∈ X, G.Adj v x := fun x hx => hA₀_adj x (hXsub hx)
  have hDA₀ : ∀ {d}, d ∈ D → (d ∈ A₀ ↔ d ∈ α) := fun hd =>
    ⟨fun hA => (Finset.mem_union.mp hd).resolve_right
      fun hβ => Finset.disjoint_left.mp hAB₀ hA (Finset.sdiff_subset hβ),
     fun hα => Finset.sdiff_subset hα⟩
  by_cases hconn : ∀ u ∈ U, ∀ w ∈ U,
      Relation.ReflTransGen (fun x y => x ∈ U ∧ y ∈ U ∧ (overlapGraph S).Adj x y) u w
  swap
  · exact (unbalanced_disconnected hm hk hnoRed hnoBlue hAB₀ hXsub hUsub hXc hUc hvA₀ hvB₀
      hA₀_adj hαc hβc finish_red hS_props hconn).elim
  by_cases hall_q : ∀ u ∈ U, (S u).card = q
  · obtain ⟨uF, dF, huU, _, hadjH⟩ := halfDensity_incidence_hamiltonPath U D S
      (by omega) hqm hUc hDc.le (fun u _ => hS_sub u)
      (fun u hu => (hS_props u (Finset.mem_union_right X hu)).1) hconn
    let us : List V := (List.finRange m).map uF; let ds : List V := (List.finRange (m - 1)).map dF
    have hp : IsIncPath U S us ds :=
      ⟨by simp [us]; omega, by simp [us, ds]; omega,
       (List.nodup_finRange m).map uF.injective, (List.nodup_finRange (m - 1)).map dF.injective,
       fun u hu => by obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu; exact huU i,
       fun j hj => by
         have hj' : j < m - 1 := by simpa [ds] using hj
         simpa [us, ds] using And.intro (hadjH ⟨j, by omega⟩ ⟨j, hj'⟩ (.inl rfl))
           (hadjH ⟨j + 1, by omega⟩ ⟨j, hj'⟩ (.inr rfl))⟩
    obtain ⟨hl, hnd, hmem, hch, hdD, hends⟩ := graphPath_of_isIncPath hUD hp
    have hsubA : A₀ ∩ (interleaveOdd us ds).toFinset ⊆ ds.toFinset := fun z hz => by
      obtain ⟨hzA, hzL⟩ := Finset.mem_inter.mp hz
      exact List.mem_toFinset.mpr (((hmem z).mp (List.mem_toFinset.mp hzL)).resolve_left
        fun g => by
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp g
          exact Finset.disjoint_left.mp hAB₀ hzA (hUsub (huU i)))
    have hhit : (A₀ ∩ (interleaveOdd us ds).toFinset).card ≤ m :=
      (Finset.card_le_card hsubA).trans (by
        rw [List.toFinset_card_of_nodup hp.2.choose_spec.2.1]; simp [ds])
    have hUv : ∀ u ∈ U, G.Adj v u := fun u hu =>
      (hS_props u (Finset.mem_union_right X hu)).2.1 (hall_q u hu)
    exact hnoRed <| finish_red (interleaveOdd us ds) (by simp [us] at hl; omega) hnd
      (fun g => ((hmem v).mp g).elim
        (fun h => hvU (hp.2.choose_spec.2.2.1 v h)) fun h => hvD (hdD v h))
      hch
      (fun p => ⟨(hends p).1 ▸ hUv _ (hp.2.choose_spec.2.2.1 _ (List.getElem_mem _)),
        (hends p).2 ▸ hUv _ (hp.2.choose_spec.2.2.1 _ (List.getElem_mem _))⟩)
      hhit
  push Not at hall_q; obtain ⟨u_star, hustar, hneq⟩ := hall_q
  have hbig : q + 1 ≤ (S u_star).card := by
    have := (hS_props u_star (Finset.mem_union_right X hustar)).1; omega
  rcases alpha_path_or_star_split hm hqm hUc hαc hβc hαβ (fun u _ => hS_sub u)
    (fun u hu => (hS_props u (Finset.mem_union_right X hu)).1) hustar hbig
    with ⟨us, ds, a₁, a₂, hp, husl, ha₁α, ha₂α, ha12, ha1d, ha2d, hendA⟩ |
      ⟨a₀, ha₀α, hSig2, hsplit⟩
  · obtain ⟨hl, hnd, hmem, hch, hdD, hends⟩ := graphPath_of_isIncPath hUD hp
    set L := interleaveOdd us ds; have hLl : L.length = 2 * m - 3 := by omega
    have hLpos : 0 < L.length := by omega
    have ha1L : a₁ ∉ L := fun g => ((hmem a₁).mp g).elim
      (fun h => Finset.disjoint_left.mp hUD (hp.2.choose_spec.2.2.1 a₁ h)
        (Finset.mem_union_left β ha₁α))
      ha1d
    have ha2L : a₂ ∉ L := fun g => ((hmem a₂).mp g).elim
      (fun h => Finset.disjoint_left.mp hUD (hp.2.choose_spec.2.2.1 a₂ h)
        (Finset.mem_union_left β ha₂α))
      ha2d
    let M : List V := (a₁ :: L) ++ [a₂]
    have hMnd : M.Nodup := List.nodup_append.mpr
      ⟨List.nodup_cons.mpr ⟨ha1L, hnd⟩, List.nodup_singleton a₂, fun x hx y hy e => by
        obtain rfl := List.mem_singleton.mp hy
        exact (List.mem_cons.mp hx).elim (fun h => ha12 (h.symm.trans e))
          (fun h => ha2L (e ▸ h))⟩
    have hMch : M.IsChain G.Adj := isChain_append_singleton
      (isChain_two_append (l₁ := [a₁]) (List.isChain_singleton a₁) hch fun _ p₂ => by
        simpa [(hends p₂).1] using G.adj_symm (hS_adj (hendA (by omega)).1))
      fun _ => by
        rw [getCons a₁ L _ (L.length - 1) _ (by simp; omega), (hends hLpos).2]
        exact hS_adj (hendA (by omega)).2
    have hsubA : A₀ ∩ M.toFinset ⊆ insert a₁ (insert a₂ ds.toFinset) := fun z hz => by
      obtain ⟨hzA, hzM⟩ := Finset.mem_inter.mp hz
      rcases List.mem_append.mp (List.mem_toFinset.mp hzM) with h1 | h2
      · rcases List.mem_cons.mp h1 with rfl | hL
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (List.mem_toFinset.mpr
            (((hmem z).mp hL).resolve_left fun g =>
              Finset.disjoint_left.mp hAB₀ hzA (hUsub (hp.2.choose_spec.2.2.1 z g)))))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _ |> fun h =>
          List.mem_singleton.mp h2 ▸ h)
    have hhit : (A₀ ∩ M.toFinset).card ≤ m := (Finset.card_le_card hsubA).trans (by
      have c1 := Finset.card_insert_le a₁ (insert a₂ ds.toFinset)
      have c2 := Finset.card_insert_le a₂ ds.toFinset
      rw [List.toFinset_card_of_nodup hp.2.choose_spec.2.1] at c2; have := hp.2.choose; omega)
    exact hnoRed <| finish_red M (by simp [M, hLl]; omega) hMnd
      (fun g => (List.mem_append.mp g).elim
        (fun h => (List.mem_cons.mp h).elim (fun e => hvA₀ (e ▸ Finset.sdiff_subset ha₁α))
          fun hL => ((hmem v).mp hL).elim (fun u => hvU (hp.2.choose_spec.2.2.1 v u))
            fun d => hvD (hdD v d))
        fun h => hvA₀ (List.mem_singleton.mp h ▸ Finset.sdiff_subset ha₂α))
      hMch
      (fun _ => ⟨hα_v a₁ ha₁α, by simpa [M] using hα_v a₂ ha₂α⟩)
      hhit
  · set SigSet : Finset V := U.filter fun u => S u = insert a₀ β
    set W₀ : Finset V := U \ SigSet; set σ := SigSet.card
    have ha₀β : a₀ ∉ β := fun g => Finset.disjoint_left.mp hαβ ha₀α g
    have hSig_card_S : ∀ u ∈ SigSet, (S u).card = q := fun u hu => by
      rw [(Finset.mem_filter.mp hu).2, Finset.card_insert_of_notMem ha₀β, hβc]; omega
    have hSig_v : ∀ u ∈ SigSet, G.Adj v u := fun u hu =>
      (hS_props u (Finset.mem_union_right X (Finset.mem_filter.mp hu).1)).2.1 (hSig_card_S u hu)
    have hu_in_W : u_star ∈ W₀ := Finset.mem_sdiff.mpr
      ⟨hustar, fun g => by have := hSig_card_S u_star g; omega⟩
    have hW₀_α : ∀ w ∈ W₀, S w ⊆ α ∧ q ≤ (S w).card := fun w hw => by
      obtain ⟨hwU, hwn⟩ := Finset.mem_sdiff.mp hw
      exact ⟨(hsplit w hwU).resolve_left fun e => hwn (Finset.mem_filter.mpr ⟨hwU, e⟩),
        (hS_props w (Finset.mem_union_right X hwU)).1⟩
    have hu_Sα : S u_star = α := Finset.eq_of_subset_of_card_le (hW₀_α u_star hu_in_W).1 (by omega)
    have hσ_sum : σ + W₀.card = m := by
      have h1 := Finset.card_sdiff_add_card_inter U SigSet
      change W₀.card + _ = _ at h1
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hUc] at h1
      change W₀.card + σ = m at h1; omega
    have hσ_le : σ ≤ m - 1 := by have := Finset.card_pos.mpr ⟨u_star, hu_in_W⟩; omega
    have hSig_adj : ∀ u ∈ SigSet, ∀ d ∈ insert a₀ β, G.Adj u d := fun u hu d hd =>
      hS_adj ((Finset.mem_filter.mp hu).2 ▸ hd)
    have w0_walk : ∀ (F : Finset V) (w_in w_out : V), F.card ≤ 2 →
        w_in ∈ W₀ → w_out ∈ W₀ →
        ((W₀.card = 1 ∧ w_in = w_out) ∨ (2 ≤ W₀.card ∧ w_in ≠ w_out)) →
        ∃ L : List V, L.length = 2 * W₀.card - 1 ∧ L.Nodup ∧ W₀ ⊆ L.toFinset ∧
          (∀ z ∈ L, z ∈ W₀ ∨ z ∈ α \ F) ∧ L.IsChain G.Adj ∧
          (∀ p : 0 < L.length, L[0]'p = w_in ∧ L[L.length - 1]'(by omega) = w_out) :=
      fun F w_in w_out hFc hwin hwout hcond => by
        rcases hcond with ⟨h1, rfl⟩ | ⟨h2, hne⟩
        · refine ⟨[w_in], by simp [h1], List.nodup_singleton w_in, fun w hw => ?_,
            fun z hz => .inl (List.mem_singleton.mp hz ▸ hwin), List.isChain_singleton w_in,
            fun _ => ⟨rfl, rfl⟩⟩
          obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1; rw [hz] at hw hwin
          exact List.mem_toFinset.mpr (List.mem_singleton.mpr
            ((Finset.mem_singleton.mp hw).trans (Finset.mem_singleton.mp hwin).symm))
        · let mid := ((W₀.erase w_in).erase w_out).toList
          let ws : List V := w_in :: (mid ++ [w_out])
          have hwsl : ws.length = W₀.card := by
            simp [ws, mid, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hwout⟩),
              Finset.card_erase_of_mem hwin]; omega
          have hwsnd : ws.Nodup := List.nodup_cons.mpr
            ⟨fun g => (List.mem_append.mp g).elim
              (fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase
                (Finset.mem_toList.mp h))).1 rfl) fun h => hne (List.mem_singleton.mp h),
             List.nodup_append.mpr ⟨Finset.nodup_toList _, List.nodup_singleton w_out,
              fun a ha b hb e => (Finset.mem_erase.mp (Finset.mem_toList.mp ha)).1
                (e.trans (List.mem_singleton.mp hb))⟩⟩
          have hwsW : ∀ w ∈ ws, w ∈ W₀ := fun w hw => (List.mem_cons.mp hw).elim (· ▸ hwin)
            fun g => (List.mem_append.mp g).elim
              (fun h => Finset.mem_of_mem_erase (Finset.mem_of_mem_erase (Finset.mem_toList.mp h)))
              fun h => List.mem_singleton.mp h ▸ hwout
          let Fs : List (Finset V) := (List.range (W₀.card - 1)).map fun i =>
            if hi0 : i < W₀.card - 1 then
              (S (ws[i]'(by omega)) ∩ S (ws[i + 1]'(by omega))) \ F
            else ∅
          obtain ⟨ds, hdsl, hdsnd, hdsm⟩ := exists_distinct_reps_list Fs fun i hi => by
            have hi' : i < W₀.card - 1 := by simpa [Fs] using hi
            simp only [Fs, List.getElem_map, List.getElem_range, dif_pos hi']
            set w1 := ws[i]'(by omega); set w2 := ws[i + 1]'(by omega)
            obtain ⟨h1a, h1q⟩ := hW₀_α w1 (hwsW w1 (List.getElem_mem _))
            obtain ⟨h2a, h2q⟩ := hW₀_α w2 (hwsW w2 (List.getElem_mem _))
            have c1 := Finset.card_union_add_card_inter (S w1) (S w2)
            have c2 := (Finset.card_le_card (Finset.union_subset h1a h2a)).trans hαc.le
            have c3 := Finset.card_sdiff_add_card_inter (S w1 ∩ S w2) F
            have c4 := (Finset.card_le_card
              (Finset.inter_subset_right (s₁ := S w1 ∩ S w2) (s₂ := F))).trans hFc
            change ((S w1 ∩ S w2) \ F).card + (S w1 ∩ S w2 ∩ F).card = (S w1 ∩ S w2).card at c3
            omega
          have hdsl' : ds.length = W₀.card - 1 := by simpa [Fs] using hdsl
          have hdsAF : ∀ d ∈ ds, d ∈ α \ F := fun d hd => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd; have hi' : i < W₀.card - 1 := by omega
            have hm' := hdsm i (by simp only [Fs, List.length_map, List.length_range]; exact hi')
            simp only [Fs, List.getElem_map, List.getElem_range, dif_pos hi'] at hm'
            exact Finset.mem_sdiff.mpr ⟨(hW₀_α _ (hwsW _ (List.getElem_mem _))).1
              (Finset.mem_inter.mp (Finset.mem_sdiff.mp hm').1).1, (Finset.mem_sdiff.mp hm').2⟩
          obtain ⟨hl, hnd, hmem, hch, hends⟩ := interleaveOdd_props (G := G) ws ds
            (by omega) (by omega) hwsnd hdsnd
            (fun z hzw hzd => Finset.disjoint_left.mp hUD
              (Finset.sdiff_subset (hwsW z hzw))
              (Finset.mem_union_left β (Finset.sdiff_subset (hdsAF z hzd))))
            (fun i hi => by
              have hi' : i < W₀.card - 1 := by omega
              have hm' := hdsm i (by simp only [Fs, List.length_map, List.length_range]; exact hi')
              simp only [Fs, List.getElem_map, List.getElem_range, dif_pos hi'] at hm'
              obtain ⟨g1, g2⟩ := Finset.mem_inter.mp (Finset.mem_sdiff.mp hm').1
              exact ⟨hS_adj g1, G.adj_symm (hS_adj g2)⟩)
          have hWws : ∀ w ∈ W₀, w ∈ ws := fun w hw => by
            by_cases e1 : w = w_in
            · exact e1 ▸ List.mem_cons_self
            · by_cases e2 : w = w_out
              · exact List.mem_cons_of_mem _ (List.mem_append_right _ (e2 ▸ List.mem_singleton_self
                _))
              · exact List.mem_cons_of_mem _ (List.mem_append_left _ (Finset.mem_toList.mpr
                  (Finset.mem_erase.mpr ⟨e2, Finset.mem_erase.mpr ⟨e1, hw⟩⟩)))
          refine ⟨_, by omega, hnd, fun w hw =>
            List.mem_toFinset.mpr ((hmem w).mpr (.inl (hWws w hw))),
            fun z hz => ((hmem z).mp hz).imp (hwsW z) (hdsAF z), hch,
            fun p => ⟨(hends p).1, (hends p).2.trans ?_⟩⟩
          have hml : mid.length = W₀.card - 2 := by
            simp [mid, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hwout⟩),
              Finset.card_erase_of_mem hwin]; omega
          refine (getCons w_in _ _ (W₀.card - 2) _ (by omega)).trans ?_
          rw [List.getElem_append_right (by omega)]; simp [hml]
    by_cases hx_ex : ∃ x₁ ∈ X, (S x₁ ∩ (α.erase a₀)).Nonempty
    · obtain ⟨x₁, hx₁X, a₁, ha₁m⟩ := hx_ex
      obtain ⟨ha₁x, ha₁e⟩ := Finset.mem_inter.mp ha₁m
      obtain ⟨ha10, ha₁α⟩ := Finset.mem_erase.mp ha₁e
      have hpair : ∃ w_in w_out, w_in ∈ W₀ ∧ w_out ∈ W₀ ∧ a₁ ∈ S w_in ∧ a₀ ∈ S w_out ∧
          ((W₀.card = 1 ∧ w_in = w_out) ∨ (2 ≤ W₀.card ∧ w_in ≠ w_out)) := by
        rcases eq_or_lt_of_le (show 1 ≤ W₀.card by omega) with hw1 | hw2
        · exact ⟨u_star, u_star, hu_in_W, hu_in_W, hu_Sα ▸ ha₁α, hu_Sα ▸ ha₀α, .inl ⟨hw1.symm, rfl⟩⟩
        · obtain ⟨w', hw'⟩ := Finset.card_pos.mp
            (show 0 < (W₀.erase u_star).card by rw [Finset.card_erase_of_mem hu_in_W]; omega)
          obtain ⟨nw, hw'W⟩ := Finset.mem_erase.mp hw'; by_cases h1 : a₁ ∈ S w'
          · exact ⟨w', u_star, hw'W, hu_in_W, h1, hu_Sα ▸ ha₀α, .inr ⟨hw2, nw⟩⟩
          · have h0 : a₀ ∈ S w' := by
              by_contra h0
              obtain ⟨hwa, hwq⟩ := hW₀_α w' hw'W
              have hsub' : S w' ⊆ (α.erase a₀).erase a₁ := fun d hd =>
                Finset.mem_erase.mpr ⟨fun e => h1 (e ▸ hd),
                  Finset.mem_erase.mpr ⟨fun e => h0 (e ▸ hd), hwa hd⟩⟩
              have hle := Finset.card_le_card hsub'
              rw [Finset.card_erase_of_mem ha₁e, Finset.card_erase_of_mem ha₀α, hαc] at hle; omega
            exact ⟨u_star, w', hu_in_W, hw'W, hu_Sα ▸ ha₁α, h0, .inr ⟨hw2, nw.symm⟩⟩
      obtain ⟨w_in, w_out, hwin, hwout, ha₁w, ha₀w, hcond⟩ := hpair
      obtain ⟨Lw, hlw, hndw, hWsub, hmw, hchw, hew⟩ :=
        w0_walk {a₀, a₁} w_in w_out Finset.card_le_two hwin hwout hcond
      obtain ⟨Lσ, hlσ, hndσ, hmσ, hchσ, heσ⟩ := complete_bip_odd_path (G := G)
        (P := SigSet) (Q := β) (r := σ - 1) (by omega) (by omega) (by omega)
        (djSub (Finset.filter_subset _ _) Finset.subset_union_right hUD)
        (fun u hu b hb => hSig_adj u hu b (Finset.mem_insert_of_mem hb))
      let M : List V := [x₁, a₁] ++ (Lw ++ (a₀ :: Lσ))
      have hMch : M.IsChain G.Adj := isChain_two_append
        (List.isChain_cons_cons.mpr ⟨hS_adj ha₁x, List.isChain_singleton a₁⟩)
        (isChain_two_append hchw
          (isChain_two_append (l₁ := [a₀]) (List.isChain_singleton a₀) hchσ fun _ p₂ =>
            by simpa using G.adj_symm (hSig_adj _ (heσ p₂).1 a₀ (Finset.mem_insert_self _ _)))
          fun p₁ _ => by simpa [(hew p₁).2] using hS_adj ha₀w)
        fun _ p₂ => by
          rw [List.getElem_append_left (by omega), (hew (by omega)).1]
          simpa using G.adj_symm (hS_adj ha₁w)
      have dj_a0σ : a₀ ∉ Lσ := fun g => (hmσ a₀ g).elim
        (fun h => Finset.disjoint_left.mp hUD (Finset.filter_subset _ _ h)
          (Finset.mem_union_left β ha₀α)) ha₀β
      have dj_wσ : ∀ z ∈ Lw, z ∉ a₀ :: Lσ := fun z hzw g => by
        rcases hmw z hzw with hzW | hzA
        · rcases List.mem_cons.mp g with rfl | hσ
          · exact Finset.disjoint_left.mp hUD (Finset.sdiff_subset hzW) (Finset.mem_union_left β
            ha₀α)
          · exact (hmσ z hσ).elim (fun h => (Finset.mem_sdiff.mp hzW).2 h)
              fun h => Finset.disjoint_left.mp hUD (Finset.sdiff_subset hzW)
                (Finset.mem_union_right α h)
        · rcases List.mem_cons.mp g with rfl | hσ
          · exact (Finset.mem_sdiff.mp hzA).2 (by simp)
          · exact (hmσ z hσ).elim
              (fun h => Finset.disjoint_left.mp hUD (Finset.filter_subset _ _ h)
                (Finset.mem_union_left β (Finset.sdiff_subset hzA)))
              (Finset.disjoint_left.mp hαβ (Finset.sdiff_subset hzA))
      have x1a1 : x₁ ≠ a₁ := fun e => Finset.disjoint_left.mp hXD hx₁X
        (e ▸ Finset.mem_union_left β ha₁α)
      have hMnd : M.Nodup := List.nodup_append.mpr
        ⟨by simp [x1a1],
         List.nodup_append.mpr ⟨hndw, List.nodup_cons.mpr ⟨dj_a0σ, hndσ⟩,
           fun a ha b hb e => dj_wσ a ha (e ▸ hb)⟩,
         fun z hz1 w hzr e => by
           subst e; have h12 : z = x₁ ∨ z = a₁ := by simpa using hz1
           rcases List.mem_append.mp hzr with hzw | hσ'
           · rcases h12 with rfl | rfl
             · exact (hmw z hzw).elim
                 (fun h => Finset.disjoint_left.mp hXU hx₁X (Finset.sdiff_subset h))
                 fun h => Finset.disjoint_left.mp hXD hx₁X
                   (Finset.mem_union_left β (Finset.sdiff_subset h))
             · exact (hmw z hzw).elim
                 (fun h => Finset.disjoint_left.mp hUD (Finset.sdiff_subset h)
                   (Finset.mem_union_left β ha₁α))
                 fun h => (Finset.mem_sdiff.mp h).2 (by simp)
           · rcases List.mem_cons.mp hσ' with rfl | hσ
             · exact h12.elim
                 (fun e => Finset.disjoint_left.mp hXD hx₁X (e ▸ Finset.mem_union_left β ha₀α))
                 (fun e => ha10 e.symm)
             · rcases h12 with rfl | rfl
               · exact (hmσ z hσ).elim
                   (fun h => Finset.disjoint_left.mp hXU hx₁X (Finset.filter_subset _ _ h))
                   fun h => Finset.disjoint_left.mp hXD hx₁X (Finset.mem_union_right α h)
               · exact (hmσ z hσ).elim
                   (fun h => Finset.disjoint_left.mp hUD (Finset.filter_subset _ _ h)
                     (Finset.mem_union_left β ha₁α))
                   (Finset.disjoint_left.mp hαβ ha₁α)⟩
      have hnotA_ge : m - 1 ≤ (M.toFinset \ A₀).card := by
        have hsubA : A₀ ∩ M.toFinset ⊆ ({x₁, a₁, a₀} : Finset V) ∪ (Lw.toFinset \ W₀) :=
          fun z hz => by
            obtain ⟨hzA, hzM⟩ := Finset.mem_inter.mp hz
            rcases List.mem_append.mp (List.mem_toFinset.mp hzM) with h1 | hr
            · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
              exact Finset.mem_union_left _ (by rcases h1 with rfl | rfl <;> simp)
            · rcases List.mem_append.mp hr with hw | hσ'
              · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hw,
                  fun g => Finset.disjoint_left.mp hAB₀ hzA (hUsub (Finset.sdiff_subset g))⟩)
              · rcases List.mem_cons.mp hσ' with rfl | hσ
                · exact Finset.mem_union_left _ (by simp)
                · exfalso; exact (hmσ z hσ).elim
                    (fun g => Finset.disjoint_left.mp hAB₀ hzA (hUsub (Finset.filter_subset _ _ g)))
                    fun g => Finset.disjoint_left.mp hAB₀ hzA (Finset.sdiff_subset g)
        have hLw_sdiff : (Lw.toFinset \ W₀).card = W₀.card - 1 := by
          have := Finset.card_sdiff_add_card_inter Lw.toFinset W₀
          rw [Finset.inter_eq_right.mpr hWsub, List.toFinset_card_of_nodup hndw, hlw] at this; omega
        have := (Finset.card_le_card hsubA).trans (Finset.card_union_le _ _)
        have : ({x₁, a₁, a₀} : Finset V).card ≤ 3 :=
          (Finset.card_insert_le _ _).trans (Nat.succ_le_succ Finset.card_le_two)
        have := Finset.card_sdiff_add_card_inter M.toFinset A₀
        rw [Finset.inter_comm, List.toFinset_card_of_nodup hMnd] at this
        have hMl : M.length = 2 * m - 1 := by simp [M, hlw, hlσ]; omega
        omega
      have hMl : M.length = 2 * m - 1 := by simp [M, hlw, hlσ]; omega
      have hhit : (A₀ ∩ M.toFinset).card ≤ m := by
        have := Finset.card_sdiff_add_card_inter M.toFinset A₀
        rw [Finset.inter_comm, List.toFinset_card_of_nodup hMnd, hMl] at this; omega
      exact hnoRed <| finish_red M hMl hMnd
        (fun g => by
          rcases List.mem_append.mp g with h1 | hr
          · simp only [List.mem_cons, List.mem_nil_iff, or_false] at h1
            rcases h1 with rfl | rfl
            exacts [hvX hx₁X, hvA₀ (Finset.sdiff_subset ha₁α)]
          · rcases List.mem_append.mp hr with hw | hσ'
            · exact (hmw v hw).elim (fun h => hvU (Finset.sdiff_subset h))
                fun h => hvA₀ (Finset.sdiff_subset (Finset.sdiff_subset h))
            · rcases List.mem_cons.mp hσ' with rfl | hσ
              · exact hvA₀ (Finset.sdiff_subset ha₀α)
              · exact (hmσ v hσ).elim (fun h => hvU (Finset.filter_subset _ _ h))
                  fun h => hvB₀ (Finset.sdiff_subset h))
        hMch
        (fun _ => ⟨hX_v x₁ hx₁X, by
          have hlast : M[M.length - 1]'(by omega) = Lσ[Lσ.length - 1]'(by omega) := by
            have em : M = (x₁ :: a₁ :: Lw) ++ (a₀ :: Lσ) := by simp [M]
            simp only [em]; rw [List.getElem_append_right (by simp [hlσ])]
            exact getCons a₀ Lσ _ (Lσ.length - 1) _ (by simp [hlσ]; omega)
          rw [hlast]; exact hSig_v _ (heσ (by omega)).2⟩)
        hhit
    · have hX_β : ∀ x ∈ X, ∀ b ∈ β, G.Adj x b := fun x hx b hb => by
        have hsub' : S x ⊆ insert a₀ β := fun d hd => by
          rcases Finset.mem_union.mp (hS_sub x hd) with hdα | hdβ
          · by_cases ed : d = a₀
            · exact ed ▸ Finset.mem_insert_self _ _
            · exact (hx_ex ⟨x, hx, d,
                Finset.mem_inter.mpr ⟨hd, Finset.mem_erase.mpr ⟨ed, hdα⟩⟩⟩).elim
          · exact Finset.mem_insert_of_mem hdβ
        have heq : S x = insert a₀ β := Finset.eq_of_subset_of_card_le hsub' (by
          rw [Finset.card_insert_of_notMem ha₀β, hβc]
          have := (hS_props x (Finset.mem_union_left U hx)).1; omega)
        exact hS_adj (heq ▸ Finset.mem_insert_of_mem hb)
      obtain ⟨X', sX', cX'⟩ := Finset.exists_subset_card_eq (s := X) (n := m - σ) (by omega)
      have hPc : (X' ∪ SigSet).card = m := by
        rw [Finset.card_union_of_disjoint (djSub sX' (Finset.filter_subset _ _) hXU), cX']
        exact Nat.sub_add_cancel (by omega)
      obtain ⟨M, hMl, hMnd, hMm, hMch, hMe⟩ := complete_bip_odd_path (G := G)
        (P := X' ∪ SigSet) (Q := β) (r := m) (by omega) hPc.ge (by omega)
        (Finset.disjoint_union_left.mpr
          ⟨djSub sX' Finset.subset_union_right hXD,
           djSub (Finset.filter_subset _ _) Finset.subset_union_right hUD⟩)
        (fun z hz b hb => (Finset.mem_union.mp hz).elim (fun g => hX_β z (sX' g) b hb)
          fun g => hSig_adj z g b (Finset.mem_insert_of_mem hb))
      have hPv : ∀ z ∈ X' ∪ SigSet, G.Adj v z := fun z hz =>
        (Finset.mem_union.mp hz).elim (fun g => hX_v z (sX' g)) (hSig_v z)
      have hsubA : A₀ ∩ M.toFinset ⊆ X' := fun z hz => by
        obtain ⟨hzA, hzM⟩ := Finset.mem_inter.mp hz
        rcases hMm z (List.mem_toFinset.mp hzM) with hp | hq
        · exact (Finset.mem_union.mp hp).resolve_right fun g =>
            Finset.disjoint_left.mp hAB₀ hzA (hUsub (Finset.filter_subset _ _ g))
        · exact (Finset.disjoint_left.mp hAB₀ hzA (Finset.sdiff_subset hq)).elim
      exact hnoRed <| finish_red M hMl hMnd
        (fun g => (hMm v g).elim (fun hp => (Finset.mem_union.mp hp).elim
          (fun hx => hvX (sX' hx)) fun hu => hvU (Finset.filter_subset _ _ hu))
          fun hq => hvB₀ (Finset.sdiff_subset hq))
        hMch (fun p => ⟨hPv _ (hMe p).1, hPv _ (hMe p).2⟩)
        ((Finset.card_le_card hsubA).trans (by rw [cX']; omega))

/-- **Main Ramsey Upper Bound**: for every even `n ≥ 6` and every `k ≥ n / 2 + 1`, every
two-coloring of the edges of `K_{2k + n - 1}` contains a monochromatic copy of `C_n^k`. -/
theorem pendantCycle_isRamseyUpper {n k : ℕ} (hn : 6 ≤ n) (heven : Even n) (hk : n / 2 + 1 ≤ k) :
    IsRamseyUpper (pendantCycle n k) (2 * k + n - 1) := by
  obtain ⟨m, rfl⟩ := heven; have en : m + m = 2 * m := by omega
  rw [en] at hn hk ⊢; have hm : 3 ≤ m := by omega
  have hkm : m + 1 ≤ k := by omega
  intro G
  classical
  set h := k + m - 1
  have hcard : Fintype.card (Fin (2 * k + 2 * m - 1)) = 2 * h + 1 := by
    rw [Fintype.card_fin]; omega
  rcases regular_or_high_degree G hcard with ⟨_, hreg⟩ | hG | hGc
  · rcases pendantCycle_balanced_anchored G hm (by omega)
        (by rw [Fintype.card_fin]; omega) (fun x => (hreg x).1) ⟨0, by omega⟩ with hred | hblue
    exacts [.inl (hasSubgraphCopy_of_anchored hred), .inr (hasSubgraphCopy_of_anchored hblue)]
  · exact pendantCycle_unbalanced_monochromatic G hm hkm (Fintype.card_fin _)
      (let ⟨v, hv⟩ := hG; ⟨v, by omega⟩)
  · rcases pendantCycle_unbalanced_monochromatic Gᶜ hm hkm (Fintype.card_fin _)
      (let ⟨v, hv⟩ := hGc; ⟨v, by omega⟩) with hblue | hred
    · exact .inr hblue
    · rw [compl_compl] at hred; exact .inl hred

/-- **Exact Diagonal Ramsey Number of `C_n^k`**: for every even `n ≥ 6` and every `k ≥ n / 2 + 1`
(regardless of the parity of `k + n / 2`), `R(C_n^k) = 2 * k + n - 1`. -/
theorem pendantCycle_ramsey_eq {n k : ℕ} (hn : 6 ≤ n) (heven : Even n) (hk : n / 2 + 1 ≤ k) :
    diagonalRamsey (pendantCycle n k) = 2 * k + n - 1 :=
  le_antisymm (Nat.sInf_le (pendantCycle_isRamseyUpper hn heven hk))
    (pendantCycle_ramsey_ge_two_mul_add_sub_one (by omega) heven (by omega))

/-- **Exact Diagonal Ramsey Number of the Broom `B_{k, n}`**: for every even `n ≥ 6` and every
`k ≥ n / 2 + 1`, `R(B_{k, n}) = 2 * k + n - 1`. -/
theorem broomGraph_ramsey_eq {n k : ℕ} (hn : 6 ≤ n) (heven : Even n) (hk : n / 2 + 1 ≤ k) :
    diagonalRamsey (broomGraph k n) = 2 * k + n - 1 :=
  le_antisymm
    (Nat.sInf_le (isRamseyUpper_mono_graph (broomGraph_le_pendantCycle (by omega))
      (pendantCycle_isRamseyUpper hn heven hk)))
    (broomGraph_ramsey_ge_two_mul_add_sub_one (by omega) heven (by omega))

/-- **Broom-Closure Invariance**: for every even `n ≥ 6` and every `k ≥ n / 2 + 1`, closing the
broom `B_{k, n}` into the unicyclic graph `C_n^k` leaves the two-color diagonal Ramsey number
unchanged: `R(C_n^k) = R(B_{k, n})`. -/
theorem pendantCycle_ramsey_eq_broomGraph_ramsey {n k : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hk : n / 2 + 1 ≤ k) :
    diagonalRamsey (pendantCycle n k) = diagonalRamsey (broomGraph k n) :=
  (pendantCycle_ramsey_eq hn heven hk).trans (broomGraph_ramsey_eq hn heven hk).symm

/-- **Refutation of the Odd-Parity Half of Conjecture 4.2 of Low and Kapbasov (2026)**: for every
even `n ≥ 6` and every `k ≥ n / 2` such that `k + n / 2` is odd, `R(C_n^k)` falls strictly below
the star Ramsey number `R(K_{1, k + n / 2}) = 2 * k + n` by exactly `1`:
`R(C_n^k) + 1 = R(K_{1, k + n / 2})`. -/
theorem low_kapbasov_conjecture_refuted_of_odd {n k : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hk : n / 2 ≤ k) (hodd : Odd (k + n / 2)) :
    diagonalRamsey (pendantCycle n k) + 1 = diagonalRamsey (starGraph (k + n / 2)) := by
  have hk_strict : n / 2 + 1 ≤ k := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exfalso; obtain ⟨r, hr⟩ := hodd; omega
    · exact hlt
  have hnot_even : ¬ Even (k + n / 2) := Nat.not_even_iff_odd.mpr hodd
  rw [pendantCycle_ramsey_eq hn heven hk_strict, starGraph_ramsey_eq (by omega), if_neg hnot_even]
  obtain ⟨m, rfl⟩ := heven; omega

/-- **Resolution of the Even-Parity Half of Conjecture 4.2 of Low and Kapbasov (2026)** for all
`k ≥ n / 2 + 1`: for every even `n ≥ 6` and every `k ≥ n / 2 + 1` with `k + n / 2` even,
`R(C_n^k) = R(K_{1, k + n / 2}) = 2 * k + n - 1`. -/
theorem low_kapbasov_conjecture_even {n k : ℕ} (hn : 6 ≤ n) (heven : Even n)
    (hk : n / 2 + 1 ≤ k) (hevenSum : Even (k + n / 2)) :
    diagonalRamsey (pendantCycle n k) = diagonalRamsey (starGraph (k + n / 2)) := by
  rw [pendantCycle_ramsey_eq hn heven hk, starGraph_ramsey_eq (by omega), if_pos hevenSum]
  obtain ⟨m, rfl⟩ := heven; omega

/-- **Affirmative Resolution of Question 6.1 of Shah (arXiv:2612.03131)**: for every even `n ≥ 8`
and every `k ≥ n / 2` with `k + n / 2` odd, `R(C_n^k) = 2 * k + n - 1`. -/
theorem arxiv_2612_03131_question :
    ∀ n k : ℕ, 8 ≤ n → Even n → n / 2 ≤ k → Odd (k + n / 2) →
      diagonalRamsey (pendantCycle n k) = 2 * k + n - 1 := by
  intro n k hn heven hk hodd
  have hk_strict : n / 2 + 1 ≤ k := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exfalso; obtain ⟨r, hr⟩ := hodd; omega
    · exact hlt
  exact pendantCycle_ramsey_eq (by omega) heven hk_strict

end Arxiv261203131

end
