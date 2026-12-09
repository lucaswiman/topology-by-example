/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import TopologyByExample.OpenProblems.RecentProgress2
public import TopologyByExample.Theorems.PolishSpacesBrouwerDim
public import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Michael's selection theorem fails for convex `G_δ` targets

Problem TBE-OP-0153 asks whether every lower semicontinuous map `Φ` from a paracompact Hausdorff
space into a `G_δ` subset `Y` of a Banach space, with nonempty convex values closed in `Y`, has a
continuous selection. Filippov answered Michael's question in the negative with a compact metrizable
domain and a convex `Y`. We formalize a variant of his example in which the space of probability
measures on `[0, 1]` is replaced by a countable product of finite simplices.

## The example

* The domain `X` is the product `∏ₙ Δₙ` of the standard simplices `Δₙ ⊆ ℝⁿ⁺¹`, realized as the set
  `simplexProd` of functions `x : ℕ × ℕ → ℝ` with `x ≥ 0`, `x (n, i) = 0` for `i > n` and
  `∑_{i ≤ n} x (n, i) = 1`. It is compact, hence paracompact.
* The Banach space is `B = ℕ × ℕ →ᵇ ℝ` with the supremum norm; a point `z` of `X` is encoded as
  `k ↦ z k / 2 ^ k.1`, and `decode b k = 2 ^ k.1 * b k`.
* `Y` consists of the encoded points `b` with `sup_k (k.1 + 1) * decode b k = ∞`. It is convex and
  `G_δ`, and it misses the encoding of the point `unif` that is uniform on every block.
* `Φ x` is the set of points of `Y` whose support lies in the support of `x`.

A continuous selection `f` would give a continuous map `F = decode ∘ f : X → X` preserving every
face. Brouwer's fixed-point theorem, applied to a blockwise renormalization of `p + unif - F p` on
the first `N` blocks, yields a point `p` with `F p = unif` on those blocks. By compactness the
encoding of `unif` would then lie in the image of `f`, hence in `Y`, which it does not.

## Main results

* `exists_eq_unif_of_face_preserving`: a face-preserving continuous self-map of `simplexProd`
  attains `unif` on any finite number of blocks.
* `disproved`: the negation of the problem.

Filippov's Example (Comment. Math. Univ. Carolin. 45 (2004), pp. 735–736) and Michael's Question
3.3 (*Open Problems in Topology*, 1990, p. 276) were read directly.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Topology Finset BoundedContinuousFunction TopologyByExample.PolishSpaces

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0153

/-! ### The domain: a product of simplices -/

/-- The product of the simplices `Δₙ`, as functions `ℕ × ℕ → ℝ`: the block `n` is the vector
`(x (n, 0), …, x (n, n))` of a probability distribution on `n + 1` points. -/
def simplexProd : Set (ℕ × ℕ → ℝ) :=
  {x | (∀ k, 0 ≤ x k) ∧ (∀ k : ℕ × ℕ, k.1 < k.2 → x k = 0) ∧
    ∀ n, ∑ i ∈ range (n + 1), x (n, i) = 1}

theorem le_one_of_mem {x : ℕ × ℕ → ℝ} (hx : x ∈ simplexProd) (k : ℕ × ℕ) : x k ≤ 1 := by
  obtain ⟨n, i⟩ := k
  rcases le_or_gt i n with h | h
  · rw [← hx.2.2 n]
    exact single_le_sum (fun j _ => hx.1 (n, j)) (mem_range.2 (by omega))
  · rw [hx.2.1 (n, i) h]
    exact zero_le_one

theorem isClosed_simplexProd : IsClosed simplexProd := by
  have h1 : IsClosed {x : ℕ × ℕ → ℝ | ∀ k, 0 ≤ x k} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_apply k)
  have h2 : IsClosed {x : ℕ × ℕ → ℝ | ∀ k : ℕ × ℕ, k.1 < k.2 → x k = 0} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun k => isClosed_iInter fun _ =>
      isClosed_eq (continuous_apply k) continuous_const
  have h3 : IsClosed {x : ℕ × ℕ → ℝ | ∀ n, ∑ i ∈ range (n + 1), x (n, i) = 1} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun n =>
      isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply _) continuous_const
  exact h1.inter (h2.inter h3)

theorem isCompact_simplexProd : IsCompact simplexProd :=
  (isCompact_univ_pi fun _ => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset
    isClosed_simplexProd fun _ hx => mem_univ_pi.2 fun k => ⟨hx.1 k, le_one_of_mem hx k⟩

instance : CompactSpace simplexProd := isCompact_iff_compactSpace.1 isCompact_simplexProd

/-- The point of `simplexProd` that is uniform on every block. -/
noncomputable def unif (k : ℕ × ℕ) : ℝ := if k.2 ≤ k.1 then 1 / (k.1 + 1) else 0

theorem sum_unif (n : ℕ) : ∑ i ∈ range (n + 1), unif (n, i) = 1 := by
  have : ∀ i ∈ range (n + 1), unif (n, i) = 1 / (n + 1) := fun i hi => by
    simp [unif, show i ≤ n by have := mem_range.1 hi; omega]
  rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
  push_cast
  field_simp

theorem unif_mem : unif ∈ simplexProd :=
  ⟨fun k => by unfold unif; split_ifs <;> positivity,
    fun k hk => by simp [unif, not_le.2 hk], sum_unif⟩

theorem succ_mul_unif_le_one (k : ℕ × ℕ) : ((k.1 : ℝ) + 1) * unif k ≤ 1 := by
  unfold unif
  split_ifs
  · rw [mul_one_div_cancel (by positivity)]
  · simp

theorem unif_pos {n i : ℕ} (h : i ≤ n) : 0 < unif (n, i) := by
  simp only [unif, h, ↓reduceIte]
  positivity

/-! ### The Banach space, the target `Y` and the map `Φ` -/

/-- The Banach space `ℓ^∞(ℕ × ℕ)`. -/
abbrev B := ℕ × ℕ →ᵇ ℝ

/-- Undo the scaling of block `n` by `2 ^ (-n)`. -/
def decode (b : B) (k : ℕ × ℕ) : ℝ := 2 ^ k.1 * b k

theorem continuous_decode : Continuous decode :=
  continuous_pi fun k => continuous_const.mul (continuous_eval_const k)

/-- The target: encoded points of `simplexProd` with `sup_k (k.1 + 1) * x k = ∞`. -/
def Y : Set B :=
  {b | decode b ∈ simplexProd ∧ ∀ M : ℕ, ∃ k : ℕ × ℕ, (M : ℝ) < (k.1 + 1) * decode b k}

theorem isGδ_Y : IsGδ Y := by
  have hY : Y = decode ⁻¹' simplexProd ∩
      ⋂ M : ℕ, ⋃ k : ℕ × ℕ, {b | (M : ℝ) < (k.1 + 1) * decode b k} := by
    ext b
    simp [Y]
  rw [hY]
  refine (isClosed_simplexProd.preimage continuous_decode).isGδ.inter
    (IsGδ.iInter_of_isOpen fun M => isOpen_iUnion fun k => ?_)
  exact isOpen_lt continuous_const
    (continuous_const.mul ((continuous_apply k).comp continuous_decode))

/-- The encoding of a point of `simplexProd` in `B`: block `n` is scaled by `2 ^ (-n)`. -/
noncomputable def encode (z : simplexProd) : B :=
  BoundedContinuousFunction.mkOfDiscrete (fun k => (z : ℕ × ℕ → ℝ) k / 2 ^ k.1) 1 fun k l => by
    have h : ∀ k : ℕ × ℕ, 0 ≤ (z : ℕ × ℕ → ℝ) k / 2 ^ k.1 ∧ (z : ℕ × ℕ → ℝ) k / 2 ^ k.1 ≤ 1 :=
      fun k => ⟨div_nonneg (z.property.1 k) (by positivity),
        div_le_one_of_le₀ ((le_one_of_mem z.property k).trans (one_le_pow₀ one_le_two))
          (by positivity)⟩
    rw [Real.dist_eq]
    exact abs_sub_le_of_nonneg_of_le (h k).1 (h k).2 (h l).1 (h l).2

theorem encode_apply (z : simplexProd) (k : ℕ × ℕ) :
    encode z k = (z : ℕ × ℕ → ℝ) k / 2 ^ k.1 := rfl

theorem decode_encode (z : simplexProd) : decode (encode z) = z := by
  funext k
  simp [decode, encode_apply, mul_div_cancel₀]

/-- The multivalued map: the points of `Y` supported in the support of `x`. -/
def Φ (x : simplexProd) : Set Y := {y | ∀ k, (x : ℕ × ℕ → ℝ) k = 0 → (y : B) k = 0}

theorem isClosed_Φ (x : simplexProd) : IsClosed (Φ x) := by
  have : Φ x = ⋂ k, ⋂ (_ : (x : ℕ × ℕ → ℝ) k = 0), {y : Y | (y : B) k = 0} := by
    ext y
    simp [Φ]
  rw [this]
  exact isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_eq
    ((continuous_eval_const k).comp continuous_subtypeVal)
    continuous_const

theorem isRealConvex_Φ (x : simplexProd) :
    RecentProgress2.IsRealConvex (Subtype.val '' Φ x) := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ t ht0 ht1
  set c : B := (1 - t) • (y : B) + t • (y' : B)
  have hc : ∀ k, decode c k = (1 - t) * decode y k + t * decode y' k := fun k => by
    simp only [decode, c, FunLike.coe_add, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hyX := y.property.1
  have hy'X := y'.property.1
  have hcX : decode c ∈ simplexProd := by
    refine ⟨fun k => ?_, fun k hk => ?_, fun n => ?_⟩
    · rw [hc]
      have := hyX.1 k
      have := hy'X.1 k
      have : 0 ≤ 1 - t := by linarith
      positivity
    · rw [hc, hyX.2.1 k hk, hy'X.2.1 k hk]
      ring
    · simp only [hc, sum_add_distrib, ← mul_sum, hyX.2.2 n, hy'X.2.2 n]
      ring
  have hcY : c ∈ Y := by
    refine ⟨hcX, fun M => ?_⟩
    rcases le_total (1 / 2 : ℝ) (1 - t) with h | h
    · obtain ⟨k, hk⟩ := y.property.2 (2 * M)
      refine ⟨k, ?_⟩
      have h1 := hyX.1 k
      have h2 := hy'X.1 k
      have h3 : (0 : ℝ) ≤ k.1 + 1 := by positivity
      rw [hc]
      push_cast at hk
      nlinarith [mul_nonneg (mul_nonneg h3 h2) ht0, mul_le_mul_of_nonneg_left h
        (mul_nonneg h3 h1)]
    · obtain ⟨k, hk⟩ := y'.property.2 (2 * M)
      refine ⟨k, ?_⟩
      have h1 := hyX.1 k
      have h2 := hy'X.1 k
      have h3 : (0 : ℝ) ≤ k.1 + 1 := by positivity
      have h4 : (1 / 2 : ℝ) ≤ t := by linarith
      rw [hc]
      push_cast at hk
      nlinarith [mul_nonneg (mul_nonneg h3 h1) (by linarith : (0 : ℝ) ≤ 1 - t),
        mul_le_mul_of_nonneg_left h4 (mul_nonneg h3 h2)]
  refine ⟨⟨c, hcY⟩, fun k hk => ?_, rfl⟩
  change ((1 - t) • (y : B) + t • (y' : B)) k = 0
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, hy k hk, hy' k hk, mul_zero, add_zero]

/-- `Y` is itself convex: it is the value of `Φ` at the uniform point. -/
theorem isRealConvex_Y : RecentProgress2.IsRealConvex Y := by
  have hY : Y = Subtype.val '' Φ ⟨unif, unif_mem⟩ := by
    ext b
    refine ⟨fun hb => ⟨⟨b, hb⟩, fun k hk => ?_, rfl⟩, fun ⟨y, _, hy⟩ => hy ▸ y.property⟩
    have hlt : k.1 < k.2 := by
      by_contra hle
      exact (unif_pos (not_lt.1 hle)).ne' hk
    have h0 : (2 : ℝ) ^ k.1 * b k = 0 := hb.1.2.1 k hlt
    exact (mul_eq_zero.1 h0).resolve_left (by positivity)
  rw [hY]
  exact isRealConvex_Φ _

/-! ### Patching: nonemptiness and lower semicontinuity -/

theorem exists_pos (x : simplexProd) (n : ℕ) : ∃ i ≤ n, 0 < (x : ℕ × ℕ → ℝ) (n, i) := by
  by_contra h
  push Not at h
  have : ∑ i ∈ range (n + 1), (x : ℕ × ℕ → ℝ) (n, i) ≤ 0 :=
    sum_nonpos fun i hi => h i (by have := mem_range.1 hi; omega)
  rw [x.property.2.2 n] at this
  exact absurd this (by norm_num)

/-- A coordinate of block `n` at which `x` is positive. -/
noncomputable def vtx (x : simplexProd) (n : ℕ) : ℕ := (exists_pos x n).choose

theorem vtx_le (x : simplexProd) (n : ℕ) : vtx x n ≤ n := (exists_pos x n).choose_spec.1

theorem vtx_pos (x : simplexProd) (n : ℕ) : 0 < (x : ℕ × ℕ → ℝ) (n, vtx x n) :=
  (exists_pos x n).choose_spec.2

/-- Keep `z₀` on the blocks below `N`; on each later block `n` put the vertex `vtx x n`. -/
noncomputable def patch (z₀ : ℕ × ℕ → ℝ) (x : simplexProd) (N : ℕ) (k : ℕ × ℕ) : ℝ :=
  if k.1 < N then z₀ k else if k.2 = vtx x k.1 then 1 else 0

theorem patch_mem {z₀ : ℕ × ℕ → ℝ} (hz₀ : z₀ ∈ simplexProd) (x : simplexProd) (N : ℕ) :
    patch z₀ x N ∈ simplexProd := by
  refine ⟨fun k => ?_, fun k hk => ?_, fun n => ?_⟩
  · unfold patch
    split_ifs
    exacts [hz₀.1 k, zero_le_one, le_rfl]
  · unfold patch
    have := vtx_le x k.1
    split_ifs with h1 h2
    · exact hz₀.2.1 k hk
    · omega
    · rfl
  · unfold patch
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
      exact hz₀.2.2 n
    · simp only [hn, ↓reduceIte]
      rw [sum_ite_eq' (range (n + 1)) (vtx x n)]
      simp [show vtx x n < n + 1 by have := vtx_le x n; omega]

theorem patch_ne_zero {z₀ : ℕ × ℕ → ℝ} {x : simplexProd} {N : ℕ} {k : ℕ × ℕ}
    (h : patch z₀ x N k ≠ 0) : (k.1 < N ∧ z₀ k ≠ 0) ∨ 0 < (x : ℕ × ℕ → ℝ) k := by
  unfold patch at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, h⟩
  · right
    obtain ⟨n, i⟩ := k
    simp only at h2
    subst h2
    exact vtx_pos x n
  · exact absurd rfl h

theorem patch_mem_Y {z₀ : ℕ × ℕ → ℝ} (hz₀ : z₀ ∈ simplexProd) (x : simplexProd) (N : ℕ) :
    encode ⟨_, patch_mem hz₀ x N⟩ ∈ Y := by
  refine ⟨by rw [decode_encode]; exact patch_mem hz₀ x N, fun M => ⟨(max M N, vtx x (max M N)), ?_⟩⟩
  rw [decode_encode]
  simp only [patch, show ¬ max M N < N by omega, ↓reduceIte, mul_one]
  have : (M : ℝ) ≤ (max M N : ℕ) := by exact_mod_cast le_max_left M N
  linarith

theorem dist_encode_patch_le (y₀ : B) (hy₀ : decode y₀ ∈ simplexProd) (x : simplexProd) (N : ℕ) :
    dist (encode ⟨_, patch_mem hy₀ x N⟩) y₀ ≤ (1 / 2) ^ N := by
  refine (BoundedContinuousFunction.dist_le (by positivity)).2 fun k => ?_
  rw [encode_apply]
  have hy : y₀ k = decode y₀ k / 2 ^ k.1 := by
    simp [decode, mul_div_cancel_left₀]
  rw [hy, Real.dist_eq, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k.1)]
  by_cases hk : k.1 < N
  · simp [patch, hk]
  · have hp := patch_mem hy₀ x N
    have h1 : |patch (decode y₀) x N k - decode y₀ k| ≤ 1 :=
      abs_sub_le_of_nonneg_of_le (hp.1 k) (le_one_of_mem hp k) (hy₀.1 k) (le_one_of_mem hy₀ k)
    calc |patch (decode y₀) x N k - decode y₀ k| / 2 ^ k.1 ≤ 1 / 2 ^ k.1 := by
          gcongr
      _ = (1 / 2) ^ k.1 := by rw [one_div_pow]
      _ ≤ (1 / 2) ^ N := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

theorem Φ_nonempty (x : simplexProd) : (Φ x).Nonempty :=
  ⟨⟨_, patch_mem_Y unif_mem x 0⟩, fun k hk => by
    rw [encode_apply]
    by_contra h
    rcases patch_ne_zero (z₀ := unif) (x := x) (N := 0) (k := k)
      (fun h0 => h (by change patch unif x 0 k / _ = 0; rw [h0, zero_div])) with h' | h'
    · omega
    · exact h'.ne' hk⟩

theorem isLscMultimap_Φ : RecentProgress2.IsLscMultimap Φ := by
  intro U hU
  rw [isOpen_iff_mem_nhds]
  rintro x₀ ⟨y₀, hy₀Φ, hy₀U⟩
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV _ hy₀U
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  set S := (range N ×ˢ range N).filter fun k => 0 < (x₀ : ℕ × ℕ → ℝ) k
  have hev : ∀ᶠ x : simplexProd in 𝓝 x₀, ∀ k ∈ S, 0 < (x : ℕ × ℕ → ℝ) k := by
    rw [eventually_all_finset]
    intro k hk
    have hcont : Continuous fun x : simplexProd => (x : ℕ × ℕ → ℝ) k :=
      (continuous_apply k).comp continuous_subtypeVal
    exact (hcont.tendsto x₀).eventually (lt_mem_nhds (mem_filter.1 hk).2)
  refine Filter.mem_of_superset hev fun x hx => ?_
  have hy₀X : decode (y₀ : B) ∈ simplexProd := y₀.property.1
  refine ⟨⟨_, patch_mem_Y hy₀X x N⟩, fun k hk => ?_, ?_⟩
  · rw [encode_apply]
    by_contra h
    rcases patch_ne_zero (z₀ := decode (y₀ : B)) (x := x) (N := N) (k := k)
      (fun h0 => h (by change patch _ x N k / _ = 0; rw [h0, zero_div])) with ⟨hkN, hk0⟩ | h'
    · have hyk : (y₀ : B) k ≠ 0 := fun h0 =>
        hk0 (by change (2 : ℝ) ^ k.1 * (y₀ : B) k = 0; rw [h0, mul_zero])
      have hx₀k : (x₀ : ℕ × ℕ → ℝ) k ≠ 0 := fun h0 => hyk (hy₀Φ k h0)
      have hle : k.2 ≤ k.1 := by
        by_contra hlt
        exact hx₀k (x₀.property.2.1 k (not_le.1 hlt))
      have hkS : k ∈ S := mem_filter.2 ⟨mem_product.2 ⟨mem_range.2 hkN,
        mem_range.2 (by omega)⟩, lt_of_le_of_ne (x₀.property.1 k) (Ne.symm hx₀k)⟩
      exact (hx k hkS).ne' hk
    · exact h'.ne' hk
  · apply hball
    rw [Metric.mem_ball]
    exact (dist_encode_patch_le _ hy₀X x N).trans_lt hN

/-! ### Brouwer's theorem on a slice of `simplexProd` -/

section Brouwer

variable (N : ℕ)

/-- The cube coordinates: `t` read at `(n, j)` for `n, j < N`, and `0` elsewhere. -/
noncomputable def cubeCoord (t : Fin (N * N) → unitInterval) (k : ℕ × ℕ) : ℝ :=
  if h : k.1 < N ∧ k.2 < N then (t (finProdFinEquiv (⟨k.1, h.1⟩, ⟨k.2, h.2⟩)) : ℝ) else 0

theorem cubeCoord_nonneg (t : Fin (N * N) → unitInterval) (k : ℕ × ℕ) : 0 ≤ cubeCoord N t k := by
  unfold cubeCoord
  split_ifs
  exacts [(t _).property.1, le_rfl]

theorem continuous_cubeCoord (k : ℕ × ℕ) : Continuous fun t => cubeCoord N t k := by
  unfold cubeCoord
  split_ifs
  exacts [continuous_subtypeVal.comp (continuous_apply _), continuous_const]

/-- The normalizer `max 1 (∑_{j < n} t (n, j))` of block `n`. -/
noncomputable def cubeNorm (t : Fin (N * N) → unitInterval) (n : ℕ) : ℝ :=
  max 1 (∑ j ∈ range n, cubeCoord N t (n, j))

theorem cubeNorm_pos (t : Fin (N * N) → unitInterval) (n : ℕ) : 0 < cubeNorm N t n :=
  zero_lt_one.trans_le (le_max_left _ _)

/-- The retraction of the cube onto the slice `{p | p = unif beyond block N}`, written as a
function: on block `n < N` it sends `t` to `(t / m, 1 - ∑ t / m)` with `m = max 1 (∑ t)`. -/
noncomputable def retractFun (t : Fin (N * N) → unitInterval) (k : ℕ × ℕ) : ℝ :=
  if k.1 < N then
    (if k.2 < k.1 then cubeCoord N t k / cubeNorm N t k.1
    else if k.2 = k.1 then 1 - (∑ j ∈ range k.1, cubeCoord N t (k.1, j)) / cubeNorm N t k.1
    else 0)
  else unif k

theorem retractFun_mem (t : Fin (N * N) → unitInterval) : retractFun N t ∈ simplexProd := by
  refine ⟨fun k => ?_, fun k hk => ?_, fun n => ?_⟩
  · unfold retractFun
    have hm := cubeNorm_pos N t k.1
    split_ifs
    · exact div_nonneg (cubeCoord_nonneg N t k) hm.le
    · rw [sub_nonneg]
      exact div_le_one_of_le₀ (le_max_right _ _) hm.le
    · exact le_rfl
    · exact unif_mem.1 k
  · unfold retractFun
    split_ifs with h1 h2 h3
    · omega
    · omega
    · rfl
    · exact unif_mem.2.1 k hk
  · unfold retractFun
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
      rw [sum_range_succ]
      simp only [lt_irrefl, ↓reduceIte]
      rw [sum_congr rfl fun i hi => ite_eq_left (mem_range.1 hi), ← sum_div]
      ring
    · simp only [hn, ↓reduceIte]
      exact sum_unif n

theorem continuous_retractFun (k : ℕ × ℕ) : Continuous fun t => retractFun N t k := by
  unfold retractFun
  have hm : Continuous fun t => cubeNorm N t k.1 :=
    continuous_const.max (continuous_finsetSum _ fun j _ => continuous_cubeCoord N _)
  have hm0 : ∀ t, cubeNorm N t k.1 ≠ 0 := fun t => (cubeNorm_pos N t k.1).ne'
  by_cases h1 : k.1 < N
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k.2 < k.1
    · simp only [h2, ↓reduceIte]
      exact (continuous_cubeCoord N k).div hm hm0
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k.2 = k.1
      · simp only [h3, ↓reduceIte]
        exact continuous_const.sub
          ((continuous_finsetSum _ fun j _ => continuous_cubeCoord N _).div hm hm0)
      · simp only [h3, ↓reduceIte]
        exact continuous_const
  · simp only [h1, ↓reduceIte]
    exact continuous_const

/-- The retraction of the cube onto the slice. -/
noncomputable def retract (t : Fin (N * N) → unitInterval) : simplexProd :=
  ⟨retractFun N t, retractFun_mem N t⟩

theorem continuous_retract : Continuous (retract N) :=
  continuous_induced_rng.2 (continuous_pi fun k => continuous_retractFun N k)

/-- The inclusion of `simplexProd` into the cube, reading the coordinates `(n, j)`, `n, j < N`. -/
noncomputable def toCube (p : simplexProd) : Fin (N * N) → unitInterval := fun c =>
  ⟨(p : ℕ × ℕ → ℝ) ((finProdFinEquiv.symm c).1, (finProdFinEquiv.symm c).2),
    p.property.1 _, le_one_of_mem p.property _⟩

theorem continuous_toCube : Continuous (toCube N) :=
  continuous_pi fun _ => Continuous.subtype_mk
    ((continuous_apply _).comp continuous_subtypeVal) _

theorem cubeCoord_toCube (p : simplexProd) {n j : ℕ} (hn : n < N) (hj : j < N) :
    cubeCoord N (toCube N p) (n, j) = (p : ℕ × ℕ → ℝ) (n, j) := by
  simp [cubeCoord, hn, hj, toCube]

theorem retract_toCube (p : simplexProd)
    (hp : ∀ k : ℕ × ℕ, N ≤ k.1 → (p : ℕ × ℕ → ℝ) k = unif k) :
    retract N (toCube N p) = p := by
  apply Subtype.ext
  funext k
  obtain ⟨n, i⟩ := k
  have hsum : ∀ n, n < N → ∑ j ∈ range n, cubeCoord N (toCube N p) (n, j) =
      ∑ j ∈ range n, (p : ℕ × ℕ → ℝ) (n, j) := fun n hn =>
    sum_congr rfl fun j hj => cubeCoord_toCube N p hn (by have := mem_range.1 hj; omega)
  have hlast : ∀ n, ∑ j ∈ range n, (p : ℕ × ℕ → ℝ) (n, j) = 1 - (p : ℕ × ℕ → ℝ) (n, n) :=
    fun n => by
      have := p.property.2.2 n
      rw [sum_range_succ] at this
      linarith
  change retractFun N (toCube N p) (n, i) = _
  unfold retractFun
  dsimp only
  by_cases hn : n < N
  · simp only [hn, ↓reduceIte]
    have hnorm : cubeNorm N (toCube N p) n = 1 := by
      rw [cubeNorm, hsum n hn, hlast n]
      exact max_eq_left (by linarith [p.property.1 (n, n)])
    rw [hnorm, div_one, div_one]
    split_ifs with h1 h2
    · exact cubeCoord_toCube N p hn (by omega)
    · subst h2
      rw [hsum i hn, hlast i]
      ring
    · exact (p.property.2.1 (n, i) (by simp only; omega)).symm
  · simp only [hn, ↓reduceIte]
    exact (hp (n, i) (not_lt.1 hn)).symm

/-- A continuous self-map of `simplexProd` that is `unif` beyond block `N` has a fixed point. -/
theorem exists_fixed (G : simplexProd → simplexProd) (hG : Continuous G)
    (hGu : ∀ p (k : ℕ × ℕ), N ≤ k.1 → (G p : ℕ × ℕ → ℝ) k = unif k) : ∃ p, G p = p := by
  obtain ⟨c, hc⟩ := (fixedPointProperty_fin_unitInterval (N * N)).out
    (toCube N ∘ G ∘ retract N)
    ((continuous_toCube N).comp (hG.comp (continuous_retract N)))
  refine ⟨retract N c, ?_⟩
  have h1 : retract N (toCube N (G (retract N c))) = G (retract N c) :=
    retract_toCube N _ (hGu _)
  rw [← h1]
  exact congrArg (retract N) hc

end Brouwer

/-! ### Face-preserving maps attain the uniform point -/

section FacePreserving

variable (F : simplexProd → simplexProd)

/-- The positive part of `p + unif - F p` at `(n, i)`. -/
noncomputable def apos (p : simplexProd) (n i : ℕ) : ℝ :=
  max 0 ((p : ℕ × ℕ → ℝ) (n, i) + unif (n, i) - (F p : ℕ × ℕ → ℝ) (n, i))

/-- The block sum of `apos`. -/
noncomputable def asum (p : simplexProd) (n : ℕ) : ℝ := ∑ i ∈ range (n + 1), apos F p n i

theorem one_le_asum (p : simplexProd) (n : ℕ) : 1 ≤ asum F p n := by
  calc (1 : ℝ) = ∑ i ∈ range (n + 1),
        ((p : ℕ × ℕ → ℝ) (n, i) + unif (n, i) - (F p : ℕ × ℕ → ℝ) (n, i)) := by
          rw [sum_sub_distrib, sum_add_distrib, p.property.2.2 n, sum_unif, (F p).property.2.2 n]
          norm_num
    _ ≤ asum F p n := sum_le_sum fun i _ => le_max_right _ _

theorem asum_pos (p : simplexProd) (n : ℕ) : 0 < asum F p n :=
  zero_lt_one.trans_le (one_le_asum F p n)

/-- The blockwise renormalization of `(p + unif - F p)₊` on the blocks below `N`, and `unif`
beyond. -/
noncomputable def normFun (N : ℕ) (p : simplexProd) (k : ℕ × ℕ) : ℝ :=
  if k.1 < N then (if k.2 ≤ k.1 then apos F p k.1 k.2 / asum F p k.1 else 0) else unif k

theorem normFun_mem (N : ℕ) (p : simplexProd) : normFun F N p ∈ simplexProd := by
  refine ⟨fun k => ?_, fun k hk => ?_, fun n => ?_⟩
  · unfold normFun
    split_ifs
    · exact div_nonneg (le_max_left _ _) (asum_pos F p _).le
    · exact le_rfl
    · exact unif_mem.1 k
  · unfold normFun
    split_ifs with h1 h2
    · omega
    · rfl
    · exact unif_mem.2.1 k hk
  · unfold normFun
    by_cases hn : n < N
    · simp only [hn, ↓reduceIte]
      rw [sum_congr rfl fun i hi => ite_eq_left (by have := mem_range.1 hi; omega : i ≤ n),
        ← sum_div]
      exact div_self (asum_pos F p n).ne'
    · simp only [hn, ↓reduceIte]
      exact sum_unif n

/-- The self-map of `simplexProd` used in the Brouwer argument. -/
noncomputable def normMap (N : ℕ) (p : simplexProd) : simplexProd :=
  ⟨normFun F N p, normFun_mem F N p⟩

theorem continuous_normMap (hF : Continuous F) (N : ℕ) : Continuous (normMap F N) := by
  refine continuous_induced_rng.2 (continuous_pi fun k => ?_)
  have hapos : ∀ n i, Continuous fun p => apos F p n i := fun n i =>
    continuous_const.max ((((continuous_apply _).comp continuous_subtypeVal).add
      continuous_const).sub ((continuous_apply _).comp (continuous_subtypeVal.comp hF)))
  change Continuous fun p => normFun F N p k
  unfold normFun
  by_cases h1 : k.1 < N
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k.2 ≤ k.1
    · simp only [h2, ↓reduceIte]
      exact (hapos _ _).div (continuous_finsetSum _ fun i _ => hapos _ _)
        fun p => (asum_pos F p _).ne'
    · simp only [h2, ↓reduceIte]
      exact continuous_const
  · simp only [h1, ↓reduceIte]
    exact continuous_const

theorem eq_unif_of_fixed (hface : ∀ (x : simplexProd) (k : ℕ × ℕ), (x : ℕ × ℕ → ℝ) k = 0 →
      (F x : ℕ × ℕ → ℝ) k = 0)
    {N : ℕ} {p : simplexProd} (hp : normMap F N p = p) {n : ℕ} (hn : n < N) {i : ℕ}
    (hi : i ≤ n) : (F p : ℕ × ℕ → ℝ) (n, i) = unif (n, i) := by
  have hval : ∀ i ≤ n, (p : ℕ × ℕ → ℝ) (n, i) = apos F p n i / asum F p n := fun i hi => by
    have := congrFun (congrArg Subtype.val hp) (n, i)
    simp only [normMap, normFun, hn, hi, ↓reduceIte] at this
    exact this.symm
  have hs := asum_pos F p n
  have hpos : ∀ i ≤ n, 0 < (p : ℕ × ℕ → ℝ) (n, i) := fun i hi => by
    rcases (p.property.1 (n, i)).lt_or_eq with h | h
    · exact h
    · have hF0 := hface p (n, i) h.symm
      have : apos F p n i = unif (n, i) := by
        simp only [apos, ← h, hF0, zero_add, sub_zero]
        exact max_eq_right (unif_pos hi).le
      rw [hval i hi, this]
      exact div_pos (unif_pos hi) hs
  have hlin : ∀ i ≤ n, asum F p n * (p : ℕ × ℕ → ℝ) (n, i) =
      (p : ℕ × ℕ → ℝ) (n, i) + unif (n, i) - (F p : ℕ × ℕ → ℝ) (n, i) := fun i hi => by
    have h1 : asum F p n * (p : ℕ × ℕ → ℝ) (n, i) = apos F p n i := by
      rw [hval i hi, mul_div_cancel₀ _ hs.ne']
    rw [h1, apos]
    apply max_eq_right
    by_contra hneg
    have h0 : apos F p n i = 0 := max_eq_left (not_le.1 hneg).le
    have := hpos i hi
    rw [hval i hi, h0, zero_div] at this
    exact lt_irrefl 0 this
  have hs1 : asum F p n = 1 := by
    have hsum := sum_congr rfl fun i (hi : i ∈ range (n + 1)) =>
      hlin i (by have := mem_range.1 hi; omega)
    rw [← mul_sum, p.property.2.2 n, sum_sub_distrib, sum_add_distrib, p.property.2.2 n, sum_unif,
      (F p).property.2.2 n] at hsum
    linarith
  have := hlin i hi
  rw [hs1, one_mul] at this
  linarith

/-- A continuous self-map of `simplexProd` sending every face into itself attains the uniform
point on the first `N` blocks. -/
theorem exists_eq_unif_of_face_preserving (hF : Continuous F)
    (hface : ∀ (x : simplexProd) (k : ℕ × ℕ), (x : ℕ × ℕ → ℝ) k = 0 →
      (F x : ℕ × ℕ → ℝ) k = 0) (N : ℕ) :
    ∃ p : simplexProd, ∀ k : ℕ × ℕ, k.1 < N → (F p : ℕ × ℕ → ℝ) k = unif k := by
  obtain ⟨p, hp⟩ := exists_fixed N (normMap F N) (continuous_normMap F hF N)
    fun p k hk => by simp [normMap, normFun, not_lt.2 hk]
  refine ⟨p, fun k hk => ?_⟩
  obtain ⟨n, i⟩ := k
  by_cases hi : i ≤ n
  · exact eq_unif_of_fixed F hface hp hk hi
  · rw [(F p).property.2.1 (n, i) (not_le.1 hi), unif_mem.2.1 (n, i) (not_le.1 hi)]

end FacePreserving

/-! ### No continuous selection -/

theorem not_exists_selection :
    ¬ ∃ f : simplexProd → Y, Continuous f ∧ ∀ x, f x ∈ Φ x := by
  rintro ⟨f, hf, hsel⟩
  let F : simplexProd → simplexProd := fun x => ⟨decode (f x : B), (f x).property.1⟩
  have hFc : Continuous F :=
    (continuous_decode.comp (continuous_subtypeVal.comp hf)).subtype_mk _
  have hface : ∀ (x : simplexProd) (k : ℕ × ℕ), (x : ℕ × ℕ → ℝ) k = 0 → (F x : ℕ × ℕ → ℝ) k = 0 :=
    fun x k hk => by simp [F, decode, hsel x k hk]
  choose p hp using exists_eq_unif_of_face_preserving F hFc hface
  have hcpt : IsCompact (range fun x => (f x : B)) :=
    isCompact_range (continuous_subtypeVal.comp hf)
  obtain ⟨a, ⟨x, rfl⟩, φ, hφ, hlim⟩ :=
    hcpt.tendsto_subseq (x := fun N => (f (p N) : B)) fun N => mem_range_self _
  have h1 : Tendsto (fun j => decode (f (p (φ j)) : B)) atTop (𝓝 (decode (f x : B))) :=
    (continuous_decode.tendsto _).comp hlim
  have h2 : Tendsto (fun N => decode (f (p N) : B)) atTop (𝓝 unif) := by
    refine tendsto_pi_nhds.2 fun k => tendsto_atTop_of_eventually_const (i₀ := k.1 + 1)
      fun N hN => ?_
    exact hp N k (by omega)
  have hx : decode (f x : B) = unif := tendsto_nhds_unique h1 (h2.comp hφ.tendsto_atTop)
  obtain ⟨k, hk⟩ := (f x).property.2 1
  rw [hx] at hk
  have := succ_mul_unif_le_one k
  push_cast at hk
  linarith

/-- **TBE-OP-0153** fails: there are a compact metrizable space `X`, a convex `G_δ` subset `Y` of
the Banach space `ℓ^∞(ℕ × ℕ)` and a lower semicontinuous map `Φ : X → Set Y` with nonempty convex
values closed in `Y` that admits no continuous selection. -/
theorem disproved : ¬ RecentProgress2.MichaelLscConvexClosedIntoGDeltaBanachHasSelection := by
  intro h
  exact not_exists_selection (h simplexProd B Y Φ inferInstance inferInstance inferInstance isGδ_Y
    isLscMultimap_Φ fun x => ⟨Φ_nonempty x, isClosed_Φ x, isRealConvex_Φ x⟩)

end TopologyByExample.OpenProblems.Solutions.TbeOp0153
