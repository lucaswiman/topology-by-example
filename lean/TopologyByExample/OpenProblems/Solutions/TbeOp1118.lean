/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import TopologyByExample.OpenProblems.ArhangelskiiTkachenkoGroups1

/-!
# Locally pseudocompact paratopological groups are topological groups

Problem TBE-OP-1118 (Arhangel'skii–Tkachenko, Open Problem 2.4.5) asks whether every
paratopological group whose underlying space is Tychonoff and whose identity has a pseudocompact
neighbourhood is a topological group. The answer is yes; it was given by Choban, Kenderov and
Moors (2012), and the argument below is a localisation of Reznichenko's proof that inversion is
continuous in `Δ`-Baire paratopological groups.

## Main results

* `exists_accPt_of_pseudocompact`: in a completely regular pseudocompact space, every sequence of
  nonempty open sets has a point each of whose neighbourhoods meets infinitely many of them.
* `exists_open_inv_mul_subset`: in a completely regular paratopological group with a pseudocompact
  neighbourhood of the identity, for every closed neighbourhood `C` of `1` there is a nonempty open
  set `W` with `a⁻¹ * b ∈ C` for all `a b ∈ W`.
* `isTopologicalGroup_of_locallyPseudocompact`: the main theorem.
* `proved`: the catalogue statement.

The remark after Theorem 2 of Choban–Kenderov–Moors (p. 58), and Reznichenko's Theorems 1 and 2
and Proposition 1 with their proofs, were read directly. The book posing the question was not
read directly: its wording was checked only through Tkachenko's 2019 report on the book's problems
and an earlier literature search made with OpenAI's Codex.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp1118

open Set Filter Topology

/-- In a completely regular pseudocompact space, every sequence of nonempty open sets has a point
every neighbourhood of which meets `B n` for infinitely many `n`. -/
theorem exists_accPt_of_pseudocompact {X : Type*} [TopologicalSpace X]
    [CompletelyRegularSpace X] [PseudocompactSpace X] (B : ℕ → Set X)
    (hBo : ∀ n, IsOpen (B n)) (hBn : ∀ n, (B n).Nonempty) :
    ∃ p : X, ∀ O ∈ 𝓝 p, ∀ N : ℕ, ∃ n, N ≤ n ∧ (O ∩ B n).Nonempty := by
  by_contra! H
  have hlf : LocallyFinite B := by
    intro x
    obtain ⟨O, hO, N, hN⟩ := H x
    refine ⟨O, hO, (Set.finite_lt_nat N).subset fun n hn => ?_⟩
    by_contra h
    have h' := hN n (not_lt.mp h)
    rw [inter_comm] at h'
    exact hn.ne_empty h'
  choose b hb using hBn
  have bump : ∀ n, ∃ f : C(X, ℝ), (∀ x, 0 ≤ f x) ∧ f (b n) = 1 ∧ ∀ x ∉ B n, f x = 0 := by
    intro n
    obtain ⟨f, hf, hf0, hf1⟩ :=
      CompletelyRegularSpace.completely_regular_isOpen (b n) (B n) (hBo n) (hb n)
    refine ⟨⟨fun x => 1 - (f x : ℝ), by fun_prop⟩, fun x => ?_, ?_, fun x hx => ?_⟩
    · simpa using unitInterval.le_one (f x)
    · simp [hf0]
    · simp [hf1 hx]
  choose f hf0 hf1 hfB using bump
  set g : ℕ → X → ℝ := fun n x => n * f n x with hg
  have hsupp : ∀ n, Function.support (g n) ⊆ B n := by
    intro n x hx
    by_contra h
    exact hx (by simp [hg, hfB n x h])
  have hglf : LocallyFinite fun n => Function.support (g n) := hlf.subset hsupp
  have hcont : Continuous fun x => ∑ᶠ n, g n x :=
    continuous_finsum (fun n => by fun_prop) hglf
  obtain ⟨M, hM⟩ := (PseudocompactSpace.bddAbove_and_bddBelow_range ⟨_, hcont⟩).1
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hfin : (Function.support fun m => g m (b n)).Finite :=
    (hlf.point_finite (b n)).subset fun m hm => hsupp m hm
  have h1 : g n (b n) ≤ ∑ᶠ m, g m (b n) :=
    single_le_finsum n hfin fun m => mul_nonneg (Nat.cast_nonneg m) (hf0 m _)
  have h2 : ∑ᶠ m, g m (b n) ≤ M := hM ⟨b n, rfl⟩
  have h3 : g n (b n) = n := by simp [hg, hf1]
  linarith

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- In a completely regular paratopological group with a pseudocompact neighbourhood of `1`, every
closed neighbourhood `C` of `1` contains `a⁻¹ * b` for all `a b` in some nonempty open set. -/
theorem exists_open_inv_mul_subset [ContinuousMul G] [CompletelyRegularSpace G] {K : Set G}
    (hK : K ∈ 𝓝 (1 : G)) [PseudocompactSpace K] {C : Set G} (hC : C ∈ 𝓝 (1 : G))
    (hCc : IsClosed C) :
    ∃ W : Set G, IsOpen W ∧ W.Nonempty ∧ ∀ a ∈ W, ∀ b ∈ W, a⁻¹ * b ∈ C := by
  -- `V * V ⊆ C`
  obtain ⟨V, hV, hVC⟩ : ∃ V ∈ 𝓝 (1 : G), ∀ x ∈ V, ∀ y ∈ V, x * y ∈ C := by
    have : (fun p : G × G => p.1 * p.2) ⁻¹' C ∈ 𝓝 (1 : G) ×ˢ 𝓝 1 := by
      rw [← nhds_prod_eq]
      exact (continuous_mul.tendsto ((1 : G), (1 : G))) (by simpa using hC)
    obtain ⟨t, ht, hts⟩ := mem_prod_self_iff.1 this
    exact ⟨t, ht, fun x hx y hy => hts (mk_mem_prod hx hy)⟩
  by_contra! H
  -- one step of the construction
  have step : ∀ S : Set G, IsOpen S → S.Nonempty → ∃ T B : Set G, IsOpen T ∧ T.Nonempty ∧
      IsOpen B ∧ B.Nonempty ∧ B ⊆ S ∧ closure T ⊆ S ∧
      ∀ a ∈ closure T, ∀ b ∈ B, a⁻¹ * b ∉ V := by
    intro S hS _
    obtain ⟨a, ha, b, hb, hab⟩ := H S hS ‹_›
    have hD : S ∩ {x | a⁻¹ * x ∈ V} ∈ 𝓝 a := by
      refine inter_mem (hS.mem_nhds ha) ?_
      have : Tendsto (fun x => a⁻¹ * x) (𝓝 a) (𝓝 1) := by
        exact (continuous_const_mul a⁻¹).tendsto' a 1 (by simp)
      exact this hV
    obtain ⟨t, ht, htc, htD⟩ := exists_mem_nhds_isClosed_subset hD
    refine ⟨interior t, S ∩ {x | a⁻¹ * x ∈ C}ᶜ, isOpen_interior,
      ⟨a, mem_interior_iff_mem_nhds.2 ht⟩,
      hS.inter (hCc.preimage (continuous_const.mul continuous_id)).isOpen_compl,
      ⟨b, hb, hab⟩, inter_subset_left,
      (closure_minimal interior_subset htc).trans (htD.trans inter_subset_left), ?_⟩
    intro a' ha' b' hb' hV'
    have ha'D := htD ((closure_minimal interior_subset htc) ha')
    apply hb'.2
    have := hVC _ ha'D.2 _ hV'
    simpa [mul_assoc] using this
  choose T B hTo hTn hBo hBn hBS hTS hTB using step
  -- the nested sequence
  let Tn : {S : Set G // IsOpen S ∧ S.Nonempty} → Set G := fun S =>
    T S.val S.property.left S.property.right
  let Bn : {S : Set G // IsOpen S ∧ S.Nonempty} → Set G := fun S =>
    B S.val S.property.left S.property.right
  let U : ℕ → {S : Set G // IsOpen S ∧ S.Nonempty} := fun n =>
    Nat.rec ⟨interior K, isOpen_interior, ⟨1, mem_interior_iff_mem_nhds.2 hK⟩⟩
      (fun _ S => ⟨Tn S, hTo _ _ _, hTn _ _ _⟩) n
  have hUsucc : ∀ n, (U (n + 1)).val = Tn (U n) := fun n => rfl
  set B' : ℕ → Set G := fun n => Bn (U n) with hB'
  have hanti : Antitone fun n => (U n).val := by
    refine antitone_nat_of_succ_le fun n => ?_
    rw [hUsucc]
    exact subset_closure.trans (hTS _ _ _)
  have hB'K : ∀ n, B' n ⊆ K := fun n =>
    (hBS _ _ _).trans ((hanti (Nat.zero_le n)).trans interior_subset)
  -- accumulation point in `K`
  obtain ⟨p, hp⟩ := exists_accPt_of_pseudocompact (X := K) (fun n => Subtype.val ⁻¹' B' n)
    (fun n => (hBo _ _ _).preimage continuous_subtypeVal)
    (fun n => by
      obtain ⟨x, hx⟩ := hBn _ _ _
      exact ⟨⟨x, hB'K n hx⟩, hx⟩)
  have hpG : ∀ O ∈ 𝓝 (p : G), ∀ N, ∃ n, N ≤ n ∧ (O ∩ B' n).Nonempty := by
    intro O hO N
    obtain ⟨n, hn, ⟨x, hxO, hxB⟩⟩ :=
      hp _ (continuous_subtypeVal.continuousAt.preimage_mem_nhds hO) N
    exact ⟨n, hn, x, hxO, hxB⟩
  have hpcl : ∀ n, (p : G) ∈ closure (U (n + 1)).val := by
    intro n
    rw [mem_closure_iff_nhds]
    intro O hO
    obtain ⟨m, hm, x, hxO, hxB⟩ := hpG O hO (n + 1)
    exact ⟨x, hxO, hanti hm (hBS _ _ _ hxB)⟩
  have hO : {x | (p : G)⁻¹ * x ∈ V} ∈ 𝓝 (p : G) := by
    have : Tendsto (fun x => (p : G)⁻¹ * x) (𝓝 (p : G)) (𝓝 1) := by
      exact (continuous_const_mul (p : G)⁻¹).tendsto' (p : G) 1 (by simp)
    exact this hV
  obtain ⟨m, -, x, hxO, hxB⟩ := hpG _ hO 0
  exact hTB _ _ _ _ (hpcl m) x hxB hxO

/-- A paratopological group whose underlying space is completely regular and in which `1` has a
pseudocompact neighbourhood is a topological group. -/
theorem isTopologicalGroup_of_locallyPseudocompact [ContinuousMul G] [CompletelyRegularSpace G]
    {K : Set G} (hK : K ∈ 𝓝 (1 : G)) [PseudocompactSpace K] : IsTopologicalGroup G := by
  have hinv1 : Tendsto (fun x : G => x⁻¹) (𝓝 1) (𝓝 1) := by
    intro U hU
    obtain ⟨C, hC, hCc, hCU⟩ := exists_mem_nhds_isClosed_subset hU
    obtain ⟨W, hWo, ⟨w, hw⟩, hW⟩ := exists_open_inv_mul_subset hK hC hCc
    have hN : {x | w * x ∈ W} ∈ 𝓝 (1 : G) := by
      have : Tendsto (fun x => w * x) (𝓝 1) (𝓝 w) := by
        exact (continuous_const_mul w).tendsto' 1 w (by simp)
      exact this (hWo.mem_nhds hw)
    refine mem_map.2 <| mem_of_superset hN fun x hx => hCU ?_
    have := hW _ hx _ hw
    simpa [mul_inv_rev] using this
  refine { toContinuousMul := ‹_›, toContinuousInv := ⟨continuous_iff_continuousAt.2 fun y => ?_⟩ }
  have hy : 𝓝 y = map (fun z => y * z) (𝓝 1) := by
    simpa using ((Homeomorph.mulLeft y).map_nhds_eq (1 : G)).symm
  rw [ContinuousAt, hy, tendsto_map'_iff]
  have hr : Tendsto (fun z : G => z * y⁻¹) (𝓝 1) (𝓝 y⁻¹) := by
    exact (continuous_mul_const y⁻¹).tendsto' 1 y⁻¹ (by simp)
  refine (hr.comp hinv1).congr fun z => ?_
  simp [Function.comp, mul_inv_rev]

/-- **TBE-OP-1118** holds: every locally pseudocompact paratopological group is a topological
group. -/
theorem proved : ArhangelskiiTkachenkoGroups1.At245LocallyPseudocompactParaIsGroup := by
  intro G _ _ hmul ⟨hT, K, hK, hKp⟩
  have : ContinuousMul G := ⟨hmul⟩
  exact isTopologicalGroup_of_locallyPseudocompact hK

end TopologyByExample.OpenProblems.Solutions.TbeOp1118
