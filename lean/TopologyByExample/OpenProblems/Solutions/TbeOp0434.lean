/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import TopologyByExample.OpenProblems.Opit1MobiOrderedCpMauldin
public import TopologyByExample.OpenProblems.Solutions.TbeOp0434.Cover

/-!
# `t`-equivalent compact spaces have the same tightness

Problem TBE-OP-0434 asks whether compact Hausdorff spaces `X` and `Y` with homeomorphic function
spaces `C_p(X)` and `C_p(Y)` must have the same tightness. They must; this is a corollary of a
theorem of Okunev (2002). For infinite spaces the inequality `t(Y) ≤ t(X)` is proved in
`TopologyByExample.OpenProblems.Solutions.TbeOp0434.Cover`, and symmetry gives equality. Finite
compact Hausdorff spaces are discrete, of tightness `0` (empty) or `1`; if `X` is finite then
`C_p(X)` is locally compact, hence so is `C_p(Y)`, which forces `Y` to be finite; and `X` is empty
exactly when `C_p(X)` is a single point.

Okunev's Corollary 1.5 (Comment. Math. Univ. Carolin. 43 (2002), p. 337), with the proofs of
Theorem 1.1 and Proposition 1.2 on which it rests, and Problem 32 of *Open Problems in Topology*
(1990, p. 611) were read directly.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Cardinal Topology Filter

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0434

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

/-- An infinite compact `T₁` space has infinite tightness. -/
theorem aleph0_le_topTightness [T1Space X] [CompactSpace X] [Infinite X] :
    ℵ₀ ≤ topTightness X := by
  by_contra hlt
  rw [not_le] at hlt
  have hdisc : DiscreteTopology X := by
    refine discreteTopology_iff_forall_isClosed.2 fun s =>
      closure_subset_iff_isClosed.1 fun x hx => ?_
    obtain ⟨B, hBs, hB, hxB⟩ := topTightness_le_iff.1 le_rfl s x hx
    have hfin : B.Finite := lt_aleph0_iff_set_finite.1 (hB.trans_lt hlt)
    exact hBs (hfin.isClosed.closure_eq ▸ hxB)
  have : Finite X := finite_of_compact_of_discrete
  exact not_finite X

/-- A finite nonempty `T₁` space has tightness `1`. -/
theorem topTightness_eq_one [T1Space X] [Finite X] [Nonempty X] : topTightness X = 1 := by
  refine le_antisymm (topTightness_le_iff.2 fun A x hx => ?_) ?_
  · rw [(isClosed_discrete A).closure_eq] at hx
    exact ⟨{x}, singleton_subset_iff.2 hx, by simp, subset_closure rfl⟩
  · by_contra hlt
    rw [not_le, Cardinal.lt_one_iff] at hlt
    obtain ⟨x⟩ := ‹Nonempty X›
    obtain ⟨B, -, hB, hxB⟩ := topTightness_le_iff.1 hlt.le {x} x (subset_closure rfl)
    rw [nonpos_iff_eq_zero, mk_eq_zero_iff, isEmpty_coe_sort] at hB
    simp [hB] at hxB

/-- An empty space has tightness `0`. -/
theorem topTightness_eq_zero [IsEmpty X] : topTightness X = 0 :=
  le_antisymm (topTightness_le_iff.2 fun _ x => isEmptyElim x) (by simp)

/-- If `X` is empty and `C_p(X) ≃ₜ C_p(Y)`, then `Y` is empty. -/
theorem isEmpty_of_homeomorph [IsEmpty X] (h : CpSpace X ≃ₜ CpSpace Y) : IsEmpty Y := by
  by_contra hY
  rw [not_isEmpty_iff] at hY
  obtain ⟨y⟩ := hY
  set c₀ : CpSpace Y := ⟨fun _ => 0, continuous_const⟩
  set c₁ : CpSpace Y := ⟨fun _ => 1, continuous_const⟩
  have hsymm : h.symm c₀ = h.symm c₁ := Subtype.ext (funext fun x => isEmptyElim x)
  have hc := congrArg (fun g : CpSpace Y => g.val y) (h.symm.injective hsymm)
  simp [c₀, c₁] at hc

/-- If `X` is finite and `T₁`, `Y` is compact Hausdorff and `C_p(X) ≃ₜ C_p(Y)`, then `Y` is
finite: `C_p(X)` is locally compact, and `C_p(Y)` is locally compact only for finite `Y`. -/
theorem finite_of_homeomorph [T1Space X] [Finite X] [CompactSpace Y] [T2Space Y]
    (h : CpSpace X ≃ₜ CpSpace Y) : Finite Y := by
  let e : CpSpace X ≃ₜ (X → ℝ) :=
    { toFun := fun f => f.val
      invFun := fun f => ⟨f, continuous_of_discreteTopology⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := continuous_subtypeVal
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  have : LocallyCompactSpace (CpSpace Y) := (h.symm.trans e).isClosedEmbedding.locallyCompactSpace
  obtain ⟨K, hKc, hK⟩ := exists_compact_mem_nhds (cpZero Y)
  obtain ⟨I, hI, t, ht, hsub⟩ := exists_finite_of_mem_nhds hK
  refine Set.finite_univ_iff.1 (hI.subset fun y _ => ?_)
  by_contra hyI
  obtain ⟨M, hM⟩ := (hKc.image (continuous_cpEval y)).bddAbove
  obtain ⟨φ, hφ0, hφ1, -⟩ := exists_continuous_zero_one_of_isClosed hI.isClosed
    isClosed_singleton (disjoint_singleton_right.2 hyI)
  set g : CpSpace Y := ⟨fun z => (M + 1) * φ z, continuous_const.mul φ.continuous⟩
  have hg : g ∈ K := hsub g fun z hz => by
    simpa [g, hφ0 hz, cpZero] using mem_of_mem_nhds (ht z)
  have hle : g.val y ≤ M := hM ⟨g, hg, rfl⟩
  simp [g, hφ1 (mem_singleton y)] at hle
  norm_num at hle

/-- **TBE-OP-0434** holds: `t`-equivalent compact Hausdorff spaces have equal tightness. -/
theorem proved :
    TopologyByExample.OpenProblems.Opit1MobiOrderedCpMauldin.TEquivTwoCompactsTightnessEqual := by
  intro X Y _ _ _ _ _ _ _ _ ⟨h⟩
  rcases finite_or_infinite X with hX | hX
  · have hY : Finite Y := finite_of_homeomorph h
    rcases isEmpty_or_nonempty X with hXe | hXn
    · have := isEmpty_of_homeomorph h
      rw [topTightness_eq_zero, topTightness_eq_zero]
    · rcases isEmpty_or_nonempty Y with hYe | hYn
      · exact absurd (isEmpty_of_homeomorph h.symm) (not_isEmpty_of_nonempty X)
      · rw [topTightness_eq_one, topTightness_eq_one]
  · have hY : Infinite Y := by
      by_contra hY
      rw [not_infinite_iff_finite] at hY
      have : Finite X := finite_of_homeomorph h.symm
      exact not_finite X
    exact le_antisymm (topTightness_le_of_homeomorph h.symm aleph0_le_topTightness le_rfl)
      (topTightness_le_of_homeomorph h aleph0_le_topTightness le_rfl)

end TopologyByExample.OpenProblems.Solutions.TbeOp0434
