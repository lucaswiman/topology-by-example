/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import TopologyByExample.OpenProblems.PearlTopologyProceedings1
public import TopologyByExample.Theorems.UltrafilterCardinalities

/-!
# Not every separable compactum is an image of a countably dense homogeneous compactum

Problem TBE-OP-4305 (problem H35 of Nyikos's problem section, contributed by Arhangel'skii)
asks whether every nonempty separable compact Hausdorff space is a continuous image of a countably
dense homogeneous (CDH) compact Hausdorff space. The answer is no, by a cardinality bound of
Arhangel'skii and van Mill: a Hausdorff CDH space has at most continuum many points. The space of
ultrafilters on `ℕ` is a separable compact Hausdorff space with `2 ^ 𝔠` points, so it is not a
continuous image of any Hausdorff CDH space.

The bound is proved by coding. Fix a countable dense set `D`. For a point `x ∉ D`, the set
`D ∪ {x}` is countable and dense, so some homeomorphism `h` carries it onto `D`. The partial map
`D → D` given by `h⁻¹` (undefined at the single point of `D` sent outside `D`) determines `h⁻¹` on
the dense set `h '' D`, hence determines `h`, hence determines `x`. There are only continuum many
such partial maps.

## Main results

* `mk_le_continuum_of_isCountablyDenseHomogeneous`: a Hausdorff CDH space has cardinality at most
  `𝔠`.
* `disproved`: the negation of the problem.

Theorem 2.1 of Arhangel'skii and van Mill (Proc. Amer. Math. Soc. 141 (2013), p. 4032) and its
proof, and problem H35 (Topology Proc. 20 (1995), p. 300), were read directly; the coding argument
above is their proof of Theorem 2.1, specialised to CDH spaces.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Cardinal Set Function Topology TopologicalSpace

namespace TopologyByExample.OpenProblems.Solutions.TbeOp4305

variable {X : Type*} [TopologicalSpace X]

/-- The code of a homeomorphism relative to a set `D`: its inverse restricted to `D`, recorded
only where it lands back in `D`. -/
noncomputable def code (D : Set X) (h : X ≃ₜ X) : D → Option D := by
  classical
  exact fun d => if hd : h.symm d ∈ D then some ⟨h.symm d, hd⟩ else none

/-- If two homeomorphisms carry `D ∪ {x}` and `D ∪ {y}` onto a dense set `D`, with `x ∉ D`,
and have the same code relative to `D`, then `x = y`. -/
theorem eq_of_code_eq [T2Space X] {D : Set X} (hD : Dense D) {x y : X} (hx : x ∉ D)
    {g h : X ≃ₜ X} (hg : g '' insert x D = D) (hh : h '' insert y D = D)
    (hc : code D g = code D h) : x = y := by
  classical
  have hgD : g '' D ⊆ D :=
    calc g '' D ⊆ g '' insert x D := image_mono (subset_insert x D)
      _ = D := hg
  have hdense : Dense (g '' D) := g.isQuotientMap.surjective.denseRange.dense_image
    g.continuous hD
  have heq : EqOn g.symm h.symm (g '' D) := by
    rintro _ ⟨d, hd, rfl⟩
    have hz : g d ∈ D := hgD ⟨d, hd, rfl⟩
    have := congrFun hc ⟨g d, hz⟩
    simp only [code, Homeomorph.symm_apply_apply, hd, dite_true] at this
    split_ifs at this with h'
    · simp only [Option.some.injEq, Subtype.mk.injEq] at this
      rw [g.symm_apply_apply]
      exact this
  have hsymm : g.symm = h.symm :=
    Homeomorph.ext (congrFun (Continuous.ext_on hdense g.symm.continuous h.symm.continuous heq))
  have hgh : g = h := by
    rw [← g.symm_symm, hsymm, h.symm_symm]
  subst hgh
  have hins : insert x D = insert y D :=
    g.injective.image_injective (hg.trans hh.symm)
  have : x ∈ insert y D := hins ▸ mem_insert x D
  rcases this with h1 | h1
  · exact h1
  · exact absurd h1 hx

/-- **Arhangel'skii–van Mill.** A Hausdorff countably dense homogeneous space has at most
continuum many points. -/
theorem mk_le_continuum_of_isCountablyDenseHomogeneous [T2Space X]
    (hX : IsCountablyDenseHomogeneous X) : #X ≤ 𝔠 := by
  classical
  obtain ⟨hsep, hhom⟩ := hX
  obtain ⟨D, hDc, hD⟩ := hsep.exists_countable_dense
  have hcount : ∀ x, (insert x D).Countable ∧ Dense (insert x D) :=
    fun x => ⟨hDc.insert x, hD.mono (subset_insert x D)⟩
  choose hom hhom' using fun x => hhom _ D (hcount x).1 (hcount x).2 hDc hD
  have : Countable D := hDc.to_subtype
  let F : X → D ⊕ (D → Option D) := fun x =>
    if hx : x ∈ D then Sum.inl ⟨x, hx⟩ else Sum.inr (code D (hom x))
  have hF : Injective F := by
    intro x y hxy
    by_cases hx : x ∈ D <;> by_cases hy : y ∈ D
    · simpa only [F, hx, hy, ↓reduceDIte, Sum.inl.injEq, Subtype.mk.injEq] using hxy
    · simp only [F, hx, hy, ↓reduceDIte, reduceCtorEq] at hxy
    · simp only [F, hx, hy, ↓reduceDIte, reduceCtorEq] at hxy
    · simp only [F, hx, hy, ↓reduceDIte, Sum.inr.injEq] at hxy
      exact eq_of_code_eq hD hx (hhom' x) (hhom' y) hxy
  calc #X ≤ #(D ⊕ (D → Option D)) := mk_le_of_injective hF
    _ = #D + #(Option D) ^ #D := by simp
    _ ≤ ℵ₀ + ℵ₀ ^ ℵ₀ := by
        have hD0 : #D ≤ ℵ₀ := mk_le_aleph0
        have hO : #(Option D) ≤ ℵ₀ := mk_le_aleph0
        exact add_le_add hD0
          ((power_le_power_right hO).trans (power_le_power_left aleph0_ne_zero hD0))
    _ = 𝔠 := by rw [aleph0_power_aleph0, aleph0_add_continuum]

/-- The space of ultrafilters on `ℕ` is separable: the principal ultrafilters are dense. -/
theorem separableSpace_ultrafilter_nat : SeparableSpace (Ultrafilter ℕ) :=
  ⟨⟨range pure, countable_range _, denseRange_pure⟩⟩

/-- **TBE-OP-4305** fails: the space of ultrafilters on `ℕ` is a nonempty separable compact
Hausdorff space that is not a continuous image of a countably dense homogeneous compact Hausdorff
space, since it has `2 ^ 𝔠` points while such spaces have at most `𝔠`. -/
theorem disproved : ¬ PearlTopologyProceedings1.PearlH35SeparableCompactImageOfCdhCompact := by
  intro H
  obtain ⟨X, _, f, -, hT2, hcdh, -, hf⟩ := H (Ultrafilter ℕ) ⟨pure 0⟩ inferInstance inferInstance
    separableSpace_ultrafilter_nat
  have h1 : #(Ultrafilter ℕ) ≤ #X := mk_le_of_surjective hf
  have h2 := mk_le_continuum_of_isCountablyDenseHomogeneous hcdh
  rw [UltrafilterCardinalities.stoneCech] at h1
  exact (cantor 𝔠).not_ge (h1.trans h2)

end TopologyByExample.OpenProblems.Solutions.TbeOp4305
