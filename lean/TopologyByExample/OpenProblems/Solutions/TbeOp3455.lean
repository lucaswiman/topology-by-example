/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import TopologyByExample.OpenProblems.GeneralAndOrdered

/-!
# Monotonically compact Hausdorff spaces are metrizable

Problem TBE-OP-3455 (Bennett–Lutzer, *Open Problems in Topology II*, Ch. 1, Question 10(c)) asks
whether every first-countable monotonically compact linearly ordered topological space is
metrizable. The answer is yes; Gruenhage proved it for every monotonically compact LOTS (2008) and
then for every monotonically compact Hausdorff space (2009). We prove the Hausdorff version, so
neither the order nor first countability is used beyond the Hausdorff property.

A *monotone compactness operator* `r` assigns to every open cover a finite open refinement covering
the space, such that whenever an open cover refines another, so do their images.

## Proof outline

* Monotone compactness gives compactness, so the space is completely regular; for each ordered
  pair `a = (x, y)` of distinct points fix a continuous `g a : X → ℝ` with `g a x = 0` and
  `g a y = 1`.
* `exists_finset_refine`: for any family of two-set open covers `{U i, V i}` there is a finite set
  `E` of indices such that every member of every `r {U i, V i}` lies in `U j` or `V j` for some
  `j ∈ E` (apply monotonicity to the union of all the covers).
* `false_of_seq`: there are no points `p n` with open neighbourhoods `W n`, `p n ∉ W i` for `i < n`,
  and members `B n ∈ r {W n, {p n}ᶜ}` containing all earlier points.
* Sorting the pairs into countably many classes by the sizes of two refinements, the infinite
  Ramsey theorem for pairs (`exists_strictMono_const`) and `false_of_seq` show that finitely many
  `g a` separate the pairs of each class. Countably many continuous real functions then separate
  the points, so `X` embeds into a countable power of `ℝ`.

Question 10(c) (p. 5), Gruenhage's 2008 Theorem 4.1 and his 2009 Theorem 0.1 with its proof
(whose Claim 2 is the finite-refinement step above) were read directly, the papers in the author's
manuscript versions.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

namespace TopologyByExample.OpenProblems.Solutions.TbeOp3455

open Set Function Topology TopologicalSpace

/-! ### The infinite Ramsey theorem for pairs -/

/-- The infinite Ramsey theorem for pairs: a colouring of the pairs of natural numbers with finitely
many colours has an infinite homogeneous set, given as a strictly increasing sequence. -/
theorem exists_strictMono_const {κ : Type*} [Finite κ] (c : ℕ → ℕ → κ) :
    ∃ (φ : ℕ → ℕ) (k : κ), StrictMono φ ∧ ∀ i j, i < j → c (φ i) (φ j) = k := by
  classical
  have : Nonempty κ := ⟨c 0 0⟩
  have step : ∀ A : Set ℕ, A.Infinite → ∃ B : Set ℕ, ∃ k : κ, B.Infinite ∧
      (∀ n ∈ B, n ∈ A ∧ sInf A < n) ∧ ∀ n ∈ B, c (sInf A) n = k := by
    intro A hA
    have hA' : {n ∈ A | sInf A < n}.Infinite :=
      (hA.sdiff (finite_Iic (sInf A))).mono fun n (hn : n ∈ A \ Iic (sInf A)) =>
        ⟨hn.1, not_le.1 hn.2⟩
    obtain ⟨k, hk⟩ : ∃ k, {n ∈ {n ∈ A | sInf A < n} | c (sInf A) n = k}.Infinite := by
      by_contra! h
      exact hA' ((finite_iUnion h).subset fun n hn => mem_iUnion.2 ⟨c (sInf A) n, hn, rfl⟩)
    exact ⟨_, k, hk, fun n hn => hn.1, fun n hn => hn.2⟩
  choose! B col hBinf hBsub hBcol using step
  set A : ℕ → Set ℕ := fun n => B^[n] univ
  have hAsucc : ∀ n, A (n + 1) = B (A n) := fun n => iterate_succ_apply' B n univ
  have hAinf : ∀ n, (A n).Infinite := by
    intro n
    induction n with
    | zero => exact infinite_univ
    | succ n ih => rw [hAsucc]; exact hBinf _ ih
  have hAanti : Antitone A := antitone_nat_of_succ_le fun n x hx => by
    rw [hAsucc] at hx
    exact (hBsub _ (hAinf n) x hx).1
  set m : ℕ → ℕ := fun n => sInf (A n)
  have hmem : ∀ n, m n ∈ A n := fun n => Nat.sInf_mem (hAinf n).nonempty
  have hlt : ∀ i j, i < j → m j ∈ B (A i) := fun i j hij => by
    rw [← hAsucc]
    exact hAanti (Nat.succ_le_of_lt hij) (hmem j)
  obtain ⟨k, hk⟩ := Finite.exists_infinite_fiber (fun n => col (A n))
  have hF : (Set.ofPred (· ∈ (fun n => col (A n)) ⁻¹' {k})).Infinite := infinite_coe_iff.1 hk
  refine ⟨m ∘ Nat.nth (· ∈ (fun n => col (A n)) ⁻¹' {k}), k, fun i j hij => ?_, fun i j hij => ?_⟩
  · have h := Nat.nth_strictMono hF hij
    exact (hBsub _ (hAinf _) _ (hlt _ _ h)).2
  · have h := Nat.nth_strictMono hF hij
    have hcol : col (A (Nat.nth _ i)) = k := Nat.nth_mem_of_infinite hF i
    exact (hBcol _ (hAinf _) _ (hlt _ _ h)).trans hcol

/-! ### Monotone compactness operators -/

variable {X : Type*} [TopologicalSpace X]

/-- `r` is a *monotone compactness operator*: it assigns to every open cover a finite open
refinement covering the space, and preserves refinement between open covers. -/
def IsMonoCompactOp (r : Set (Set X) → Set (Set X)) : Prop :=
  (∀ 𝒰, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ →
      (r 𝒰).Finite ∧ (∀ V ∈ r 𝒰, IsOpen V ∧ ∃ U ∈ 𝒰, V ⊆ U) ∧ ⋃₀ (r 𝒰) = univ) ∧
    (∀ 𝒰 𝒱, (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = univ → (∀ V ∈ 𝒱, IsOpen V) → ⋃₀ 𝒱 = univ →
      (∀ U ∈ 𝒰, ∃ V ∈ 𝒱, U ⊆ V) → ∀ W ∈ r 𝒰, ∃ W' ∈ r 𝒱, W ⊆ W')

/-- A pair of open sets consists of open sets. -/
theorem forall_mem_pair_isOpen {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    ∀ W ∈ ({U, V} : Set (Set X)), IsOpen W := by
  rintro W (rfl | rfl) <;> assumption

omit [TopologicalSpace X] in
/-- A pair of sets whose union is everything covers the space. -/
theorem sUnion_pair_eq_univ {U V : Set X} (h : U ∪ V = univ) : ⋃₀ ({U, V} : Set (Set X)) = univ :=
  by rw [sUnion_pair]; exact h

omit [TopologicalSpace X] in
/-- An open neighbourhood of a point together with the complement of the point covers the
space. -/
theorem union_compl_singleton_eq_univ {U : Set X} {x : X} (hx : x ∈ U) : U ∪ {x}ᶜ = univ :=
  eq_univ_of_forall fun y => by
    by_cases h : y = x
    · exact Or.inl (h ▸ hx)
    · exact Or.inr h

variable {r : Set (Set X) → Set (Set X)}

/-- A space with a monotone compactness operator is compact. -/
theorem compactSpace_of_isMonoCompactOp (hr : IsMonoCompactOp r) : CompactSpace X := by
  classical
  refine ⟨isCompact_of_finite_subcover fun {ι} U hU hsub => ?_⟩
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨∅, hsub.trans (by simp)⟩
  have hcov : ⋃₀ range U = univ := by
    rw [sUnion_range]; exact univ_subset_iff.1 hsub
  obtain ⟨hfin, hsub', hunion⟩ := hr.1 (range U) (forall_mem_range.2 hU) hcov
  have : ∀ V ∈ r (range U), ∃ i, V ⊆ U i := fun V hV => by
    obtain ⟨-, _, ⟨i, rfl⟩, h⟩ := hsub' V hV
    exact ⟨i, h⟩
  choose! j hj using this
  refine ⟨hfin.toFinset.image j, fun x _ => ?_⟩
  obtain ⟨V, hV, hxV⟩ := mem_sUnion.1 (hunion.symm ▸ mem_univ x)
  exact mem_iUnion₂.2 ⟨j V, Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hV), hj V hV hxV⟩

/-- The finite-refinement lemma: for a family of two-set open covers `{U i, V i}` there is a finite
set `E` of indices such that every member of every `r {U i, V i}` is contained in `U j` or in `V j`
for some `j ∈ E`. -/
theorem exists_finset_refine (hr : IsMonoCompactOp r) {ι : Type*} (U V : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hV : ∀ i, IsOpen (V i)) (hUV : ∀ i, U i ∪ V i = univ) :
    ∃ E : Finset ι, ∀ i, ∀ B ∈ r {U i, V i}, ∃ j ∈ E, B ⊆ U j ∨ B ⊆ V j := by
  classical
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨∅, fun i => isEmptyElim i⟩
  have : Nonempty ι := ⟨i₀⟩
  set C : Set (Set X) := ⋃ i, {U i, V i}
  have hCo : ∀ W ∈ C, IsOpen W := by
    intro W hW
    obtain ⟨i, hi⟩ := mem_iUnion.1 hW
    exact forall_mem_pair_isOpen (hU i) (hV i) W hi
  have hCu : ⋃₀ C = univ := by
    refine univ_subset_iff.1 ((hUV i₀).symm.subset.trans ?_)
    rintro x (hx | hx)
    · exact ⟨U i₀, mem_iUnion.2 ⟨i₀, Or.inl rfl⟩, hx⟩
    · exact ⟨V i₀, mem_iUnion.2 ⟨i₀, Or.inr rfl⟩, hx⟩
  obtain ⟨hfin, hsub, -⟩ := hr.1 C hCo hCu
  have : ∀ B ∈ r C, ∃ j, B ⊆ U j ∨ B ⊆ V j := by
    intro B hB
    obtain ⟨-, W, hW, hBW⟩ := hsub B hB
    obtain ⟨j, hj⟩ := mem_iUnion.1 hW
    rcases hj with rfl | rfl
    · exact ⟨j, Or.inl hBW⟩
    · exact ⟨j, Or.inr hBW⟩
  choose! j hj using this
  refine ⟨hfin.toFinset.image j, fun i B hB => ?_⟩
  obtain ⟨B', hB', hBB'⟩ := hr.2 {U i, V i} C (forall_mem_pair_isOpen (hU i) (hV i))
    (sUnion_pair_eq_univ (hUV i)) hCo hCu (fun W hW => ⟨W, mem_iUnion.2 ⟨i, hW⟩, le_rfl⟩) B hB
  exact ⟨j B', Finset.mem_image_of_mem _ (hfin.mem_toFinset.2 hB'),
    (hj B' hB').imp hBB'.trans hBB'.trans⟩

/-- There is no sequence of points `p n` with open neighbourhoods `W n` such that `p n ∉ W i` for
`i < n`, together with members `B n ∈ r {W n, {p n}ᶜ}` containing every earlier point `p i`. -/
theorem false_of_seq [T1Space X] (hr : IsMonoCompactOp r) (p : ℕ → X) (W B : ℕ → Set X)
    (hW : ∀ n, IsOpen (W n)) (hpW : ∀ n, p n ∈ W n) (hlt : ∀ i n, i < n → p n ∉ W i)
    (hB : ∀ i n, i < n → B n ∈ r {W n, {p n}ᶜ} ∧ p i ∈ B n) : False := by
  obtain ⟨E, hE⟩ := exists_finset_refine hr W (fun n => {p n}ᶜ) hW
    (fun _ => isOpen_compl_singleton) (fun n => union_compl_singleton_eq_univ (hpW n))
  set m := E.sup id + 1
  obtain ⟨j, hjE, hj⟩ := hE (m + 1) (B (m + 1)) (hB m (m + 1) (lt_add_one m)).1
  have hjm : j < m := Nat.lt_succ_of_le (Finset.le_sup (f := id) hjE)
  rcases hj with h | h
  · exact hlt j m hjm (h (hB m (m + 1) (lt_add_one m)).2)
  · exact h (hB j (m + 1) (by omega)).2 rfl

/-- In a cover by finitely many sets listed by `e`, every point lies in some listed member. -/
theorem exists_index_mem (hr : IsMonoCompactOp r) {U V : Set X} (hU : IsOpen U) (hV : IsOpen V)
    (hUV : U ∪ V = univ) {N : ℕ} {e : Fin N → Set X} (he : r {U, V} ⊆ range e) (x : X) :
    ∃ j, e j ∈ r {U, V} ∧ x ∈ e j := by
  obtain ⟨-, -, hunion⟩ := hr.1 _ (forall_mem_pair_isOpen hU hV) (sUnion_pair_eq_univ hUV)
  obtain ⟨B, hB, hxB⟩ := mem_sUnion.1 (hunion.symm ▸ mem_univ x)
  obtain ⟨j, rfl⟩ := he hB
  exact ⟨j, hB, hxB⟩

/-- Ordered pairs of distinct points. -/
abbrev Pairs (X : Type*) : Type _ := {a : X × X // a.1 ≠ a.2}

/-- A Hausdorff space with a monotone compactness operator is metrizable. -/
theorem metrizableSpace_of_isMonoCompactOp [T2Space X] (hr : IsMonoCompactOp r) :
    MetrizableSpace X := by
  classical
  have := compactSpace_of_isMonoCompactOp hr
  -- Urysohn functions for ordered pairs of distinct points
  have hsep : ∀ a : Pairs X, ∃ g : X → ℝ, Continuous g ∧ g a.val.1 = 0 ∧
      g a.val.2 = 1 := by
    intro a
    obtain ⟨f, hf, hf0, hf1⟩ :=
      CompletelyRegularSpace.completely_regular a.val.1 {a.val.2} isClosed_singleton a.property
    exact ⟨fun x => (f x : ℝ), continuous_subtypeVal.comp hf, by simp [hf0],
      by simp [hf1 (mem_singleton _)]⟩
  choose g hgc hg0 hg1 using hsep
  set U : Pairs X → Set X := fun a => g a ⁻¹' Iio (1 / 3) with hUdef
  set V : Pairs X → Set X := fun a => g a ⁻¹' Ioi (2 / 3) with hVdef
  have hUo : ∀ a, IsOpen (U a) := fun a => isOpen_Iio.preimage (hgc a)
  have hVo : ∀ a, IsOpen (V a) := fun a => isOpen_Ioi.preimage (hgc a)
  have hxU : ∀ a : Pairs X, a.val.1 ∈ U a := fun a => by
    simp only [hUdef, mem_preimage, mem_Iio, hg0]; norm_num
  have hyV : ∀ a : Pairs X, a.val.2 ∈ V a := fun a => by
    simp only [hVdef, mem_preimage, mem_Ioi, hg1]; norm_num
  have hcov1 : ∀ a : Pairs X, U a ∪ {a.val.1}ᶜ = univ := fun a =>
    union_compl_singleton_eq_univ (hxU a)
  have hcov2 : ∀ a : Pairs X, V a ∪ {a.val.2}ᶜ = univ := fun a =>
    union_compl_singleton_eq_univ (hyV a)
  -- the classes of pairs
  set inK : ℕ × ℕ → Pairs X → Prop := fun N a =>
    (∃ e : Fin N.1 → Set X, r {U a, {a.val.1}ᶜ} ⊆ range e) ∧
      ∃ e : Fin N.2 → Set X, r {V a, {a.val.2}ᶜ} ⊆ range e
  have hclass : ∀ N : ℕ × ℕ, ∃ S : Finset (Pairs X), ∀ b, inK N b →
      ∃ a ∈ S, g a b.val.1 ≠ g a b.val.2 := by
    intro N
    by_contra! h
    obtain ⟨a, ha, hrel⟩ := exists_seq_of_forall_finset_exists (inK N)
      (fun a b => g a b.val.1 = g a b.val.2) (fun S _ => h S)
    have ha' : ∀ n, (∃ e : Fin N.1 → Set X, r {U (a n), {(a n).val.1}ᶜ} ⊆ range e) ∧
        ∃ e : Fin N.2 → Set X, r {V (a n), {(a n).val.2}ᶜ} ⊆ range e := ha
    choose e₁ he₁ using fun n => (ha' n).1
    choose e₂ he₂ using fun n => (ha' n).2
    choose j₁ hj₁ using fun i n => exists_index_mem hr (hUo (a n)) isOpen_compl_singleton
      (hcov1 (a n)) (he₁ n) (a i).val.1
    choose j₂ hj₂ using fun i n => exists_index_mem hr (hVo (a n)) isOpen_compl_singleton
      (hcov2 (a n)) (he₂ n) (a i).val.2
    obtain ⟨φ, ⟨b, k₁, k₂⟩, hφ, hc⟩ := exists_strictMono_const
      (fun i n => (decide ((a n).val.1 ∈ U (a i)), j₁ i n, j₂ i n))
    simp only [Prod.mk.injEq] at hc
    cases b with
    | false =>
      refine false_of_seq hr (fun n => (a (φ n)).val.1) (fun n => U (a (φ n)))
        (fun n => e₁ (φ n) k₁) (fun n => hUo _) (fun n => hxU _) (fun i n hin => ?_)
        (fun i n hin => ?_)
      · simpa using (hc i n hin).1
      · rw [← (hc i n hin).2.1]
        exact hj₁ (φ i) (φ n)
    | true =>
      refine false_of_seq hr (fun n => (a (φ n)).val.2) (fun n => V (a (φ n)))
        (fun n => e₂ (φ n) k₂) (fun n => hVo _) (fun n => hyV _) (fun i n hin => ?_)
        (fun i n hin => ?_)
      · have h1 : g (a (φ i)) (a (φ n)).val.1 < 1 / 3 := by simpa [hUdef] using (hc i n hin).1
        rw [hrel _ _ (hφ hin)] at h1
        simp only [hVdef, mem_preimage, mem_Ioi, not_lt]
        linarith
      · rw [← (hc i n hin).2.2]
        exact hj₂ (φ i) (φ n)
  choose S hS using hclass
  -- every pair lies in some class
  have hall : ∀ b : Pairs X, ∃ N, inK N b := by
    intro b
    obtain ⟨hfin₁, -, -⟩ := hr.1 _ (forall_mem_pair_isOpen (hUo b) isOpen_compl_singleton)
      (sUnion_pair_eq_univ (hcov1 b))
    obtain ⟨hfin₂, -, -⟩ := hr.1 _ (forall_mem_pair_isOpen (hVo b) isOpen_compl_singleton)
      (sUnion_pair_eq_univ (hcov2 b))
    obtain ⟨N₁, e₁, he₁⟩ := hfin₁.fin_embedding
    obtain ⟨N₂, e₂, he₂⟩ := hfin₂.fin_embedding
    exact ⟨(N₁, N₂), ⟨e₁, he₁.symm.subset⟩, ⟨e₂, he₂.symm.subset⟩⟩
  -- embed into a countable power of `ℝ`
  set T : Set (Pairs X) := ⋃ N, (S N : Set (Pairs X))
  have : Countable T := (countable_iUnion fun N => (S N).countable_toSet).to_subtype
  let Φ : X → T → ℝ := fun x t => g t x
  have hΦc : Continuous Φ := continuous_pi fun t => hgc t
  have hΦi : Injective Φ := by
    intro x y hxy
    by_contra hne
    obtain ⟨N, hN⟩ := hall ⟨(x, y), hne⟩
    obtain ⟨a, haS, ha⟩ := hS N _ hN
    exact ha (congrFun hxy ⟨a, mem_iUnion.2 ⟨N, haS⟩⟩)
  exact (hΦc.isClosedEmbedding hΦi).isEmbedding.metrizableSpace

/-- **TBE-OP-3455** holds: every first-countable monotonically compact LOTS is metrizable (indeed
every monotonically compact Hausdorff space is). -/
theorem proved : GeneralAndOrdered.BennettLutzerFirstCountableMonotonicallyCompactLOTS := by
  intro X _ hX _ hmc
  obtain ⟨o, ho⟩ := hX
  obtain ⟨r, hr⟩ := hmc
  let := o
  have := ho
  exact metrizableSpace_of_isMonoCompactOp (r := r) hr

end TopologyByExample.OpenProblems.Solutions.TbeOp3455
