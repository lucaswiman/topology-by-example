/-
Copyright (c) 2026 Lucas Wiman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lucas Wiman
-/
module

public import Mathlib.Algebra.Group.MinimalAxioms
public import TopologyByExample.OpenProblems.DefinitionsExt

/-!
# A regular paratopological group with no coarser Hausdorff group topology

We construct, after Ravsky's example, a regular Hausdorff paratopological group `RavskyGroup`
that admits no continuous injective homomorphism into a `T₁` topological group.

**The local group.** `Lamplighter` is the group of pairs `(f, k)` with `f : ℤ → ZMod 2` and
`k : ℤ`, multiplied by `(f, k) (g, l) = (f + g (· - k), k + l)`. Its *positive* elements are those
with `k ≥ 0` and `f` supported in `[0, k)`: they form a submonoid, and they are exactly the
products of the two generators `a = (0, 1)` and `b = (δ₀, 1)`. On positive elements, counting the
lamps that are on modulo three (`Lamplighter.bCount`, the number of letters `b` in the word) is
additive, while `(a b⁻¹)² = 1` and the counts of `a` and `b` are `0` and `1`.

**The group.** `RavskyGroup` is the product of `ZMod 3` (written multiplicatively) with the
eventually trivial sequences `ℕ → Lamplighter`. For `n : ℕ` the set `tail n` consists of the
elements whose coordinates are trivial below `n` and positive from `n` on, and whose `ZMod 3`
component is the sum of the counts of the coordinates. These sets form a decreasing sequence of
submonoids, and the translates `x * tail n` are a base of a topology.

**Properties.** Every element commutes with `tail k` for large `k`, so multiplication is jointly
continuous. If `g ∉ tail n`, then `g * tail k` misses `tail n` for large `k`, so each translate
of `tail n` is clopen and the space is regular; since the sets `tail n` meet in `{1}`, it is
Hausdorff. Finally, the central element `c = (1, 1)` is `(x y⁻¹)²` for some `x, y ∈ tail n`, for
every `n` (take `a` and `b` in coordinate `n`). A continuous homomorphism `f` into a topological
group therefore maps `c` into every neighbourhood of `1`; in a `T₁` group, `f c = 1`, so `f` is not
injective.

Ravsky's Example 4.1 (Mat. Stud. 16 (2001), p. 47) and its proof, and Guran's Problem 5 (Mat.
Stud. 10 (1998), p. 224), were read directly. The book of Arhangel'skii and Tkachenko was not read
directly: the wording of its Open Problem 2.4.2 was checked only through Tkachenko's 2019 report on
the book's problems and an earlier literature search made with OpenAI's Codex.

This file was written by Claude (Anthropic's AI model) working under the direction of
Lucas Wiman (lucaswiman).
-/

@[expose] public section

open Set Filter Function Topology

namespace TopologyByExample.OpenProblems.Solutions.TbeOp0652

/-! ### Tail topologies on groups -/

section Tail

variable {G : Type*} [Group G] [TopologicalSpace G] {W : ℕ → Set G}

/-- The neighbourhoods of each point `x` have the translates `x * W n` as a base. -/
def HasTailBasis (W : ℕ → Set G) : Prop :=
  ∀ x : G, (𝓝 x).HasBasis (fun _ => True) fun n => (x * ·) '' W n

/-- Multiplication is jointly continuous for a tail topology given by a decreasing sequence of
submonoids each of whose elements commutes with every element of the late submonoids. -/
theorem HasTailBasis.continuous_mul (hb : HasTailBasis W) (hanti : Antitone W)
    (hmul : ∀ n x y, x ∈ W n → y ∈ W n → x * y ∈ W n)
    (hcomm : ∀ g : G, ∃ N, ∀ k, N ≤ k → ∀ w ∈ W k, w * g = g * w) :
    Continuous fun p : G × G => p.1 * p.2 := by
  refine continuous_iff_continuousAt.2 fun ⟨g, h⟩ => ?_
  have hp : (𝓝 (g, h)).HasBasis (fun _ => True)
      fun n => ((g * ·) '' W n) ×ˢ ((h * ·) '' W n) := by
    rw [nhds_prod_eq]
    exact (hb g).prod_same_index_anti (hb h)
      (fun _ _ _ _ hij => image_mono (hanti hij)) (fun _ _ _ _ hij => image_mono (hanti hij))
  refine (hp.tendsto_iff (hb (g * h))).2 fun n _ => ?_
  obtain ⟨N, hN⟩ := hcomm h
  refine ⟨max n N, trivial, ?_⟩
  rintro ⟨_, _⟩ ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩
  refine ⟨u * v, hmul n u v (hanti (le_max_left _ _) hu) (hanti (le_max_left _ _) hv), ?_⟩
  simp only
  rw [show g * u * (h * v) = g * (u * h) * v by group, hN _ (le_max_right _ _) u hu]
  group

/-- The basic sets of a tail topology are closed if every `g ∉ W n` has a translate `g * W k`
disjoint from `W n`. -/
theorem HasTailBasis.isClosed (hb : HasTailBasis W)
    (hclosed : ∀ (g : G) n, g ∉ W n → ∃ k, ∀ u ∈ W k, g * u ∉ W n) (a : G) (n : ℕ) :
    IsClosed ((a * ·) '' W n) := by
  refine isOpen_compl_iff.1 (isOpen_iff_mem_nhds.2 fun y hy => ?_)
  have hy' : a⁻¹ * y ∉ W n := fun h => hy ⟨_, h, by simp⟩
  obtain ⟨k, hk⟩ := hclosed _ n hy'
  refine (hb y).mem_iff.2 ⟨k, trivial, ?_⟩
  rintro _ ⟨u, hu, rfl⟩ ⟨w, hw, hwu⟩
  refine hk u hu ?_
  simp only at hwu
  rw [mul_assoc, ← hwu]
  simpa using hw

/-- A tail topology whose basic sets are closed is regular. -/
theorem HasTailBasis.regularSpace (hb : HasTailBasis W)
    (hclosed : ∀ (g : G) n, g ∉ W n → ∃ k, ∀ u ∈ W k, g * u ∉ W n) : RegularSpace G :=
  .of_hasBasis hb fun a n _ => hb.isClosed hclosed a n

/-- A tail topology with closed basic sets is Hausdorff if the sets `W n` meet in `{1}`. -/
theorem HasTailBasis.t2Space (hb : HasTailBasis W) (hanti : Antitone W)
    (hclosed : ∀ (g : G) n, g ∉ W n → ∃ k, ∀ u ∈ W k, g * u ∉ W n)
    (htriv : ∀ g : G, (∀ n, g ∈ W n) → g = 1) : T2Space G := by
  refine t2Space_iff_disjoint_nhds.2 fun x y hxy => ?_
  have hg : y⁻¹ * x ≠ 1 := fun h => hxy (inv_mul_eq_one.1 h).symm
  obtain ⟨n, hn⟩ : ∃ n, y⁻¹ * x ∉ W n := by
    by_contra! h
    exact hg (htriv _ h)
  obtain ⟨k, hk⟩ := hclosed _ n hn
  refine ((hb x).disjoint_iff (hb y)).2 ⟨max n k, trivial, max n k, trivial, ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
  refine hk u (hanti (le_max_right _ _) hu) ?_
  simp only at hvu
  have : y⁻¹ * x * u = v := by rw [mul_assoc, ← hvu]; group
  rw [this]
  exact hanti (le_max_left _ _) hv

/-- If `c = (x y⁻¹)²` for some `x, y ∈ W n`, for every `n`, then every continuous homomorphism
from a tail topology into a `T₁` topological group maps `c` to `1`. -/
theorem HasTailBasis.map_eq_one (hb : HasTailBasis W) {c : G}
    (hc : ∀ n, ∃ x ∈ W n, ∃ y ∈ W n, (x * y⁻¹) ^ 2 = c)
    {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T1Space H]
    (f : G →* H) (hf : Continuous f) : f c = 1 := by
  by_contra hne
  let φ : G × G → H := fun p => (f p.1 * (f p.2)⁻¹) ^ 2
  have hφ : Continuous φ := by fun_prop
  have h1 : φ (1, 1) ∈ ({f c}ᶜ : Set H) := by
    simp only [φ, map_one, inv_one, mul_one, one_pow, mem_compl_iff, mem_singleton_iff]
    exact Ne.symm hne
  have hO : φ ⁻¹' {f c}ᶜ ∈ 𝓝 ((1 : G), (1 : G)) :=
    hφ.continuousAt.preimage_mem_nhds (isOpen_compl_singleton.mem_nhds h1)
  have hb1 : (𝓝 (1 : G)).HasBasis (fun _ => True) W := by simpa using hb 1
  rw [nhds_prod_eq] at hO
  obtain ⟨n, -, hn⟩ := hb1.prod_self.mem_iff.1 hO
  obtain ⟨x, hx, y, hy, hxy⟩ := hc n
  have := hn (Set.mk_mem_prod hx hy)
  simp only [mem_preimage, mem_compl_iff, mem_singleton_iff, φ] at this
  exact this (by rw [← hxy, map_pow, map_mul, map_inv])

end Tail

/-! ### The local group -/

/-- The group of pairs `(f, k)`, `f : ℤ → ZMod 2`, `k : ℤ`, with
`(f, k) (g, l) = (f + g (· - k), k + l)`. -/
@[ext] structure Lamplighter where
  /-- The lamp configuration. -/
  lamps : ℤ → ZMod 2
  /-- The shift. -/
  shift : ℤ

namespace Lamplighter

instance : Mul Lamplighter :=
  ⟨fun x y => ⟨fun i => x.lamps i + y.lamps (i - x.shift), x.shift + y.shift⟩⟩
instance : One Lamplighter := ⟨⟨0, 0⟩⟩
instance : Inv Lamplighter := ⟨fun x => ⟨fun i => -x.lamps (i + x.shift), -x.shift⟩⟩

@[simp] theorem mul_lamps (x y : Lamplighter) (i : ℤ) :
    (x * y).lamps i = x.lamps i + y.lamps (i - x.shift) := rfl
@[simp] theorem mul_shift (x y : Lamplighter) : (x * y).shift = x.shift + y.shift := rfl
@[simp] theorem one_lamps (i : ℤ) : (1 : Lamplighter).lamps i = 0 := rfl
@[simp] theorem one_shift : (1 : Lamplighter).shift = 0 := rfl
@[simp] theorem inv_lamps (x : Lamplighter) (i : ℤ) : x⁻¹.lamps i = -x.lamps (i + x.shift) := rfl
@[simp] theorem inv_shift (x : Lamplighter) : x⁻¹.shift = -x.shift := rfl

instance : Group Lamplighter := Group.ofLeftAxioms
  (fun x y z => by
    ext i
    · simp only [mul_lamps, mul_shift, sub_add_eq_sub_sub]; ring
    · simp only [mul_shift]; ring)
  (fun x => by ext i <;> simp)
  (fun x => by
    ext i
    · simp only [mul_lamps, inv_lamps, inv_shift, one_lamps, sub_neg_eq_add, neg_add_cancel]
    · simp)

/-- The positive elements: shift `k ≥ 0` and lamps supported in `[0, k)`. -/
def IsPositive (x : Lamplighter) : Prop :=
  0 ≤ x.shift ∧ ∀ i, (i < 0 ∨ x.shift ≤ i) → x.lamps i = 0

/-- The number of lamps on in `[0, k)`, modulo three. -/
def bCount (x : Lamplighter) : ZMod 3 :=
  ∑ i ∈ Finset.range x.shift.toNat, ((x.lamps i).val : ZMod 3)

theorem isPositive_one : IsPositive 1 := ⟨le_rfl, fun _ _ => rfl⟩

theorem bCount_one : bCount 1 = 0 := by simp [bCount]

theorem IsPositive.mul {x y : Lamplighter} (hx : IsPositive x) (hy : IsPositive y) :
    IsPositive (x * y) := by
  refine ⟨by simp only [mul_shift]; linarith [hx.1, hy.1], fun i hi => ?_⟩
  simp only [mul_lamps]
  rcases hi with hi | hi
  · rw [hx.2 i (.inl hi), hy.2 _ (.inl (by linarith [hx.1]))]; rfl
  · simp only [mul_shift] at hi
    rw [hx.2 i (.inr (by linarith [hy.1])), hy.2 _ (.inr (by linarith))]; rfl

theorem IsPositive.bCount_mul {x y : Lamplighter} (hx : IsPositive x) (hy : IsPositive y) :
    bCount (x * y) = bCount x + bCount y := by
  obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hx.1
  obtain ⟨l, hl⟩ := Int.eq_ofNat_of_zero_le hy.1
  have hkl : (x * y).shift.toNat = k + l := by simp [hk, hl]; omega
  rw [bCount, hkl, Finset.sum_range_add, bCount, bCount, hk, hl]
  simp only [Int.toNat_natCast]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_lamps, hy.2 _ (.inl (by rw [hk]; simp at hi; omega)), add_zero]
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_lamps, hx.2 _ (.inr (by rw [hk]; push_cast; omega)), zero_add, hk]
    congr 3
    push_cast; ring

theorem bCount_mul_of {x y : Lamplighter} (h : (IsPositive x ∧ IsPositive y) ∨ x = 1 ∨ y = 1) :
    bCount (x * y) = bCount x + bCount y := by
  rcases h with ⟨hx, hy⟩ | rfl | rfl
  · exact hx.bCount_mul hy
  · simp [bCount_one]
  · simp [bCount_one]

/-- The generator `a = (0, 1)`. -/
def genA : Lamplighter := ⟨0, 1⟩

/-- The generator `b = (δ₀, 1)`. -/
def genB : Lamplighter := ⟨fun i => if i = 0 then 1 else 0, 1⟩

theorem isPositive_genA : IsPositive genA := ⟨zero_le_one, fun _ _ => rfl⟩

theorem isPositive_genB : IsPositive genB := ⟨zero_le_one, fun i hi => by
  have hi' : i < 0 ∨ 1 ≤ i := hi
  have : i ≠ 0 := by omega
  simp [genB, this]⟩

theorem bCount_genA : bCount genA = 0 := by simp [bCount, genA]

theorem bCount_genB : bCount genB = 1 := by simp [bCount, genB]; rfl

theorem sq_genA_mul_inv_genB : (genA * genB⁻¹) ^ 2 = 1 := by
  ext i
  · simp only [pow_two, mul_lamps, inv_lamps, mul_shift, inv_shift, one_lamps, genA, genB,
      Pi.zero_apply, zero_add]
    split_ifs <;> first | decide | omega
  · simp [pow_two, genA, genB]

end Lamplighter

open Lamplighter

/-! ### The group and its topology -/

/-- The eventually trivial sequences in `Lamplighter`. -/
def eventuallyOne : Subgroup (ℕ → Lamplighter) where
  carrier := {f | ∃ N, ∀ i, N ≤ i → f i = 1}
  one_mem' := ⟨0, fun _ _ => rfl⟩
  mul_mem' := by
    rintro f g ⟨M, hM⟩ ⟨N, hN⟩
    exact ⟨max M N, fun i hi => by
      simp [hM i (le_of_max_le_left hi), hN i (le_of_max_le_right hi)]⟩
  inv_mem' := by
    rintro f ⟨N, hN⟩
    exact ⟨N, fun i hi => by simp [hN i hi]⟩

/-- Ravsky's group: `ZMod 3` (written multiplicatively) times the eventually trivial sequences in
`Lamplighter`. -/
abbrev RavskyGroup : Type := Multiplicative (ZMod 3) × eventuallyOne

/-- The `i`-th `Lamplighter` coordinate of an element of `RavskyGroup`. -/
def coord (x : RavskyGroup) (i : ℕ) : Lamplighter := (x.2 : ℕ → Lamplighter) i

@[simp] theorem coord_mul (x y : RavskyGroup) (i : ℕ) : coord (x * y) i = coord x i * coord y i :=
  rfl

@[simp] theorem coord_one (i : ℕ) : coord 1 i = 1 := rfl

theorem exists_coord_eq_one (x : RavskyGroup) : ∃ N, ∀ i, N ≤ i → coord x i = 1 := x.2.property

theorem finite_support_bCount (x : RavskyGroup) :
    (support fun i => bCount (coord x i)).Finite := by
  obtain ⟨N, hN⟩ := exists_coord_eq_one x
  refine (Set.finite_Iio N).subset fun i hi => ?_
  by_contra h
  exact hi (show bCount (coord x i) = 0 by rw [hN i (not_lt.1 h), bCount_one])

/-- The sum of the counts of the coordinates. -/
noncomputable def label (x : RavskyGroup) : ZMod 3 := ∑ᶠ i, bCount (coord x i)

theorem label_mul {x y : RavskyGroup}
    (h : ∀ i, (IsPositive (coord x i) ∧ IsPositive (coord y i)) ∨ coord x i = 1 ∨ coord y i = 1) :
    label (x * y) = label x + label y := by
  rw [label, label, label,
    ← finsum_add_distrib (finite_support_bCount x) (finite_support_bCount y)]
  exact finsum_congr fun i => by rw [coord_mul, bCount_mul_of (h i)]

/-- The tail submonoid: coordinates trivial below `n`, positive from `n` on, and `ZMod 3`
component equal to the label. -/
def tail (n : ℕ) : Set RavskyGroup :=
  {x | (∀ i < n, coord x i = 1) ∧ (∀ i, n ≤ i → IsPositive (coord x i)) ∧
    Multiplicative.toAdd x.1 = label x}

theorem one_mem_tail (n : ℕ) : (1 : RavskyGroup) ∈ tail n :=
  ⟨fun _ _ => rfl, fun _ _ => isPositive_one, by simp [label, bCount_one]⟩

theorem mul_mem_tail (n : ℕ) (x y : RavskyGroup) (hx : x ∈ tail n) (hy : y ∈ tail n) :
    x * y ∈ tail n := by
  refine ⟨fun i hi => by simp [hx.1 i hi, hy.1 i hi], fun i hi => ?_, ?_⟩
  · rw [coord_mul]; exact (hx.2.1 i hi).mul (hy.2.1 i hi)
  · rw [label_mul, Prod.fst_mul, toAdd_mul, hx.2.2, hy.2.2]
    intro i
    rcases lt_or_ge i n with hi | hi
    · exact .inr (.inl (hx.1 i hi))
    · exact .inl ⟨hx.2.1 i hi, hy.2.1 i hi⟩

theorem antitone_tail : Antitone tail := by
  intro m n hmn x hx
  refine ⟨fun i hi => hx.1 i (lt_of_lt_of_le hi hmn), fun i hi => ?_, hx.2.2⟩
  rcases lt_or_ge i n with h | h
  · rw [hx.1 i h]; exact isPositive_one
  · exact hx.2.1 i h

theorem commute_tail (g : RavskyGroup) :
    ∃ N, ∀ k, N ≤ k → ∀ w ∈ tail k, w * g = g * w := by
  obtain ⟨N, hN⟩ := exists_coord_eq_one g
  refine ⟨N, fun k hk w hw => Prod.ext (mul_comm _ _) (Subtype.ext (funext fun i => ?_))⟩
  change coord w i * coord g i = coord g i * coord w i
  rcases lt_or_ge i k with h | h
  · rw [hw.1 i h, one_mul, mul_one]
  · rw [hN i (hk.trans h), one_mul, mul_one]

theorem exists_disjoint_tail (g : RavskyGroup) (n : ℕ) (hg : g ∉ tail n) :
    ∃ k, ∀ u ∈ tail k, g * u ∉ tail n := by
  obtain ⟨N, hN⟩ := exists_coord_eq_one g
  refine ⟨max n N, fun u hu hgu => hg ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩⟩
  · have := hgu.1 i hi
    rwa [coord_mul, hu.1 i (lt_of_lt_of_le hi (le_max_left _ _)), mul_one] at this
  · rcases lt_or_ge i (max n N) with h | h
    · have := hgu.2.1 i hi
      rwa [coord_mul, hu.1 i h, mul_one] at this
    · rw [hN i (le_of_max_le_right h)]; exact isPositive_one
  · have h1 := hgu.2.2
    rw [label_mul, Prod.fst_mul, toAdd_mul, hu.2.2] at h1
    · exact add_right_cancel h1
    · intro i
      rcases lt_or_ge i (max n N) with h | h
      · exact .inr (.inr (hu.1 i h))
      · exact .inr (.inl (hN i (le_of_max_le_right h)))

theorem eq_one_of_forall_mem_tail (g : RavskyGroup) (hg : ∀ n, g ∈ tail n) : g = 1 := by
  have hco : ∀ i, coord g i = 1 := fun i => (hg (i + 1)).1 i (Nat.lt_succ_self i)
  have hL : label g = 0 := by simp [label, hco, bCount_one]
  refine Prod.ext ?_ (Subtype.ext (funext hco))
  have := (hg 0).2.2
  rw [hL] at this
  exact this

/-- The central element `(1, 1)`. -/
def central : RavskyGroup := (Multiplicative.ofAdd 1, 1)

theorem central_ne_one : central ≠ 1 := by
  intro h
  have := congrArg (fun x : RavskyGroup => Multiplicative.toAdd x.1) h
  simp [central] at this

/-- The sequence equal to `x` at `n` and trivial elsewhere. -/
def singleSeq (n : ℕ) (x : Lamplighter) : ℕ → Lamplighter := Pi.mulSingle n x

/-- The element with coordinate `x` at `n`, trivial elsewhere, and `ZMod 3` component the count
of `x`. -/
def single (n : ℕ) (x : Lamplighter) : RavskyGroup :=
  (Multiplicative.ofAdd (bCount x), ⟨singleSeq n x, n + 1, fun i hi => by
    rw [singleSeq, Pi.mulSingle_eq_of_ne (show i ≠ n by omega)]⟩)

theorem coord_single (n : ℕ) (x : Lamplighter) (i : ℕ) :
    coord (single n x) i = singleSeq n x i := rfl

theorem single_mem_tail (n : ℕ) {x : Lamplighter} (hx : IsPositive x) : single n x ∈ tail n := by
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · rw [coord_single, singleSeq, Pi.mulSingle_eq_of_ne (by omega)]
  · rw [coord_single, singleSeq]
    rcases eq_or_ne i n with rfl | h
    · rwa [Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne h]; exact isPositive_one
  · rw [label, finsum_eq_single _ n fun i hi => by
      rw [coord_single, singleSeq, Pi.mulSingle_eq_of_ne hi, bCount_one]]
    rw [coord_single, singleSeq, Pi.mulSingle_eq_same]
    rfl

theorem sq_single_mul_inv (n : ℕ) : (single n genA * (single n genB)⁻¹) ^ 2 = central := by
  rw [pow_two]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · change Multiplicative.ofAdd (bCount genA) * (Multiplicative.ofAdd (bCount genB))⁻¹ *
      (Multiplicative.ofAdd (bCount genA) * (Multiplicative.ofAdd (bCount genB))⁻¹) =
      Multiplicative.ofAdd 1
    rw [bCount_genA, bCount_genB]
    decide
  · change singleSeq n genA * (singleSeq n genB)⁻¹ * (singleSeq n genA * (singleSeq n genB)⁻¹) = 1
    rw [singleSeq, singleSeq, ← pow_two, ← Pi.mulSingle_inv, ← Pi.mulSingle_mul,
      ← Pi.mulSingle_pow, sq_genA_mul_inv_genB, Pi.mulSingle_one]

/-- The neighbourhood filter of `x`, generated by the translates `x * tail n`. -/
def tailFilter (x : RavskyGroup) : Filter RavskyGroup := (⨅ n, 𝓟 (tail n)).map (x * ·)

theorem hasBasis_tailFilter (x : RavskyGroup) :
    (tailFilter x).HasBasis (fun _ => True) fun n => (x * ·) '' tail n :=
  (hasBasis_iInf_principal antitone_tail.directed_ge).map _

/-- The topology on `RavskyGroup` with base the translates of the tail submonoids. It is a scoped
instance, since `RavskyGroup` is reducible to a product type. -/
scoped instance : TopologicalSpace RavskyGroup := .mkOfNhds tailFilter

theorem hasTailBasis : HasTailBasis tail := fun x => by
  rw [show 𝓝 x = tailFilter x from TopologicalSpace.nhds_mkOfNhds_of_hasBasis
    hasBasis_tailFilter (fun a n _ => ⟨1, one_mem_tail n, mul_one a⟩) (fun a n _ => ?_) x]
  · exact hasBasis_tailFilter x
  refine (hasBasis_tailFilter a).eventually_iff.2 ⟨n, trivial, ?_⟩
  rintro _ ⟨w, hw, rfl⟩
  refine (hasBasis_tailFilter _).mem_iff.2 ⟨n, trivial, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨w * u, mul_mem_tail n w u hw hu, (mul_assoc _ _ _).symm⟩

/-- `RavskyGroup` is a paratopological group. -/
theorem isParatopologicalGroup : IsParatopologicalGroup RavskyGroup :=
  hasTailBasis.continuous_mul antitone_tail mul_mem_tail commute_tail

scoped instance : RegularSpace RavskyGroup := hasTailBasis.regularSpace exists_disjoint_tail

scoped instance : T2Space RavskyGroup :=
  hasTailBasis.t2Space antitone_tail exists_disjoint_tail eq_one_of_forall_mem_tail

/-- No continuous homomorphism from `RavskyGroup` into a `T₁` topological group is injective. -/
theorem not_injective {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T1Space H] (f : RavskyGroup →* H) (hf : Continuous f) : ¬ Injective f := fun hinj =>
  central_ne_one (hinj (by
    rw [hasTailBasis.map_eq_one (fun n => ⟨_, single_mem_tail n isPositive_genA, _,
      single_mem_tail n isPositive_genB, sq_single_mul_inv n⟩) f hf, map_one]))

end TopologyByExample.OpenProblems.Solutions.TbeOp0652
