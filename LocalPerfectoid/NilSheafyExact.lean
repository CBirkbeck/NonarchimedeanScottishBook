/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-TauCeti.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Restriction
public import TauCeti.RingTheory.Huber.Uniform

import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.RingTheory.Adjoin.Inverse

/-!
# Exactness from the closed-image condition

Adapted from Tau Ceti's Spa.Localization.LaurentCover.Uniform. The private
decomposition and approximation proofs there hold for arbitrary rings.
Here we use them to deduce Laurent exactness from the closed-image
hypothesis alone, in order to treat nonreduced Tate rings.
-/

public section

open scoped Pointwise
open Topology TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Localization
open UniformSpace (Completion)

namespace LocalPerfectoid.ScottishBook
attribute [local instance] Classical.decEq

section Decomposition

variable {A : Type*} [CommRing A] [TopologicalSpace A] (P : PairOfDefinition A) (f : A)
  (S₁ : Type*) [CommRing S₁] [Algebra A S₁] [IsLocalization.Away (1 : A) S₁]
  (S₂ : Type*) [CommRing S₂] [Algebra A S₂] [IsLocalization.Away f S₂]
  (S₁₂ : Type*) [CommRing S₁₂] [Algebra A S₁₂] [IsLocalization.Away (1 * f) S₁₂]

-- The ring of definition `A₀[f², f, 1]/(1 · f)` of the overlap lies in `A₀[f, 1/f]`.
private theorem mem_adjoin_of_mem_locSubring {d : S₁₂}
    (hd : d ∈ locSubring P ({f * f, f, 1} : Finset A) (1 * f) S₁₂) :
    d ∈ Algebra.adjoin P.ringOfDefinition {algebraMap A S₁₂ f, (divBy 1 (1 * f) : S₁₂)} := by
  rw [locSubring_eq_adjoin, Subalgebra.mem_toSubring] at hd
  -- the generators `f²/(1 · f) = f`, `f/(1 · f) = 1` and `1/(1 · f)` all lie in `A₀[f, 1/f]`
  exact Algebra.adjoin_le (by simp [Set.range_subset_iff, Algebra.mem_adjoin_of_mem]) hd

omit [IsLocalization.Away (1 * f) S₁₂] in
-- An element of `A₀[f]` in the overlap is the image of an element of `A₀[f] ⊆ A`.
private theorem exists_algebraMap_eq_of_mem_adjoin {y : S₁₂}
    (hy : y ∈ Algebra.adjoin P.ringOfDefinition {algebraMap A S₁₂ f}) :
    ∃ p : A, algebraMap A S₁ p ∈ locSubring P ({f, 1} : Finset A) 1 S₁ ∧ algebraMap A S₁₂ p = y :=
        by
  rw [← Set.image_singleton, Algebra.adjoin_algebraMap] at hy
  obtain ⟨p, hp, rfl⟩ := Subalgebra.mem_map.1 hy
  refine ⟨p, ?_, rfl⟩
  -- the image of `p` in `A_1` lies in `A₀[f/1] ⊆ A₀[f/1, 1/1]`
  rw [locSubring_eq_adjoin, Subalgebra.mem_toSubring]
  refine Algebra.adjoin_mono (Set.image_subset_iff.2 <| Set.singleton_subset_iff.2 ?_)
    ((Algebra.adjoin_algebraMap _ S₁ {f}).ge (Subalgebra.mem_map.2 ⟨p, hp, rfl⟩))
  exact ⟨⟨f, by simp⟩, by simpa using divBy_mul_cancel_right (S := S₁) f 1⟩

-- An element of `A₀[1/f]` in the overlap is the image of an element of `A₀[1/f] ⊆ A_f`.
private theorem exists_awayLift_eq_of_mem_adjoin {z : S₁₂}
    (hz : z ∈ Algebra.adjoin P.ringOfDefinition {(divBy 1 (1 * f) : S₁₂)}) :
    ∃ q ∈ locSubring P ({1} : Finset A) f S₂, IsLocalization.Away.lift f
      (IsLocalization.Away.isUnit_of_dvd (1 * f) ⟨1, mul_comm 1 f⟩) q = z := by
  -- the image of `A₀[1/f]` is a subring, so it suffices that it contains `A₀` and `1/(1 · f)`
  refine Subring.mem_map.1 <| Subring.closure_le.2 ?_ (Algebra.mem_adjoin_iff.1 hz)
  rintro _ (⟨c, rfl⟩ | rfl)
  · refine ⟨_, algebraMap_mem_locSubring P _ f S₂ c.property, ?_⟩
    rw [IsLocalization.Away.lift_eq, IsScalarTower.algebraMap_apply P.ringOfDefinition A S₁₂,
      Algebra.algebraMap_ofSubsemiring_apply]
  · refine ⟨divBy 1 f, divBy_mem_locSubring P _ f S₂ (Finset.mem_singleton_self 1), ?_⟩
    rw [awayLift_divBy f 1 (1 * f) (mul_comm 1 f), mul_one]

-- `A₀[f², f, 1]/(1 · f) = A₀[f] + A₀[1/f]`, with `n`-th basic neighbourhoods: for `c ∈ D₁₂` and
-- `b ∈ Iⁿ`, the product `c · b` is the image of an element of `A` lying in `image(J₁ⁿ)` plus the
-- image of an element of `image(J₂ⁿ)`. These products generate `image(J₁₂ⁿ)`.
private theorem exists_mul_algebraMap_eq_add {c : S₁₂}
    (hc : c ∈ locSubring P ({f * f, f, 1} : Finset A) (1 * f) S₁₂) {n : ℕ} {b : P.ringOfDefinition}
    (hb : b ∈ P.idealOfDefinition ^ n) : ∃ p : A,
      algebraMap A S₁ p ∈ locIdealImage P ({f, 1} : Finset A) 1 S₁ n ∧ ∃ q ∈ locIdealImage P
        ({1} : Finset A) f S₂ n,
        c * algebraMap A S₁₂ b = algebraMap A S₁₂ p + IsLocalization.Away.lift f
          (IsLocalization.Away.isUnit_of_dvd (1 * f) ⟨1, mul_comm 1 f⟩) q := by
  -- `f · (1/(1 · f)) = 1`, so `A₀[f, 1/f] = A₀[f] + A₀[1/f]` as `A₀`-modules
  obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 <|
    (TauCeti.Algebra.toSubmodule_adjoin_pair_eq_sup_of_mul_eq_one (by simp)).le
      (mem_adjoin_of_mem_locSubring P f S₁₂ hc)
  obtain ⟨p, hp, rfl⟩ := exists_algebraMap_eq_of_mem_adjoin P f S₁ S₁₂ hy
  obtain ⟨q, hq, rfl⟩ := exists_awayLift_eq_of_mem_adjoin P f S₂ S₁₂ hz
  refine ⟨b * p, ?_, algebraMap A S₂ b * q, ?_, by simp [mul_add, mul_comm]⟩
  · rw [map_mul]
    exact locIdealImage_mul_locSubring_subset P _ _ _ n
      (Set.mul_mem_mul (algebraMap_mem_locIdealImage P _ _ _ hb) hp)
  · exact locIdealImage_mul_locSubring_subset P _ _ _ n
      (Set.mul_mem_mul (algebraMap_mem_locIdealImage P _ _ _ hb) hq)

-- The decomposition at each basic neighbourhood: `image(J₁₂ⁿ) = image(J₁ⁿ) + image(J₂ⁿ)`.
private theorem exists_eq_add_of_mem_locIdealImage (n : ℕ) {e : S₁₂}
    (he : e ∈ locIdealImage P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ n) :
    ∃ p : A, algebraMap A S₁ p ∈ locIdealImage P ({f, 1} : Finset A) 1 S₁ n ∧ ∃ q ∈ locIdealImage P
      ({1} : Finset A) f S₂ n,
      e = algebraMap A S₁₂ p + IsLocalization.Away.lift f
        (IsLocalization.Away.isUnit_of_dvd (1 * f) ⟨1, mul_comm 1 f⟩) q := by
  rw [mem_locIdealImage_iff, locIdeal_pow] at he
  obtain ⟨d, hd, rfl⟩ := he
  -- as an `A₀`-module `J₁₂ⁿ = Iⁿ • D₁₂`, so the scalars from `D₁₂` are absorbed into the
  -- generators `b • c` with `b ∈ Iⁿ` and `c ∈ D₁₂`
  let _ := (toLocSubring P ({f * f, f, 1} : Finset A) (1 * f) S₁₂).toAlgebra
  refine Submodule.smul_induction_on ((Ideal.smul_top_eq_map (P.idealOfDefinition ^ n)).ge hd)
    (fun b hb c _ ↦ ?_) fun x y ⟨p, hp, q, hq, e⟩ ⟨p', hp', q', hq', e'⟩ ↦ ?_
  · rw [Algebra.smul_def, Algebra.commutes, RingHom.algebraMap_toAlgebra, MulMemClass.coe_mul,
      toLocSubring_apply]
    exact exists_mul_algebraMap_eq_add P f S₁ S₂ S₁₂ c.property hb
  · refine ⟨p + p', by rw [map_add]; exact add_mem hp hp', q + q', add_mem hq hq', ?_⟩
    rw [AddMemClass.coe_add, e, e', map_add, map_add, add_add_add_comm]

-- Strictness of the difference map before completion (Buzzard–Verberkmoes, §2, the remark before
-- Lemma 2): if `w ∈ A_f` restricts into `image(J₁₂ⁿ)`, then up to an element of `image(J₂ⁿ)` it is
-- the image of some `p ∈ A` whose image in `A_1` lies in `image(J₁ⁿ)`.
private theorem exists_sub_mem_locIdealImage (n : ℕ) {w : S₂}
    (hw : IsLocalization.Away.lift f (IsLocalization.Away.isUnit_of_dvd (1 * f) ⟨1, mul_comm 1 f⟩)
      w ∈ locIdealImage P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ n) :
    ∃ p : A, algebraMap A S₁ p ∈ locIdealImage P ({f, 1} : Finset A) 1 S₁ n ∧
      w - algebraMap A S₂ p ∈ locIdealImage P ({1} : Finset A) f S₂ n := by
  obtain ⟨p, hp, q, hq, e⟩ := exists_eq_add_of_mem_locIdealImage P f S₁ S₂ S₁₂ n hw
  -- the comparison map `A_f → A_{1 · f}` is bijective: both are localisations away from `f`
  have : IsLocalization.Away f S₁₂ := .of_associated (.of_eq (one_mul f))
  obtain rfl : w = algebraMap A S₂ p + q :=
    (IsLocalization.bijective (.powers f) _ (IsLocalization.Away.lift_comp f _)).injective <| by
      rw [e, map_add, IsLocalization.Away.lift_eq]
  exact ⟨p, hp, by rwa [add_sub_cancel_left]⟩

end Decomposition

/-! ### Approximation on the Laurent cover -/

section Approximation

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (f : A)
  (S₁ : Type*) [CommRing S₁] [Algebra A S₁] [IsLocalization.Away (1 : A) S₁]
  (S₂ : Type*) [CommRing S₂] [Algebra A S₂] [IsLocalization.Away f S₂]
  (hden₂ : HasDenominatorPower P ({1} : Finset A) f S₂)
  (S₁₂ : Type*) [CommRing S₁₂] [Algebra A S₁₂] [IsLocalization.Away (1 * f) S₁₂]

-- If `a ∈ A` and `b ∈ A_f` approximate a pair agreeing on the overlap to within the `n`-th
-- neighbourhoods, then `a - b` restricts into the `n`-th basic neighbourhood of the overlap.
private theorem awayLift_sub_mem_locIdealImage :
    letI hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
    letI hden₁₂ := hasDenominatorPower_mul P ({f, 1} : Finset A) ({1} : Finset A)
      ({f * f, f, 1} : Finset A) 1 f S₁ S₂ S₁₂
      (by simp) (by simp) hden₁ hden₂
    letI := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isUniformAddGroup_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isTopologicalRing_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    ∀ {x₁ : Completion S₁} {x₂ : Completion S₂} {n : ℕ} {a : A} {b : S₂},
      restrictionRingHom P ({f, 1} : Finset A) 1 S₁ hden₁ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
        hden₁₂ f rfl (by simp) x₁ =
        restrictionRingHom P ({1} : Finset A) f S₂ hden₂ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
          hden₁₂ 1 (mul_comm 1 f)
          (by simp) x₂ →
      ((algebraMap A S₁ a : S₁) : Completion S₁) - x₁ ∈
        (localizationUniform P ({f, 1} : Finset A) 1 S₁ hden₁).completionIdealImage n →
      (b : Completion S₂) - x₂ ∈
          (localizationUniform P ({1} : Finset A) f S₂ hden₂).completionIdealImage n →
      IsLocalization.Away.lift f (IsLocalization.Away.isUnit_of_dvd (1 * f) ⟨1, mul_comm 1 f⟩)
        (algebraMap A S₂ a - b) ∈ locIdealImage P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ n := by
  let hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
  let hden₁₂ := hasDenominatorPower_mul P ({f, 1} : Finset A) ({1} : Finset A)
    ({f * f, f, 1} : Finset A) 1 f S₁ S₂ S₁₂
    (by simp) (by simp) hden₁ hden₂
  let _ := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  have _ := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  have _ := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  let _ := locUniformSpace P ({1} : Finset A) f S₂ hden₂
  have _ := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
  have _ := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
  let _ := locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
  have _ := isUniformAddGroup_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
  have _ := isTopologicalRing_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
  intro x₁ x₂ n a b h ha hb
  rw [← localizationUniform_idealImage P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂,
    ← coe_mem_completionIdealImage_iff]
  -- restricted to the overlap, `a - b` is `(a - x₁)|U₁∩U₂ - (b - x₂)|U₁∩U₂`
  convert sub_mem
    (restrictionRingHom_mem_completionIdealImage P ({f, 1} : Finset A) 1 S₁ hden₁
      ({f * f, f, 1} : Finset A) (1 * f) S₁₂
      hden₁₂ f rfl (by simp) n _ ha)
    (restrictionRingHom_mem_completionIdealImage P ({1} : Finset A) f S₂ hden₂
      ({f * f, f, 1} : Finset A) (1 * f) S₁₂
      hden₁₂ 1 (mul_comm 1 f) (by simp) n _ hb) using 1
  -- the `x₁`, `x₂` terms cancel by `h`, and both sides restrict `a` to the overlap
  simp [h, UniformSpace.Completion.coe_sub]

-- Pairs agreeing on the overlap lie in the closure of the image of `A`: approximate them from
-- `A` and `A_f`, and remove the error on the overlap by the strictness of the difference map.
private theorem mem_closure_range_laurentCover :
    letI hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
    letI hden₁₂ := hasDenominatorPower_mul P ({f, 1} : Finset A) ({1} : Finset A)
      ({f * f, f, 1} : Finset A) 1 f S₁ S₂ S₁₂
      (by simp) (by simp) hden₁ hden₂
    letI := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isUniformAddGroup_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isTopologicalRing_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    ∀ {x₁ : Completion S₁} {x₂ : Completion S₂},
      restrictionRingHom P ({f, 1} : Finset A) 1 S₁ hden₁ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
        hden₁₂ f rfl (by simp) x₁ =
        restrictionRingHom P ({1} : Finset A) f S₂ hden₂ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
          hden₁₂ 1 (mul_comm 1 f)
          (by simp) x₂ →
      (x₁, x₂) ∈ closure (Set.range (RingHom.prod (toCompletionLoc P ({f, 1} : Finset A) 1 S₁ hden₁)
        (toCompletionLoc P ({1} : Finset A) f S₂ hden₂))) := by
  let hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
  let _ := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  have _ := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  have _ := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
  let _ := locUniformSpace P ({1} : Finset A) f S₂ hden₂
  have _ := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
  have _ := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
  intro x₁ x₂ h
  refine mem_closure_iff_nhds.2 fun t ht ↦ ?_
  obtain ⟨u, hu, v, hv, huv⟩ := mem_nhds_prod_iff.1 ht
  obtain ⟨n₁, hn₁⟩ :=
      (localizationUniform P ({f, 1} : Finset A) 1 S₁ hden₁).mem_nhds_completion_iff.1 hu
  obtain ⟨n₂, hn₂⟩ := (localizationUniform P ({1} : Finset A) f S₂ hden₂).mem_nhds_completion_iff.1
      hv
  -- approximate `x₁` by `a ∈ A` and `x₂` by `b ∈ A_f`, then correct `a` by `p`
  obtain ⟨y, hy⟩ :=
    (localizationUniform P ({f, 1} : Finset A) 1 S₁ hden₁).exists_coe_sub_mem_completionIdealImage
        (max n₁ n₂) x₁
  -- every element of `A_1` comes from `A`
  obtain ⟨a, rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem (1 : A) .one y
  obtain ⟨b, hb⟩ :=
    (localizationUniform P ({1} : Finset A) f S₂ hden₂).exists_coe_sub_mem_completionIdealImage
        (max n₁ n₂) x₂
  obtain ⟨p, hp, hq⟩ := exists_sub_mem_locIdealImage P f S₁ S₂ S₁₂ (max n₁ n₂)
    (awayLift_sub_mem_locIdealImage P f S₁ S₂ hden₂ S₁₂ h hy hb)
  refine ⟨_, huv ⟨?_, ?_⟩, a - p, rfl⟩
  -- `a - p = x₁ + (a - p - x₁)`, where `a - p - x₁ ∈ K_{max n₁ n₂} ⊆ K_{n₁}`; likewise at `x₂`
  · simpa only [RingHom.prod_apply, add_sub_cancel] using
      hn₁ _ (completionIdealImage_anti _ (le_max_left n₁ n₂)
        (toCompletionLoc_sub_mem_completionIdealImage P ({f, 1} : Finset A) 1 S₁ hden₁ (a := a - p)
          hy
          (by simpa using hp)))
  · simpa only [RingHom.prod_apply, add_sub_cancel] using
      hn₂ _ (completionIdealImage_anti _ (le_max_right n₁ n₂)
        (toCompletionLoc_sub_mem_completionIdealImage P ({1} : Finset A) f S₂ hden₂ (a := a - p) hb
          (by rwa [map_sub, sub_right_comm])))

end Approximation


section Exact
variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  (P : PairOfDefinition A) (f : A)
  (S₁ : Type*) [CommRing S₁] [Algebra A S₁] [IsLocalization.Away (1 : A) S₁]
  (S₂ : Type*) [CommRing S₂] [Algebra A S₂] [IsLocalization.Away f S₂]
  (hden₂ : HasDenominatorPower P ({1} : Finset A) f S₂)
  (S₁₂ : Type*) [CommRing S₁₂] [Algebra A S₁₂] [IsLocalization.Away (1 * f) S₁₂]

/-- Laurent restriction into both completed charts is a closed embedding. -/
abbrev LaurentClosed : Prop :=
    letI hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
    letI := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    IsClosedEmbedding
      (RingHom.prod (toCompletionLoc P ({f, 1} : Finset A) 1 S₁ hden₁)
          (toCompletionLoc P ({1} : Finset A) f S₂ hden₂))


theorem laurent_exact_of_closed (hc : LaurentClosed P f S₁ S₂ hden₂) :
    letI hden₁ := hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁
    letI hden₁₂ := hasDenominatorPower_mul P ({f, 1} : Finset A) ({1} : Finset A)
      ({f * f, f, 1} : Finset A) 1 f S₁ S₂ S₁₂
      (by simp) (by simp) hden₁ hden₂
    letI := locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isUniformAddGroup_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := isTopologicalRing_locUniformSpace P ({f, 1} : Finset A) 1 S₁ hden₁
    letI := locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isUniformAddGroup_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := isTopologicalRing_locUniformSpace P ({1} : Finset A) f S₂ hden₂
    letI := locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isUniformAddGroup_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    letI := isTopologicalRing_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ hden₁₂
    Function.Exact
      (RingHom.prod (toCompletionLoc P ({f, 1} : Finset A) 1 S₁ hden₁)
          (toCompletionLoc P ({1} : Finset A) f S₂ hden₂))
      ((restrictionRingHom P ({f, 1} : Finset A) 1 S₁ hden₁ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
          hden₁₂ f rfl
          (by simp)).toAddMonoidHom.comp
          (AddMonoidHom.fst (UniformSpace.Completion S₁) (UniformSpace.Completion S₂)) -
        (restrictionRingHom P ({1} : Finset A) f S₂ hden₂ ({f * f, f, 1} : Finset A) (1 * f) S₁₂
          hden₁₂ 1 (mul_comm 1 f)
          (by simp)).toAddMonoidHom.comp
          (AddMonoidHom.snd (UniformSpace.Completion S₁) (UniformSpace.Completion S₂))) := by
  have _ := isUniformAddGroup_locUniformSpace P ({f * f, f, 1} : Finset A) (1 * f) S₁₂ <|
    hasDenominatorPower_mul P ({f, 1} : Finset A) ({1} : Finset A) ({f * f, f, 1} : Finset A) 1 f S₁
      S₂ S₁₂ (by simp) (by simp)
      (hasDenominatorPower_denom_one P ({f, 1} : Finset A) S₁) hden₂
  rintro ⟨x₁, x₂⟩
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.sub_apply, AddMonoidHom.comp_apply,
    AddMonoidHom.coe_fst, AddMonoidHom.coe_ofClass, AddMonoidHom.coe_snd, sub_eq_zero]
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- a pair agreeing on `U₁ ∩ U₂` lies in the closure of the image of `A`, which is closed
    exact hc.isClosed_range
      |>.closure_subset (mem_closure_range_laurentCover P f S₁ S₂ hden₂ S₁₂ h)
  · -- both restrictions of the image of `a ∈ A` are the image of `a` in `A⟨U₁ ∩ U₂⟩`
    rintro ⟨a, rfl, rfl⟩
    simp only [← RingHom.comp_apply, restrictionRingHom_comp_toCompletionLoc]


end Exact
end LocalPerfectoid.ScottishBook
