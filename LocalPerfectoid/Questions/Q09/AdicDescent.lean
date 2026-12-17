module

public import LocalPerfectoid.Questions.Q09.Descent
public import TauCeti.RingTheory.Huber.AdicHom.Basic
import Mathlib.RingTheory.Localization.Algebra
import TauCeti.Topology.Algebra.Module.ModuleTopology

/-! # Descent of stable uniformity along adic maps of Huber rings

Localize a continuous module retraction and prove continuity of the
resulting additive map using the powers of arbitrary ideals of definition.
This argument uses neither analyticity nor a pseudouniformizer.
-/

@[expose] public section
noncomputable section
namespace ScottishNine
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace
open LocalPerfectoid.ScottishBook

namespace AdicSummand

variable {A D S R : Type*} [CommRing A] [CommRing D] [CommRing S] [CommRing R]
    [Algebra A S] [Algebra D R] (e : A →+* D)
    (r : D →+ A) (s : A) [IsLocalization.Away s S] [IsLocalization.Away (e s) R]
    (j : S →+* R) (hj : ∀ a, j (algebraMap A S a) = algebraMap D R (e a))
    (l : R →+ S) (lc : ∀ b, l (algebraMap D R b) = algebraMap A S (r b))
    (ll : ∀ x y, l (j x * y) = x * l y)
    [TopologicalSpace A] [TopologicalSpace D]
    (P : PairOfDefinition A) (Q : PairOfDefinition D)
    (T : Set A) (M : Set D) (hM : M = e '' T)

include hj lc ll hM in
private theorem term {n m : ℕ} (hr : ∀ b ∈ Q.idealImage n, r b ∈ P.idealImage m)
    {x : R} (hx : x ∈ Q.locSubring M (e s) R) :
    ∀ b ∈ Q.idealImage n,
      l (algebraMap D R b * x) ∈ P.locIdealImage T s S m := by
  let U := Set.range (fun f : M ↦ (divBy (f : D) (e s) : R))
  have hu : Submonoid.closure U ≤ ((P.locSubring T s S).map j).toSubmonoid := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨⟨d, hd⟩, rfl⟩
    rw [hM] at hd
    obtain ⟨a, ha, rfl⟩ := hd
    exact ⟨divBy a s, P.divBy_mem_locSubring T s S ha, Summand.map_divBy e s j hj a⟩
  have hy : x ∈ Submodule.span Q.ringOfDefinition (Submonoid.closure U : Set R) := by
    rw [← Algebra.adjoin_eq_span]
    rwa [Q.locSubring_eq_adjoin] at hx
  clear hx
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro b hb
    rw [mul_add, map_add]
    exact AddSubgroup.add_mem _ (hx b hb) (hy b hb)
  | smul a x _ hx =>
    intro b hb
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Q.ringOfDefinition D R,
      Algebra.algebraMap_ofSubsemiring_apply, ← mul_assoc, ← map_mul]
    exact hx _ (by rw [mul_comm]; exact Q.mul_mem_idealImage a.property hb)
  | mem μ hμ =>
    intro b hb
    obtain ⟨a, ha, rfl⟩ := hu hμ
    rw [mul_comm _ (j a), ll, lc, mul_comm]
    obtain ⟨z, hz, hz'⟩ := (P.mem_idealImage m).mp (hr b hb)
    rw [← hz']
    exact P.locIdealImage_mul_locSubring_subset T s S m
      (Set.mul_mem_mul (P.algebraMap_mem_locIdealImage T s S hz) ha)

include hj lc ll hM in
/-- A localized module map inherits the original filtration bounds. -/
theorem filtration {n m : ℕ} (hr : ∀ b ∈ Q.idealImage n, r b ∈ P.idealImage m)
    {x : R} (hx : x ∈ Q.locIdealImage M (e s) R n) :
    l x ∈ P.locIdealImage T s S m := by
  obtain ⟨d, hd, rfl⟩ := (Q.mem_locIdealImage_iff M (e s) R n).mp hx
  clear hx
  rw [Q.locIdeal_pow_eq_span] at hd
  suffices ∀ w : Q.locSubring M (e s) R, l ((d : R) * (w : R)) ∈ P.locIdealImage T s S m by
    simpa using this 1
  induction hd using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro w
    rw [Subring.coe_add, add_mul, map_add]
    exact AddSubgroup.add_mem _ (hx _) (hy _)
  | smul a x _ hx =>
    intro w
    rw [smul_eq_mul, Subring.coe_mul, mul_comm (a : R), mul_assoc]
    exact hx (a * w)
  | mem μ hμ =>
    intro w
    obtain ⟨b, hb, rfl⟩ := hμ
    rw [Q.toLocSubring_apply]
    exact term e r s j hj l lc ll P Q T M hM hr w.property _
      ((Q.mem_idealImage n).mpr ⟨b, hb, rfl⟩)

variable [IsTopologicalRing A] [IsTopologicalRing D]

include hj lc ll hM in
theorem continuous_localized (hr : Continuous r)
    (hT : P.HasDenominatorPower T s S) (hD : Q.HasDenominatorPower M (e s) R) :
    letI := P.locTopology T s S hT
    letI := Q.locTopology M (e s) R hD
    Continuous l := by
  let _ := P.locTopology T s S hT
  let _ := Q.locTopology M (e s) R hD
  have _ := P.isTopologicalRing_locTopology T s S hT
  have _ := Q.isTopologicalRing_locTopology M (e s) R hD
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  apply ((Q.hasBasis_nhds_zero_locTopology M (e s) R hD).tendsto_iff
    (P.hasBasis_nhds_zero_locTopology T s S hT)).mpr
  intro m _
  have hU : r ⁻¹' (P.idealImage m : Set A) ∈ 𝓝 (0 : D) :=
    hr.continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact P.hasBasis_nhds_zero.mem_of_mem (i := m) trivial)
  obtain ⟨n, _, hn⟩ := Q.hasBasis_nhds_zero.mem_iff.mp hU
  exact ⟨n, trivial, fun _ hx ↦ filtration e r s j hj l lc ll P Q T M hM (fun _ hb ↦ hn hb) hx⟩

end AdicSummand

open ScottishBookQuestions

variable {A D : Type*} [CommRing A] [CommRing D] [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace D] [IsTopologicalRing D] [IsHuberRing A] [IsHuberRing D]

omit [IsTopologicalRing A] [IsHuberRing A] [IsHuberRing D] in
/-- An inducing adic morphism reflects uniformity. -/
theorem uniform_of_adic_inducing (e : A →+* D) (h : IsAdicHom e) (hi : IsInducing e)
    [IsUniform D] : IsUniform A := by
  apply isUniform_iff.mpr
  apply isBounded_iff.mpr
  intro U hU
  rw [hi.nhds_eq_comap, map_zero, Filter.mem_comap] at hU
  obtain ⟨W, hW, hWU⟩ := hU
  obtain ⟨V, hV, hV'⟩ := isBounded_iff.mp (isUniform_iff.mp (inferInstance : IsUniform D)) W hW
  refine ⟨e ⁻¹' V, h.continuousAt_zero.preimage_mem_nhds (map_zero e ▸ hV), ?_⟩
  rintro _ ⟨a, ha, b, hb, rfl⟩
  apply hWU
  rw [Set.mem_preimage, map_mul]
  exact hV' (Set.mul_mem_mul ha (h.isPowerBounded_map hb))

/-- Stable uniformity descends along an adic ring homomorphism admitting a
continuous linear retraction. The two rings may be nonanalytic. -/
theorem stablyUniform_of_adic_splitting (e : A →+* D) (h : IsAdicHom e)
    (r : D →+ A) (h1 : r 1 = 1) (hl : ∀ a b, r (e a * b) = a * r b) (hr : Continuous r)
    (P : PairOfDefinition A) (Q : PairOfDefinition D) (hQ : UniformCharts Q) :
    UniformCharts P := by
  classical
  intro L t hT
  let M := L.image e
  have hM : (M : Set D) = e '' (L : Set A) := Finset.coe_image
  have hMo : IsOpen (Ideal.span (M : Set D) : Set D) := by
    rw [hM, ← Ideal.map_span]
    exact h.isOpen_map hT
  let S := Localization.Away t
  let R := Localization.Away (e t)
  let hden := P.hasDenominatorPower_of_isOpen_span L t S hT
  let hD := Q.hasDenominatorPower_of_isOpen_span M (e t) R hMo
  let _ := P.locUniformSpace L t S hden
  have _ := P.isUniformAddGroup_locUniformSpace L t S hden
  have _ := P.isTopologicalRing_locUniformSpace L t S hden
  have _ := P.isHuberRing_locUniformSpace L t S hden
  let _ := Q.locUniformSpace M (e t) R hD
  have _ := Q.isUniformAddGroup_locUniformSpace M (e t) R hD
  have _ := Q.isTopologicalRing_locUniformSpace M (e t) R hD
  have _ := Q.isHuberRing_locUniformSpace M (e t) R hD
  have hRu := hQ M (e t) hMo
  rw [Q.completionLocObj_obj] at hRu
  have : IsUniform R := isUniform_completion_iff.mp hRu
  have hsc : Continuous (algebraMap A S) := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.continuous_algebraMap_locTopology L t S hden
  have hd : IsAdicHom (algebraMap D R) := by
    apply IsAdicHom.of_continuous_isOpen_map
    · rw [Q.locUniformSpace_toTopologicalSpace]
      exact Q.continuous_algebraMap_locTopology M (e t) R hD
    · intro I hI
      rw [Q.locUniformSpace_toTopologicalSpace]
      exact Q.isOpen_map_algebraMap_locTopology M (e t) R hD hI
  have hs' : IsUnit (((algebraMap D R).comp e) t) :=
    IsLocalization.Away.algebraMap_isUnit (e t)
  let j : S →+* R := IsLocalization.Away.lift t hs'
  have hj : ∀ a : A, j (algebraMap A S a) = algebraMap D R (e a) :=
    IsLocalization.Away.lift_eq t hs'
  have hjc : Continuous j := by
    rw [P.locUniformSpace_toTopologicalSpace]
    refine P.continuous_of_continuous_algebraMap_of_isPowerBounded L t S hden j ?_ ?_
    · exact (hd.continuous.comp h.continuous).congr (fun a ↦ (hj a).symm)
    · intro f hf
      rw [Summand.map_divBy e t j hj]
      exact Q.isPowerBounded_divBy_locUniformSpace M _ R hD (by rw [hM]; exact ⟨f, hf, rfl⟩)
  have ja : IsAdicHom j :=
    IsAdicHom.of_comp (show IsAdicHom (j.comp (algebraMap A S)) from by
      rw [show j.comp (algebraMap A S) = (algebraMap D R).comp e from RingHom.ext hj]
      exact hd.comp h) hsc hjc
  obtain ⟨l, lc, ll⟩ := Summand.exists_localized e r hl t j hj
  have hlc : Continuous l := by
    rw [P.locUniformSpace_toTopologicalSpace, Q.locUniformSpace_toTopologicalSpace]
    exact AdicSummand.continuous_localized e r t j hj l lc ll P Q L M hM hr hden hD
  have h1' : l 1 = 1 := by simpa [h1] using lc 1
  have hf : l ∘ j = id := funext fun x ↦ by simpa [h1'] using ll x 1
  rw [P.completionLocObj_obj]
  exact isUniform_completion_iff.mpr (uniform_of_adic_inducing j ja
    (IsInducing.of_comp hjc hlc (by rw [hf]; exact IsInducing.id)))

/-- Every finite algebra in the module topology over a Huber ring
has an adic structure map. -/
theorem adic_of_module_finite [Algebra A D] [Module.Finite A D]
    [IsModuleTopology A D] : IsAdicHom (algebraMap A D) := by
  apply IsAdicHom.of_continuous_isOpen_map (continuous_algebraMap A D)
  intro I hI
  have h := IsModuleTopology.isOpen_smul_top (M := D) hI
  rw [Ideal.smul_top_eq_map] at h
  exact h

/-- Projectivity and faithful flatness supply the retraction. -/
theorem huber_projective_descent [Algebra A D] [Module.Finite A D] [Module.Projective A D]
    [Module.FaithfullyFlat A D] [IsModuleTopology A D]
    (P : PairOfDefinition A) (Q : PairOfDefinition D) (hQ : UniformCharts Q) :
    UniformCharts P := by
  obtain ⟨r, hr⟩ := linear_splitting A D
  exact stablyUniform_of_adic_splitting (algebraMap A D) adic_of_module_finite
    r.toAddMonoidHom hr (fun a b ↦ by rw [← Algebra.smul_def]; exact r.map_smul a b)
    (IsModuleTopology.continuous_of_linearMap r) P Q hQ

open LocalPerfectoid.IntegralChoice

/-- Faithfully flat descent of stable uniformity for finite étale
morphisms of arbitrary Huber pairs. No completeness, separatedness,
analyticity or Tate hypothesis is used. -/
theorem problem9_huber_descent {S : Pair A} {T : Pair D} {φ : S.Hom T}
    (hφ : φ.IsFiniteEtale)
    (hff : letI := φ.toRingHom.toAlgebra; Module.FaithfullyFlat A D)
    (P : PairOfDefinition A) (Q : PairOfDefinition D)
    (h : RationalSectionsUniform Q T.plus) : RationalSectionsUniform P S.plus := by
  let := φ.toRingHom.toAlgebra
  have : Module.Finite A D := hφ.finite
  have : Algebra.Etale A D := hφ.etale
  have : IsModuleTopology A D := hφ.isModuleTopology
  have : Module.FaithfullyFlat A D := hff
  have : Module.FinitePresentation A D :=
    Module.FinitePresentation.of_finite_of_finitePresentation A D
  have : Module.Projective A D := Module.Flat.projective_of_finitePresentation
  exact (uniform_iff P S.isRingOfIntegralElements).mpr
    (huber_projective_descent P Q ((uniform_iff Q T.isRingOfIntegralElements).mp h))

end ScottishNine
end
