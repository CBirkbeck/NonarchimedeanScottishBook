module
public import LocalPerfectoid.Questions.Q20.DenomPurity
public import LocalPerfectoid.Questions.Q20.IntegralMaps
public import LocalPerfectoid.Questions.Q20.TensorFrob
public import TauCeti.RingTheory.Perfectoid.Pair

/-! # The two maps to the localized tensor product of lattices -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti TauCeti.Huber TauCeti.Perfectoid Function TensorProduct Shell.OpenTensor
open scoped nonZeroDivisors

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 200000

variable {R T C : Type} [CommRing R] [CommRing T] [CommRing C] [Algebra R T] [Algebra R C]
  {A S B : Type} [CommRing A] [CommRing S] [CommRing B] [Algebra A S] [Algebra A B]
  [Algebra R A] [Algebra C S] [Algebra T (S ⊗[A] B)]
  [TopologicalSpace S] [IsTopologicalRing S]
  [TopologicalSpace (S ⊗[A] B)] [IsTopologicalRing (S ⊗[A] B)]
  [IsTateRing (S ⊗[A] B)] [IsModuleTopology S (S ⊗[A] B)]
  {π : R} [IsLocalization.Away π A]
  [IsLocalization.Away (algebraMap R T π) (S ⊗[A] B)] [IsLocalization.Away (algebraMap R C π) S]

local notation "E" => S ⊗[A] B
local notation "L" => T ⊗[R] C
local notation "ι" => incl A B S
local notation "k" => algebraMap R T
local notation "q" => algebraMap R L

/-- Descent of an approximate root from S ⊗ B, with no ordinary
flatness of either C/R or S/A. Here T will be the power-bounded
subring of S ⊗ B. -/
theorem compare_lattices
    (hT : ∀ r : R, algebraMap T E (k r) = ι (algebraMap A B (algebraMap R A r)))
    (hS : ∀ r : R, algebraMap C S (algebraMap R C r) = algebraMap A S (algebraMap R A r))
    (ho : IsOpen ((algebraMap T E).range : Set E))
    (hs : IsOpen ((algebraMap C S).range : Set S))
    (hb : ∀ y : T, IsPowerBounded (algebraMap T E y))
    (hrT : k π ∈ T⁰) (hrC : algebraMap R C π ∈ C⁰)
    (hf : FlatAt π C) {p : ℕ} [hp : Fact p.Prime] (hd : π ^ p ∣ (p:R))
    (hC : algebraMap R C π ^ p ∣ (p:C)) (hφ : Bijective (frobeniusModPow p hC))
    [IsIntegralPerfectoid p R] [IsIntegralPerfectoid p T]
    [IsAdicComplete (Ideal.span {π}) R] [IsAdicComplete (Ideal.span {k π}) T] (t : R) (ht : t^p = π)
    (y z : T) (x : B)
    (h : algebraMap T E y ^ p - ι x = algebraMap T E (k π)^p * algebraMap T E z) :
    ∃ (a : B) (w : T), algebraMap T E y = ι a + algebraMap T E (k t * w) := by
  let X := Localization.Away (q π)
  let : UniformSpace X := awayUniformSpace (q π) X
  let : IsUniformAddGroup X := isUniformAddGroup_awayUniformSpace (π := q π)
  let : IsTopologicalRing X := isTopologicalRing_awayTopology (π := q π)
  have hX := hasBasis_nhds_zero_awayTopology (π := q π) (A := X)
  let j := algebraMap L X
  let i := (Algebra.TensorProduct.includeLeft : T →ₐ[R] L)
  let r := (Algebra.TensorProduct.includeRight : C →ₐ[R] L)
  obtain ⟨j₁,hj₁,h₁⟩ := continuous_extension (π := k π) hX ho i.toRingHom (i.commutes π)
  obtain ⟨σ,hσ,hσ'⟩ := continuous_extension (π := algebraMap R C π) hX hs r.toRingHom (r.commutes π)
  have h₀ : (j₁.comp (ι)).comp (algebraMap A B) = σ.comp (algebraMap A S) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers π)
    ext a
    simp only [RingHom.comp_apply]
    rw [←hT,←hS,h₁,hσ']
    exact congrArg j ((i.commutes a).trans (r.commutes a).symm)
  obtain ⟨j₂,⟨hj₂,h₂,h₃⟩,_⟩ := Shell.tensor_lift (j₁.comp (ι)) σ hσ h₀
  have he (a : B) : j₂ (ι a) = j₁ (ι a) := DFunLike.congr_fun h₂ a
  have he' (c : C) : j₂ (algebraMap S E (algebraMap C S c)) = j ((1:T) ⊗ₜ[R] c) :=
    (DFunLike.congr_fun h₃ _).trans (hσ' c)
  have hr := tensor_regular hf hrC hrT
  apply from_tensor hT h₁ he' he hf hr (IsLocalization.Away.algebraMap_isUnit π) t
    (ht ▸ dvd_pow_self t hp.out.ne_zero) y
  have hdT : k π ^ p ∣ (p:T) := by simpa only [map_pow,map_natCast] using map_dvd (k) hd
  have hdL : q π ^ p ∣ (p:L) := by simpa only [map_pow,map_natCast] using map_dvd (q) hd
  have hφL := tensor_frob hd hdT hC hdL
    (IsIntegralPerfectoid.frobeniusModPow_bijective hd)
    (IsIntegralPerfectoid.frobeniusModPow_bijective hdT) hφ
  have he₁ : j₁ (algebraMap T E (k π)) = j (q π) :=
    (h₁ _).trans (congrArg j (i.commutes π))
  have he₂ : j₂ (algebraMap T E (k π)) = j (q π) := by
    rw [hT,he,←hT,he₁]
  have h₄ := congrArg j₁ h
  have h₅ := congrArg j₂ h
  simp only [map_mul,map_pow,map_sub,he₁,he₂,he] at h₄ h₅
  apply close hr hdL hφL.1 (q t) (by rw [←map_pow,ht])
    (pb_to_closure hX ((hb y).map_of_isTateRing hj₁.continuousAt))
    (pb_to_closure hX ((hb y).map_of_isTateRing hj₂.continuousAt))
    (sub_mem (pb_to_closure hX ((hb z).map_of_isTateRing hj₁.continuousAt))
      (pb_to_closure hX ((hb z).map_of_isTateRing hj₂.continuousAt)))
  rw [mul_sub,←h₄,←h₅,sub_sub_sub_cancel_right]

end ScottishTwenty.Purity
end
