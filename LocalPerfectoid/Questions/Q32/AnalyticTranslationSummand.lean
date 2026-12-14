module

public import LocalPerfectoid.Shared.FibreStableTop
public import LocalPerfectoid.Questions.Q32.AnalyticTranslationSemistable
import Mathlib.RingTheory.Localization.Algebra

/-!
# Stable uniformity descends to a continuous module summand

Given a continuous map of Tate rings A → B and a continuous A-linear
retraction, the retraction localizes. On a rational chart it controls
the inverse image of a ring of definition by a fixed power of a
pseudouniformizer. This gives stable uniformity of A whenever B is
stably uniform. The retraction need not preserve multiplication.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace

namespace Summand
variable {A D S R : Type*} [CommRing A] [CommRing D] [CommRing S] [CommRing R]
    [Algebra A S] [Algebra D R] (e : A →+* D)
    (r : D →+ A) (h1 : r 1 = 1) (hl : ∀ a b, r (e a * b) = a * r b)
    (s : A) [IsLocalization.Away s S] [IsLocalization.Away (e s) R]
    (j : S →+* R) (hj : ∀ a, j (algebraMap A S a) = algebraMap D R (e a))

include hl hj s in
theorem exists_localized : ∃ l : R →+ S,
    (∀ b, l (algebraMap D R b) = algebraMap A S (r b)) ∧
    (∀ x y, l (j x * y) = x * l y) := by
  let _ := e.toAlgebra
  let _ := Algebra.compHom R e
  have : IsScalarTower A D R := IsScalarTower.of_algebraMap_eq' rfl
  let _ := j.toAlgebra
  have : IsScalarTower A S R := IsScalarTower.of_algebraMap_eq fun a => (hj a).symm
  have : IsLocalization (Algebra.algebraMapSubmonoid D (Submonoid.powers s)) R := by
    change IsLocalization ((Submonoid.powers s).map e) R
    rw [Submonoid.map_powers]
    infer_instance
  let f : D →ₗ[A] A := { r with map_smul' := hl }
  let g := IsLocalizedModule.mapExtendScalars (Submonoid.powers s)
    (IsScalarTower.toAlgHom A D R).toLinearMap (Algebra.linearMap A S) S f
  refine ⟨g.toAddMonoidHom, ?_, ?_⟩
  · intro b
    exact IsLocalizedModule.map_apply (Submonoid.powers s)
      (IsScalarTower.toAlgHom A D R).toLinearMap (Algebra.linearMap A S) f b
  · intro x y
    exact g.map_smul x y

include hj in
theorem map_divBy (x : A) : j (divBy x s) = divBy (e x) (e s) := by
  apply (IsLocalization.Away.algebraMap_isUnit (S := R) (e s)).mul_right_cancel
  rw [divBy_mul_algebraMap, ← hj, ← map_mul, divBy_mul_algebraMap, hj]

variable [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace D] [IsTopologicalRing D]

omit [IsTopologicalRing A] [IsTopologicalRing D] in
include hl hj h1 in
theorem local_bound (he : Continuous e) (hr : Continuous r)
    (P : PairOfDefinition A) (Q : PairOfDefinition D)
    (T : Finset A) (M : Finset D) (hM : (M : Set D) = e '' (T : Set A))
    (w : A) (hw : IsPseudoUniformizer w) :
    ∃ n : ℕ, ∀ x : S, j x ∈ Q.locSubring M (e s) R →
      algebraMap A S w ^ n * x ∈ P.locSubring T s S := by
  obtain ⟨l,lc,ll⟩ := exists_localized e r hl s j hj
  have h1' : l 1 = 1 := by simpa [h1] using lc 1
  have hN : r ⁻¹' (P.ringOfDefinition : Set A) ∈ 𝓝 (0:D) :=
    hr.continuousAt.preimage_mem_nhds (by
      rw [map_zero]
      exact P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem)
  obtain ⟨n,hn⟩ := Q.isBounded_ringOfDefinition.exists_pow_mul_subset
    (hw.map he).isTopologicallyNilpotent hN
  let W := P.locSubring T s S
  let U := Set.range (fun f : (M : Set D) => (divBy (f : D) (e s) : R))
  have hu : Submonoid.closure U ≤ (W.map j).toSubmonoid := by
    refine Submonoid.closure_le.mpr ?_
    rintro _ ⟨⟨d,hd⟩,rfl⟩
    rw [hM] at hd
    obtain ⟨a,ha,rfl⟩ := hd
    exact ⟨divBy a s, P.divBy_mem_locSubring T s S ha, map_divBy e s j hj a⟩
  refine ⟨n, fun x hx => ?_⟩
  have hy : j x ∈ Submodule.span Q.ringOfDefinition (Submonoid.closure U : Set R) := by
    rw [← Algebra.adjoin_eq_span]
    rwa [Q.locSubring_eq_adjoin] at hx
  suffices ∀ b : Q.ringOfDefinition, algebraMap A S w ^ n *
      l (algebraMap D R b.val * j x) ∈ W by
    have heq : l (j x) = x := by simpa [h1'] using ll x 1
    simpa only [Subring.coe_one, map_one, one_mul, heq]
      using this 1
  clear hx
  generalize j x = y at hy ⊢
  induction hy using Submodule.span_induction with
  | zero => simp
  | add x y _ _ hx hy =>
    intro b
    rw [mul_add, map_add, mul_add]
    exact W.add_mem (hx b) (hy b)
  | smul a x _ hx =>
    intro b
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply Q.ringOfDefinition D R,
      Algebra.algebraMap_ofSubsemiring_apply, ← mul_assoc, ← map_mul]
    exact hx (b*a)
  | mem μ hμ =>
    intro b
    obtain ⟨a,ha,rfl⟩ := hu hμ
    rw [mul_comm _ (j a), ll, lc, mul_left_comm, ← map_pow, ← map_mul]
    apply W.mul_mem ha
    apply P.algebraMap_mem_locSubring
    rw [← hl, map_pow]
    exact hn (Set.mul_mem_mul rfl b.property)


include h1 hl in
/-- Stable uniformity descends along a continuous homomorphism with
a continuous linear splitting. -/
theorem stablyUniform [IsTateRing A] [IsTateRing D] [IsStablyUniform D]
    (he : Continuous e) (hr : Continuous r) : IsStablyUniform A where
  isUniform_rationalLocalization P L t hT := by
    classical
    obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
    have hL := IsTateRing.eq_top_of_isOpen hT
    let hden := P.hasDenominatorPower_of_isOpen_span L t (Localization.Away t) hT
    let M := L.image e
    have hM : (M : Set D) = e '' (L : Set A) := Finset.coe_image
    have hMo : IsOpen (Ideal.span (M : Set D) : Set D) := by
      rw [hM,← Ideal.map_span,hL,Ideal.map_top]
      exact isOpen_univ
    let S := Localization.Away t
    let R := Localization.Away (e t)
    let hD := Q.hasDenominatorPower_of_isOpen_span M (e t) R hMo
    let _ := P.locUniformSpace L t S hden
    have _ := P.isUniformAddGroup_locUniformSpace L t S hden
    have _ := P.isTopologicalRing_locUniformSpace L t S hden
    have _ := P.isHuberRing_locUniformSpace L t S hden
    let _ := Q.locUniformSpace M (e t) R hD
    have _ := Q.isUniformAddGroup_locUniformSpace M (e t) R hD
    have _ := Q.isTopologicalRing_locUniformSpace M (e t) R hD
    have _ := Q.isHuberRing_locUniformSpace M (e t) R hD
    have hRu : IsUniform (Completion R) := IsStablyUniform.isUniform_rationalLocalization Q M (e t) hMo
    have : IsUniform R := isUniform_completion_iff.mp hRu
    have hsc : Continuous (algebraMap A S) := by
      rw [P.locUniformSpace_toTopologicalSpace]
      exact P.continuous_algebraMap_locTopology L t S hden
    have : IsTateRing S := IsTateRing.of_continuous hsc
    have hs' : IsUnit (((algebraMap D R).comp e) t) :=
      IsLocalization.Away.algebraMap_isUnit (e t)
    let j : S →+* R := IsLocalization.Away.lift t hs'
    have hj : ∀ a : A, j (algebraMap A S a) = algebraMap D R (e a) :=
      IsLocalization.Away.lift_eq t hs'
    have hjc : Continuous j := by
      rw [P.locUniformSpace_toTopologicalSpace]
      refine P.continuous_of_continuous_algebraMap_of_isPowerBounded L t S hden j ?_ ?_
      · have hd : Continuous (algebraMap D R) := by
          rw [Q.locUniformSpace_toTopologicalSpace]
          exact Q.continuous_algebraMap_locTopology M (e t) R hD
        exact (hd.comp he).congr (fun a => (hj a).symm)
      · intro f hf
        rw [map_divBy e t j hj]
        exact Q.isPowerBounded_divBy_locUniformSpace M _ R hD (by rw [hM]; exact ⟨f,hf,rfl⟩)
    obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
    apply isUniform_completion_iff.mpr
    refine LocalPerfectoid.Fibres.uniform_transfer j hjc (P.locSubring L t S)
      (Q.locSubring M (e t) R) ?_ ?_ _ (hw.map hsc) ?_
    · rw [P.locUniformSpace_toTopologicalSpace]
      exact P.isBounded_locSubring L t S hden
    · rw [Q.locUniformSpace_toTopologicalSpace]
      exact Q.isOpen_locSubring M (e t) R hD
    · exact local_bound e r h1 hl t j hj he hr P Q L M hM w hw

end Summand
end LocalPerfectoid.ScottishBook
