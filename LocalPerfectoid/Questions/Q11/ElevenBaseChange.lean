module

public import LocalPerfectoid.Questions.Q11.ElevenLaurent
import TauCeti.RingTheory.Huber.OpenIdeal

@[expose] public section

/-!
# Problem 11. Scalar extension of polydiscs and Laurent charts

The coefficientwise extension maps satisfy the mapping property against
complete ultrametric normed commutative L-algebras. We first prove stability
under adjoining restricted variables, then under taking the quotient by
the extended ideal. We apply both steps to the coordinate rings of the charts.
-/

open TauCeti TauCeti.Huber TauCeti.MvPowerSeries

namespace ScottishEleven

universe u

/-- The universal mapping property of affinoid extension of scalars. -/
structure IsBaseChange (K L : Type u) [NontriviallyNormedField K] [NontriviallyNormedField L]
    [NormedAlgebra K L] {A B : Type u} [CommRing A] [CommRing B] [Algebra K A] [Algebra L B]
    [TopologicalSpace A] [TopologicalSpace B] (f : A →+* B) : Prop where
  continuous : Continuous f
  commutes : ∀ c : K, f (algebraMap K A c) = algebraMap L B (algebraMap K L c)
  universal : ∀ (T : Type u) [NormedCommRing T] [NormedAlgebra L T] [IsUltrametricDist T]
    [CompleteSpace T] (g : A →+* T), Continuous g →
    (∀ c : K, g (algebraMap K A c) = algebraMap L T (algebraMap K L c)) →
    ∃! h : B →+* T, Continuous h ∧
      (∀ c : L, h (algebraMap L B c) = algebraMap L T c) ∧ h.comp f = g

namespace IsBaseChange

variable {K L : Type u} [NontriviallyNormedField K] [NontriviallyNormedField L]
  [NormedAlgebra K L]

theorem ground : IsBaseChange K L (algebraMap K L) where
  continuous := continuous_algebraMap K L
  commutes c := rfl
  universal T _ _ _ _ g _ hg := by
    exact ⟨algebraMap L T, ⟨continuous_algebraMap L T, fun _ ↦ rfl,
      RingHom.ext fun c ↦ (hg c).symm⟩, fun h hh ↦ RingHom.ext hh.2.1⟩

section Restricted

variable {A B : Type u} [NormedCommRing A] [NormedCommRing B] [IsUltrametricDist A]
    [IsUltrametricDist B] [NormedAlgebra K A] [NormedAlgebra L B] {f : A →+* B}

local notation "Tate" n:arg U:arg =>
  _root_.MvPowerSeries.IsRestricted.subring (R := U) (fun _ : Fin n ↦ 1)

theorem restricted (hf : IsBaseChange K L f) (n : ℕ) :
    IsBaseChange K L (restrictedMapOfContinuous (σ := Fin n) hf.continuous) where
  continuous := continuous_restrictedMapOfContinuous hf.continuous
  commutes c := by
    rw [IsScalarTower.algebraMap_apply K A (Tate n A), IsScalarTower.algebraMap_apply L B
      (Tate n B), restrictedMapOfContinuous_algebraMap, hf.commutes]
  universal T _ _ _ _ g hg hk := by
    let iA := algebraMap A (Tate n A)
    let iB := algebraMap B (Tate n B)
    let α : Tate n A →+* Tate n B := restrictedMapOfContinuous hf.continuous
    have hiA : Continuous iA :=
      _root_.MvPowerSeries.isometry_algebraMap_isRestrictedSubring.continuous
    have hiB : Continuous iB :=
      _root_.MvPowerSeries.isometry_algebraMap_isRestrictedSubring.continuous
    have ha : Continuous α := continuous_restrictedMapOfContinuous hf.continuous
    have hac (a : A) : α (iA a) = iB (f a) :=
      restrictedMapOfContinuous_algebraMap _ _
    have hkg (c : K) :
        (g.comp iA) (algebraMap K A c) = algebraMap L T (algebraMap K L c) := by
      rw [← hk, IsScalarTower.algebraMap_apply K A (Tate n A)]
      rfl
    obtain ⟨b,⟨hb,hbc,hbf⟩,hub⟩ := hf.universal T (g.comp iA) (hg.comp hiA) hkg
    let := IsTateRing.of_normedAlgebra K (Tate n A)
    obtain ⟨h,⟨hh,hhc,hhx⟩,huh⟩ := existsUnique_continuous_ringHom_isRestricted_subring hb
      (fun i : Fin n ↦ (isPowerBounded_X (R := A) i).map_of_isTateRing
        (f := g) hg.continuousAt)
    refine ⟨h,⟨hh,?_,?_⟩,?_⟩
    · intro c
      rw [IsScalarTower.algebraMap_apply L B (Tate n B), hhc, hbc]
    · refine isRestricted_subring_ringHom_ext_of_continuous (hh.comp ha) hg ?_ ?_
      · intro a
        rw [RingHom.comp_apply, restrictedMapOfContinuous_algebraMap, hhc]
        exact DFunLike.congr_fun hbf a
      · intro i
        rw [RingHom.comp_apply, restrictedMapOfContinuous_X, hhx]
    · rintro h' ⟨hh',hh'c,hh'f⟩
      refine huh h' ⟨hh',?_,?_⟩
      · have e : h'.comp iB = b := by
          refine hub _ ⟨hh'.comp hiB,?_,?_⟩
          · intro c
            rw [← hh'c, IsScalarTower.algebraMap_apply L B (Tate n B)]
            rfl
          · apply RingHom.ext
            intro a
            change h' (iB (f a)) = g (iA a)
            rw [← hac]
            exact DFunLike.congr_fun hh'f _
        exact fun a ↦ DFunLike.congr_fun e a
      · intro i
        rw [← restrictedMapOfContinuous_X hf.continuous i]
        exact DFunLike.congr_fun hh'f _

end Restricted

section Quotient

variable {A B : Type u} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    [Algebra K A] [Algebra L B] {f : A →+* B}

theorem quotient (hf : IsBaseChange K L f) {I : Ideal A} {J : Ideal B} (hJ : I.map f = J) :
    IsBaseChange K L (Ideal.quotientMap J f (Ideal.map_le_iff_le_comap.mp hJ.le)) where
  continuous := continuous_coinduced_dom.mpr (continuous_quotient_mk'.comp hf.continuous)
  commutes c := by
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotientMap_mk, hf.commutes,
      Ideal.Quotient.mk_algebraMap]
  universal T _ _ _ _ g hg hk := by
    let q₁ := Ideal.Quotient.mk I
    let q₂ := Ideal.Quotient.mk J
    have hkg (c : K) :
        (g.comp q₁) (algebraMap K A c) = algebraMap L T (algebraMap K L c) := by
      rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap, hk]
    obtain ⟨b,⟨hb,hbc,hbf⟩,hub⟩ := hf.universal T (g.comp q₁)
      (hg.comp continuous_quotient_mk') hkg
    have hker : J ≤ RingHom.ker b := by
      rw [← hJ,Ideal.map_le_iff_le_comap]
      intro a ha
      change b (f a) = 0
      have h := DFunLike.congr_fun hbf a
      simpa only [RingHom.comp_apply, q₁, Ideal.Quotient.eq_zero_iff_mem.mpr ha,
        map_zero] using h
    let b' := Ideal.Quotient.lift J b (fun a ha ↦ hker ha)
    refine ⟨b',⟨continuous_coinduced_dom.mpr hb,?_,?_⟩,?_⟩
    · intro c
      rw [← Ideal.Quotient.mk_algebraMap]
      exact hbc c
    · exact Ideal.Quotient.ringHom_ext hbf
    · rintro h' ⟨hh',hh'c,hh'f⟩
      refine Ideal.Quotient.ringHom_ext (show h'.comp q₂ = b from ?_)
      refine hub _ ⟨hh'.comp continuous_quotient_mk',?_,?_⟩
      · intro c
        rw [RingHom.comp_apply, Ideal.Quotient.mk_algebraMap, hh'c]
      · exact RingHom.ext fun a ↦ DFunLike.congr_fun hh'f (q₁ a)

end Quotient
end IsBaseChange


namespace Chart

variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K]
  (L : Type u) [NontriviallyNormedField L] [IsUltrametricDist L] [NormedAlgebra K L]
  {d : ℕ}

/-- The coefficientwise map represents scalar extension of the ambient polydisc. -/
theorem baseChange_disc : IsBaseChange K L (coeffMap (K := K) (d := d) L) :=
  IsBaseChange.ground.restricted d

/-- The coefficientwise extension of the equations represents scalar extension
of the chart ring. The resulting map commutes with the two inclusions. This
also applies to the chart of the intersection of any two given charts. -/
theorem baseChange_chart (C : Chart K d) :
    ∃ Φ : C.Ring →+* (C.baseChange L).Ring, IsBaseChange K L Φ ∧
      ∀ a, Φ (C.inclusion a) = (C.baseChange L).inclusion (coeffMap L a) := by
  have h := (baseChange_disc (K := K) (d := d) L).restricted (C.r + C.s)
  have he :
      (laurentFractionIdeal C.f C.g).map
        (restrictedMapOfContinuous (baseChange_disc L).continuous) =
      laurentFractionIdeal (C.baseChange L).f (C.baseChange L).g := by
    simp only [laurentFractionIdeal_def, Ideal.map_sup, Ideal.map_span, ← Set.range_comp,
      Function.comp_def, map_sub, map_mul, map_one, restrictedMapOfContinuous_algebraMap,
      restrictedMapOfContinuous_X, baseChange]
  refine ⟨_,h.quotient he,?_⟩
  intro a
  change Ideal.quotientMap _ _ _ (algebraMap (Disc K d) C.Ring a) =
    algebraMap (Disc L d) (C.baseChange L).Ring (coeffMap L a)
  unfold baseChange
  rw [← Ideal.Quotient.mk_algebraMap, Ideal.quotientMap_mk,
    restrictedMapOfContinuous_algebraMap, Ideal.Quotient.mk_algebraMap]

end Chart
end ScottishEleven
