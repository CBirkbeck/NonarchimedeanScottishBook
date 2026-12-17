module
public import LocalPerfectoid.Questions.Q11.Solve

/-! # Simultaneous bounded coordinate equations on a rational cover -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A]
    [NormedCommRing B] [IsUltrametricDist B] [NormedAlgebra K B] [CompleteSpace B]
    [IsNoetherianRing A] {m : ℕ} {π : K}
    {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}

def Equation (φ : A →ₐ[K] B) (β : Disc A m →ₐ[K] B) (π : K) (i : Fin m)
    {C : Type} [NormedCommRing C] [IsUltrametricDist C] [NormedAlgebra K C] [CompleteSpace C]
    (hC : IsAffinoidAlgebra K C) (ψ : A →ₐ[K] C) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (f : I → Disc A m) (g : I → A) (c : I → C),
    (∀ j, β (f j) = φ (g j)) ∧ (∀ j, g j = 0 ∨ g j = 1) ∧ (∀ j, IsPowerBounded (c j)) ∧
    ∀ d, IsPowerBounded (row (π⁻¹ • (coord C i -
      ∑ j, c j • change ψ (hC.continuous_algHom ψ) m (f j))) d)

theorem charts_one (hπ : π ≠ 0) (hA : IsAffinoidAlgebra K A) (h : IsAffinoidSubdomainMap φ U)
    (β : Disc A m →ₐ[K] B) (hb : Function.Surjective β)
    (he : ∀ a, β (algebraMap A _ a) = φ a) (i : Fin m) :
    ∃ (J : Type) (_ : Fintype J) (W : J → Set (MaximalSpectrum A)),
      (∀ j, IsRationalDomain K (W j)) ∧
      (∀ p : MaximalSpectrum B, ∃ j, h.isAffinoidAlgebra.maximalSpectrumComap φ p ∈ W j) ∧
      ∀ j (C : Type) [NormedCommRing C] [IsUltrametricDist C] [NormedAlgebra K C] [CompleteSpace C]
        (hC : IsAffinoidAlgebra K C) (ψ : A →ₐ[K] C),
        Set.range (hC.maximalSpectrumComap ψ) ⊆ W j → Equation φ β π i hC ψ := by
  classical
  obtain ⟨J, _, f, g, c, hf, hg, hc, hh⟩ := columns hA h β hb he i (norm_pos_iff.mpr hπ)
  obtain ⟨S, hs⟩ := truncate hπ (coord A i) f
  let hB := h.isAffinoidAlgebra
  let hφ := hB.continuous_algHom φ
  let d := fun a : ↥S ↦ row (coord A i) a
  refine ⟨↥S → J ⊕ ↥S, inferInstance, chart K (augmented f π S) d Sum.inr,
    fun w ↦ chart_rational _ _ _ w (aug_unit _ hπ _), ?_, ?_⟩
  · rw [← show change φ hφ m (coord A i) = coord B i from restrictedMapOfContinuous_X _ i] at hh
    exact aug_cover hπ hB φ hφ (coord A i) f c hc hh S
  intro w C _ _ _ _ hC ψ hw
  obtain ⟨v, hv, hv'⟩ := aug_solve hπ (coord A i) f S hs w hC ψ hw
  refine ⟨↥S, inferInstance, fun j ↦ pad f (w j), fun j ↦ pad g (w j), v, ?_, ?_, hv, ?_⟩
  · intro j
    dsimp only
    cases w j with
    | inl k => exact hf k
    | inr k => exact (map_zero β).trans (map_zero φ).symm
  · intro j
    dsimp only
    cases w j with
    | inl k => exact hg k
    | inr k => exact Or.inl rfl
  rw [show change ψ (hC.continuous_algHom ψ) m (coord A i) = coord C i from
    restrictedMapOfContinuous_X _ i] at hv'
  exact hv'

theorem charts (hπ : π ≠ 0) (hA : IsAffinoidAlgebra K A) (h : IsAffinoidSubdomainMap φ U)
    (β : Disc A m →ₐ[K] B) (hb : Function.Surjective β)
    (he : ∀ a, β (algebraMap A _ a) = φ a) :
    ∃ (J : Type) (_ : Fintype J) (W : J → Set (MaximalSpectrum A)),
      (∀ j, IsRationalDomain K (W j)) ∧
      (∀ p : MaximalSpectrum B, ∃ j, h.isAffinoidAlgebra.maximalSpectrumComap φ p ∈ W j) ∧
      ∀ j (C : Type) [NormedCommRing C] [IsUltrametricDist C] [NormedAlgebra K C] [CompleteSpace C]
        (hC : IsAffinoidAlgebra K C) (ψ : A →ₐ[K] C),
        Set.range (hC.maximalSpectrumComap ψ) ⊆ W j → ∀ i : Fin m, Equation φ β π i hC ψ := by
  classical
  choose J hJ W hW hpt hsol using charts_one hπ hA h β hb he
  refine ⟨∀ i, J i, inferInstance, fun j ↦ ⋂ i, W i (j i),
    fun j ↦ IsRationalDomain.iInter hA (fun i ↦ hW i (j i)), ?_, ?_⟩
  · intro p
    choose j hj using fun i ↦ hpt i p
    exact ⟨j, Set.mem_iInter.mpr hj⟩
  intro j C _ _ _ _ hC ψ hw i
  exact hsol i (j i) C hC ψ (hw.trans (Set.iInter_subset _ i))

end ScottishEleven.Refine
end
