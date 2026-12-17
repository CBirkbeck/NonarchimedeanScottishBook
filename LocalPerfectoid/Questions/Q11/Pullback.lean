module
public import LocalPerfectoid.Questions.Q11.Charts
public import TauCeti.RingTheory.Affinoid.Subdomain.Preimage
public import TauCeti.RingTheory.Affinoid.QuotientNorm

/-! # Closed immersions after rational restriction

On an ambient Cramer chart the coordinate equations give a small
perturbation of the identity on the relative disc whose restriction to
the subdomain factors through the base. Inverting this perturbation
lifts every coordinate and yields surjectivity on the pullback.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti TauCeti.Huber _root_.MvPowerSeries TauCeti.MvPowerSeries

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B C D : Type} [NormedCommRing A] [IsUltrametricDist A] [NormedAlgebra K A] [CompleteSpace A]
    [NormedCommRing B] [IsUltrametricDist B] [NormedAlgebra K B] [CompleteSpace B]
    [NormedCommRing C] [IsUltrametricDist C] [NormedAlgebra K C] [CompleteSpace C]
    [NormedCommRing D] [IsUltrametricDist D] [NormedAlgebra K D] [CompleteSpace D]
    [IsNoetherianRing A] {m : ℕ} {π : K}
    {φ : A →ₐ[K] B} {U : Set (MaximalSpectrum A)}
    {β : Disc A m →ₐ[K] B} {ψ : A →ₐ[K] C} {χ : B →ₐ[K] D} {θ : C →ₐ[K] D}
    {hC : IsAffinoidAlgebra K C}

omit [IsUltrametricDist B] [CompleteSpace B] [IsUltrametricDist D] [CompleteSpace D] in
theorem Equation.solve (hπ : π ≠ 0) {i : Fin m} (e : Equation φ β π i hC ψ)
    (hsq : χ.comp φ = θ.comp ψ)
    (γ : Disc C m →ₐ[K] D) (hg : ∀ a, γ (algebraMap C _ a) = θ a)
    (hchg : γ.comp (change ψ (hC.continuous_algHom ψ) m) = χ.comp β) :
    ∃ (r : Disc C m) (a : C), (∀ d, IsPowerBounded (row r d)) ∧ IsPowerBounded a ∧
      γ (coord C i - π • r) = θ a := by
  obtain ⟨J, _, f, g, c, hf, hg', hc, he⟩ := e
  let F := change ψ (hC.continuous_algHom ψ) m
  refine ⟨_, ∑ j, c j * ψ (g j), he, ?_, ?_⟩
  · refine pb_sum _ fun j ↦ (hc j).mul ?_
    rcases hg' j with h | h
    · rw [h, map_zero]; exact isPowerBounded_zero
    rw [h, map_one]; exact isPowerBounded_one
  rw [smul_inv_smul₀ hπ, sub_sub_cancel, map_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  change γ (c j • F (f j)) = _
  rw [Algebra.smul_def, map_mul, hg, ← AlgHom.comp_apply, hchg, AlgHom.comp_apply, hf,
    ← AlgHom.comp_apply, hsq, AlgHom.comp_apply, map_mul]

omit [IsUltrametricDist B] [CompleteSpace B] in
theorem lift_disc (hA : IsAffinoidAlgebra K A) (hC : IsAffinoidAlgebra K C)
    (hD : IsAffinoidAlgebra K D) (hπ : π ≠ 0) (hp : ‖π‖ < 1)
    (he : ∀ a, β (algebraMap A _ a) = φ a) (hsq : χ.comp φ = θ.comp ψ)
    (h : ∀ i, Equation φ β π i hC ψ) :
    ∃ η : Disc A m →ₐ[K] C, (∀ a, η (algebraMap A _ a) = ψ a) ∧ θ.comp η = χ.comp β := by
  have := (hA.isRestricted_subring (τ := Fin m)).isNoetherianRing
  have := (hC.isRestricted_subring (τ := Fin m)).isNoetherianRing
  let y := fun i : Fin m ↦ χ (β (coord A i))
  have hy (i) : IsPowerBounded (y i) :=
    hD.isPowerBounded_map (χ.comp β) (isPowerBounded_X i)
  let γ := hC.restrictedLift hD θ hy
  have hg (a : C) : γ (algebraMap C _ a) = θ a := hC.restrictedLift_algebraMap hD θ hy a
  have hx (i : Fin m) : γ (coord C i) = y i := hC.restrictedLift_X hD θ hy i
  have hchg : γ.comp (change ψ (hC.continuous_algHom ψ) m) = χ.comp β := by
    apply hA.algHom_ext_isRestricted_subring hD
    · intro a
      rw [AlgHom.comp_apply, AlgHom.comp_apply, he, ← AlgHom.comp_apply χ φ, hsq,
        AlgHom.comp_apply, ← hg]
      exact congrArg γ (restrictedMapOfContinuous_algebraMap _ _)
    intro i
    exact (congrArg γ (show change ψ (hC.continuous_algHom ψ) m (coord A i) = coord C i from
      restrictedMapOfContinuous_X _ i)).trans (hx i)
  choose r a hr ha hγ using fun i ↦ (h i).solve hπ hsq γ hg hchg
  obtain ⟨τ, ht, htX, hinv⟩ := contract hC hπ hp r hr
  let δ := hC.restrictedLift hC (AlgHom.id K C) ha
  have hδ : γ.comp τ = θ.comp δ := by
    apply hC.algHom_ext_isRestricted_subring hD
    · intro b
      rw [AlgHom.comp_apply, AlgHom.comp_apply, ht, hg]
      exact congrArg θ (hC.restrictedLift_algebraMap hC (AlgHom.id K C) ha b).symm
    intro i
    change γ (τ (coord C i)) = θ (δ (coord C i))
    rw [htX, hγ]
    exact congrArg θ (hC.restrictedLift_X hC (AlgHom.id K C) ha i).symm
  choose z hz hez using hinv
  have hz' (i) := hC.isPowerBounded_map δ (hz i)
  refine ⟨hA.restrictedLift hC ψ hz', hA.restrictedLift_algebraMap hC ψ hz', ?_⟩
  apply hA.algHom_ext_isRestricted_subring hD
  · intro b
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hA.restrictedLift_algebraMap, he]
    exact AlgHom.congr_fun hsq.symm b
  intro i
  rw [AlgHom.comp_apply, hA.restrictedLift_X, ← AlgHom.comp_apply, ← hδ, AlgHom.comp_apply, hez, hx]
  rfl

omit [IsUltrametricDist B] [CompleteSpace B] in
theorem surjective_chart (hA : IsAffinoidAlgebra K A) (h : IsAffinoidSubdomainMap φ U)
    (hC : IsAffinoidAlgebra K C) (hθ : IsAffinoidSubdomainMap θ (hC.maximalSpectrumComap ψ ⁻¹' U))
    (hπ : π ≠ 0) (hp : ‖π‖ < 1) (hb : Function.Surjective β)
    (he : ∀ a, β (algebraMap A _ a) = φ a) (hs : ∀ i, Equation φ β π i hC ψ) :
    Function.Surjective θ := by
  have hD := hθ.isAffinoidAlgebra
  have hr : Set.range (hD.maximalSpectrumComap (θ.comp ψ)) ⊆ U := by
    rw [IsAffinoidAlgebra.maximalSpectrumComap_comp hC hD, Set.range_comp]
    exact Set.image_subset_iff.mpr hθ.range_maximalSpectrumComap_subset
  obtain ⟨χ, hχ, _⟩ := h.existsUnique_algHom hD (θ.comp ψ) hr
  obtain ⟨η, hη, hη'⟩ := lift_disc hA hC hD hπ hp he hχ hs
  let I := RingHom.ker θ.toRingHom
  let q := Ideal.Quotient.mkₐ K I
  have hker : RingHom.ker β.toRingHom ≤ RingHom.ker (q.comp η).toRingHom := by
    intro f hf
    change q (η f) = 0
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change θ (η f) = 0
    have : β f = 0 := hf
    rw [← AlgHom.comp_apply, hη', AlgHom.comp_apply, this, map_zero]
  let ρ := AlgHom.liftOfSurjective β hb (q.comp η) hker
  have hρ : ρ.comp φ = q.comp ψ := by
    have hr : ρ.comp β = q.comp η := AlgHom.liftOfSurjective_comp _ _ _ _
    refine AlgHom.ext fun a ↦ ?_
    rw [AlgHom.comp_apply, ← he, ← AlgHom.comp_apply, hr, AlgHom.comp_apply, hη]
    rfl
  have hQ := hC.quotient I
  have hq : Set.range (hQ.maximalSpectrumComap q) ⊆ hC.maximalSpectrumComap ψ ⁻¹' U := by
    have hr := h.range_maximalSpectrumComap_comp_subset hQ ρ
    rwa [hρ, IsAffinoidAlgebra.maximalSpectrumComap_comp hC hQ, Set.range_comp,
      Set.image_subset_iff] at hr
  obtain ⟨τ, hτ, _⟩ := hθ.existsUnique_algHom hQ q hq
  let ι := Ideal.Quotient.liftₐ I θ (fun _ hz ↦ hz)
  have hid : ι.comp τ = AlgHom.id K D := by
    apply hθ.algHom_ext hD
    rw [AlgHom.comp_assoc, hτ, AlgHom.id_comp]
    rfl
  intro d
  obtain ⟨c, hc⟩ := Ideal.Quotient.mk_surjective (τ d)
  exact ⟨c, (congrArg ι hc).trans (AlgHom.congr_fun hid d)⟩

section Abstract

variable {R S : Type} [CommRing R] [CommRing S] [Algebra K R] [Algebra K S]
    {f : R →ₐ[K] S} {V : Set (MaximalSpectrum R)}

/-- Every affinoid subdomain is a closed immersion locally on a finite
family of rational domains of the ambient spectrum covering its image. -/
theorem local_surjective (hR : IsAffinoidAlgebra K R) (h : IsAffinoidSubdomainMap f V) :
    ∃ (J : Type) (_ : Fintype J) (W : J → Set (MaximalSpectrum R)),
      (∀ j, IsRationalDomain K (W j)) ∧ V ⊆ ⋃ j, W j ∧
      ∀ j (L M : Type) [CommRing L] [Algebra K L] [CommRing M] [Algebra K M]
        (hL : IsAffinoidAlgebra K L) (g : R →ₐ[K] L) (u : L →ₐ[K] M),
        Set.range (hL.maximalSpectrumComap g) ⊆ W j →
        IsAffinoidSubdomainMap u (hL.maximalSpectrumComap g ⁻¹' V) → Function.Surjective u := by
  let _ := hR.residueNormedCommRing
  let _ := hR.residueNormedAlgebra
  have := hR.isUltrametricDist_residueNormedCommRing
  have := hR.completeSpace_residueNormedCommRing
  have := hR.isNoetherianRing
  have hS := h.isAffinoidAlgebra
  let _ := hS.residueNormedCommRing
  let _ := hS.residueNormedAlgebra
  have := hS.isUltrametricDist_residueNormedCommRing
  have := hS.completeSpace_residueNormedCommRing
  obtain ⟨π, hπ, hp⟩ := NormedField.exists_norm_lt_one K
  obtain ⟨m, β, hb, he⟩ := hR.exists_surjective_algHom_isRestricted_subring hS f
  obtain ⟨J, _, W, hW, hcov, hgood⟩ := charts (norm_pos_iff.mp hπ) hR h β hb he
  refine ⟨J, inferInstance, W, hW, ?_, ?_⟩
  · rw [← h.range_maximalSpectrumComap hR]
    rintro _ ⟨p, rfl⟩
    exact Set.mem_iUnion.mpr (hcov p)
  intro j L M _ _ _ _ hL g u hw hu
  let _ := hL.residueNormedCommRing
  let _ := hL.residueNormedAlgebra
  have := hL.isUltrametricDist_residueNormedCommRing
  have := hL.completeSpace_residueNormedCommRing
  have hM := hu.isAffinoidAlgebra
  let _ := hM.residueNormedCommRing
  let _ := hM.residueNormedAlgebra
  have := hM.isUltrametricDist_residueNormedCommRing
  have := hM.completeSpace_residueNormedCommRing
  exact surjective_chart hR h hL hu (norm_pos_iff.mp hπ) hp hb he (hgood j L hL g hw)

end Abstract
end ScottishEleven.Refine
end
