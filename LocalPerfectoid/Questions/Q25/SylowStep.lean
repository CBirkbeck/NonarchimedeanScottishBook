module

public import LocalPerfectoid.Questions.Q25.PrimeTower

/-! # Kummer reduction for a complete ground field with algebraically closed constants -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

variable {C F : Type} [NontriviallyNormedField C] [IsAlgClosed C] [CharZero C]
    [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    [NormedAlgebra C F] {p : ℕ} [Fact p.Prime]

/-- Over a complete ground field with algebraically closed constants and
the same value group, it suffices to treat a unit in each prime-degree
Kummer extension over an intermediate field with an orthonormal basis. -/
theorem KummerStep.orthonormal (H : KummerStep F p)
    (hp : ‖(p : C)‖ < 1) (hs : ∀ x : F, ∃ c : C, ‖c‖ = ‖x‖) : Orthonormal F := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap C F).injective
  have hp' : ‖(p : F)‖ < 1 := by rw [← map_natCast (algebraMap C F), norm_algebraMap']; exact hp
  obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot C p
  have hζ' : ∃ x : F, IsPrimitiveRoot x p :=
    ⟨_, hζ.map_of_injective (algebraMap C F).injective⟩
  intro M _ _ _
  let _ := spectralNorm.nontriviallyNormedField F M
  let _ := spectralNorm.normedAlgebra F M
  let L := IntermediateField.normalClosure F M (AlgebraicClosure M)
  have : FiniteDimensional F L := inferInstance
  have : IsGalois F L := IsGalois.normalClosure F M _
  let _ := spectralNorm.nontriviallyNormedField F L
  let _ := spectralNorm.normedAlgebra F L
  let _ := spectralNorm.normedAlgebra' F M L
  have := ultra_extension F L
  have hs' (x : L) : ∃ a : F, ‖a‖ = ‖x‖ := by
    obtain ⟨a, ha⟩ := scalar_norm hs x
    exact ⟨_, (norm_algebraMap' F a).trans ha⟩
  obtain ⟨e, he, h⟩ := (H.of_finite_galois hp' hζ' hs').of_tower (E := M)
  refine ⟨e, he, fun a i ↦ ?_⟩
  simp only [Algebra.smul_def] at h
  exact h a i

end ScottishTwentyFive.Eventual.Stable
end
