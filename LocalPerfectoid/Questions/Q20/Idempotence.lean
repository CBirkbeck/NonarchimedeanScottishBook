module

public import LocalPerfectoid.Questions.Q20.ConductorGeneral
import TauCeti.RingTheory.Huber.DenseSubmodule

/-! # Idempotence of finitely generated radical ideals with dense square -/

@[expose] public section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber Filter Topology

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]

/-- A dense subideal of a closed finitely generated ideal is the whole
ideal, by the open mapping and matrix Nakayama theorem. -/
theorem dense_subideal_eq (I J : Ideal D) (hf : I.FG) (hc : IsClosed (I : Set D))
    (hle : J ≤ I) (hd : ∀ x ∈ I, x ∈ closure (J : Set D)) : J = I := by
  have : (uniformity D).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  have : CompleteSpace I := hc.completeSpace_coe
  have : Module.Finite D I := Module.Finite.of_fg hf
  let N : Submodule D I := Submodule.comap I.subtype J
  have he : Subtype.val '' (N : Set I) = (J : Set D) := by
    ext x
    exact ⟨fun ⟨⟨_, _⟩, hy, h⟩ ↦ h ▸ hy, fun hx ↦ ⟨⟨x, hle hx⟩, hx, rfl⟩⟩
  have hN : Dense (N : Set I) := fun x ↦ by
    rw [closure_subtype, he]
    exact hd _ x.property
  exact le_antisymm hle
    (Submodule.comap_subtype_eq_top.mp (eq_top_of_dense_of_module_finite N hN))

/-- In a complete Hausdorff Tate ring, a finitely generated radical
ideal contained in the closure of its square is idempotent. -/
theorem idempotent_of_dense_square (I : Ideal D) (hf : I.FG) (hr : I.IsRadical)
    (hd : ∀ x ∈ I, x ∈ closure (↑(I ^ 2) : Set D)) : I ^ 2 = I :=
  dense_subideal_eq I _ hf (closed_of_fg_radical I hf hr) (Ideal.pow_le_self (by decide)) hd

end ScottishTwenty.Ordinary
