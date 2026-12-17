module
public import LocalPerfectoid.Questions.Q20.FreeCover
public import LocalPerfectoid.Questions.Q20.Idempotence
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.Projective

/-! # Splitting the presentation at a radical ideal with dense square -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open TauCeti TauCeti.Huber

variable {A D B : Type} [CommRing A] [CommRing D] [CommRing B] [Algebra A D] [Algebra A B]
    [Module.Projective A D]

/-- If the finitely generated kernel is idempotent, the target is
a direct summand over the base. -/
theorem projective_of_square (q : D →ₐ[A] B) (hq : Function.Surjective q)
    (hf : (RingHom.ker q.toRingHom).FG) (he : RingHom.ker q.toRingHom ^ 2 =
      RingHom.ker q.toRingHom) : Module.Projective A B := by
  let I := RingHom.ker q.toRingHom
  obtain ⟨e, he', hm⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul I I hf
    (by change I ≤ I * I; rw [← pow_two]; exact he.ge)
  let m : D →ₗ[A] D := LinearMap.mulLeft A (1 - e)
  have h : LinearMap.ker q.toLinearMap ≤ LinearMap.ker m := by
    intro x hx
    change (1 - e) * x = 0
    rw [sub_mul, one_mul]
    exact sub_eq_zero.mpr (hm x hx).symm
  let s := (q.toLinearMap.liftOfSurjective hq) ⟨m, h⟩
  refine Module.Projective.of_split s q.toLinearMap ?_
  ext b
  obtain ⟨d, rfl⟩ := hq b
  have hsd : s (q d) = m d := LinearMap.equivOfSurjective_apply hq h
  change q (s (q d)) = q d
  rw [hsd]
  change q ((1 - e) * d) = q d
  rw [map_mul, map_sub, map_one, show q e = 0 from he', sub_zero, one_mul]

/-- In a complete Hausdorff Tate presentation, density of the square
suffices because the reduced, finitely presented target makes the kernel
radical and finitely generated. -/
theorem projective_of_dense [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]
    [Module.Finite A D] [Module.FinitePresentation A B] [IsReduced B]
    (q : D →ₐ[A] B) (hq : Function.Surjective q)
    (hd : ∀ x ∈ RingHom.ker q.toRingHom, x ∈ closure (↑(RingHom.ker q.toRingHom ^ 2) : Set D)) :
    Module.Projective A B := by
  have hf := cover_kernel_fg q hq
  exact projective_of_square q hq hf (idempotent_of_dense_square _ hf
    ((RingHom.ker_isRadical_iff_reduced_of_surjective hq).mpr inferInstance) hd)

end ScottishTwenty.Ordinary
end
