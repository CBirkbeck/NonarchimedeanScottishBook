module
public import LocalPerfectoid.Questions.Q20.RadicalSwan
public import LocalPerfectoid.Questions.Q20.UnramifiedPresentation
public import LocalPerfectoid.Questions.Q20.SwanGlueIntegral

/-! # Reduced quotients of unramified finite algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

variable (p : ℕ) [Fact p.Prime]
  (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
  [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
  {B D : Type} [CommRing B] [CommRing D] [Algebra A B]
  [Module.Finite A B] [Algebra.FormallyUnramified A B]

include p A in
/-- All reduced quotients are Swan-seminormal, irrespective of the topology of the kernel. -/
theorem reduced_target_swan [IsReduced D] (f : B →+* D) (hf : Surjective f) :
    SwanSeminormal D := by
  let := moduleTopology A B
  have : IsModuleTopology A B := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalRing A B
  obtain ⟨P, _, _, _, _, _, _, _, _, g, hg⟩ := unramified_presentation p (A := A) (B := B)
  let h := f.comp g
  have hh : Surjective h := hf.comp hg.surjective
  have hk := (RingHom.ker_isRadical_iff_reduced_of_surjective hh).mpr (inferInstance : IsReduced D)
  exact Content.swan_of_equiv (RingHom.quotientKerEquivOfSurjective hh).symm
    (radical_swan p h.ker hk)

include p A in
theorem swan_of_reduced_unramified [IsReduced B] : SwanSeminormal B :=
  reduced_target_swan p A (RingHom.id B) Function.surjective_id

end ScottishTwenty.Ordinary
end
