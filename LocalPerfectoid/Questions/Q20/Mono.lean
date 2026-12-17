module
public import LocalPerfectoid.Questions.Q20.Scaled

/-! # Every Swan quotient of a monic equation split by a finite orbit cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Polynomial

variable {p : ℕ} [Fact p.Prime] {A B P ι : Type} [CommRing A] [CommRing B]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing P] [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
    [Algebra A P] (G : Type) [Group G] [Fintype G] [MulSemiringAction G P]
    [ContinuousConstSMul G P] [SMulCommClass G A P] [Algebra.IsInvariant A P G]
    (h : IsEmbedding (algebraMap A P)) [Fintype ι]

include G h in
/-- Perfectoid uniform completion for every Swan quotient of a single
equation that splits over a perfectoid finite-group cover. -/
theorem perfectoid_monogenic (hs : SwanSeminormal B)
    (b : B) (hg : Function.Surjective (aeval (R := A) b))
    (F : A[X]) (hb : aeval b F = 0) (x : ι → P)
    (hx : F.map (algebraMap A P) = ∏ i, (X - C (x i)))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  have := Algebra.IsInvariant.isIntegral A P G
  have := reduced_of_swan hs
  obtain ⟨R, _, _, _, _, hi, e, he, he'⟩ := evaluation b x F hb hx h.injective
  obtain ⟨v⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  apply perfectoid_of_scaled v _ w hw
  intro c
  obtain ⟨Q, hQ⟩ := hg c.val
  let r := (algebraMap P (ι → P)).comp (algebraMap A P)
  apply scaled_of_evaluation G h v c hs (Q.eval₂ r x) hi e he
  have hr : e.comp r = (algebraMap B R).comp (algebraMap A B) := RingHom.ext he
  rw [← hQ, aeval_def, hom_eval₂, hom_eval₂, hr, he']

include G h in
/-- The arbitrary integral case when the extension embeds into a finite
power of the cover. The image is allowed to be infinitely generated. -/
theorem perfectoid_subextension (hs : SwanSeminormal B)
    (j : B →ₐ[A] (ι → P)) (hj : Function.Injective j)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    PerfectoidCompletion B w p hw := by
  have := Algebra.IsInvariant.isIntegral A P G
  have hi : (algebraMap A (ι → P)).IsIntegral := RingHom.IsIntegral.trans
    (algebraMap A P) (algebraMap P (ι → P)) (fun _ ↦ Algebra.IsIntegral.isIntegral _)
      (IsIntegral.of_finite P)
  have := IsPerfectoidTateRing.isReduced p (R := P)
  let := j.toRingHom.toAlgebra
  have : Algebra.IsIntegral B (ι → P) := by
    constructor
    intro z
    have hz := hi z
    rw [show algebraMap A (ι → P) = j.toRingHom.comp (algebraMap A B) from
      RingHom.ext (fun a ↦ (j.commutes a).symm)] at hz
    exact hz.of_comp
  obtain ⟨v⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  apply perfectoid_of_scaled v _ w hw
  intro c
  exact scaled_of_evaluation G h v c hs (j c.val) (R := ι → P) hj
    (RingHom.id _) (fun a ↦ (j.commutes a).symm) rfl

end ScottishTwenty.Descent
end
