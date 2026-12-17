module
public import LocalPerfectoid.Questions.Q20.Reverse

/-! # An exact precompletion criterion on any integral algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] {p : ℕ} [Fact p.Prime]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))

/-- Uniform completion can be tested on the integral closure without a
separatedness assumption on the algebra or a torsion restriction on p. -/
theorem completion_iff_roots (v : powerBoundedSubring A) (hv : IsPseudoUniformizer (v : A))
    (hd : v ^ p ∣ (p : powerBoundedSubring A)) :
    PerfectoidCompletion B w p hw ↔
      ∀ x : plus A B, ∃ y : plus A B, parameter B v ^ p ∣ x - y ^ p := by
  refine ⟨fun h ↦ Envelope.reflect_plus h (parameter B v ^ p) ?_ ?_,
    completion_of_surjective B w hw v hv hd⟩
  · rw [Subalgebra.coe_pow]
    exact (hv.isUnit.map (algebraMap A B)).pow p
  · simpa only [parameter, map_pow, map_natCast] using
      map_dvd (algebraMap (powerBoundedSubring A) (plus A B)) hd

end ScottishTwenty

namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] {p : ℕ} [Fact p.Prime]
    [IsPerfectoidTateRing p A] (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))

theorem completion_iff_mod_p (hu : IsUnit (p : A)) :
    PerfectoidCompletion B w p hw ↔ ∀ x : plus A B, ∃ y : plus A B, (p : plus A B) ∣ x - y ^ p := by
  constructor
  · intro h
    apply Envelope.reflect_plus h _ _ dvd_rfl
    change IsUnit ((plus A B).val (p : plus A B))
    rw [map_natCast, ← map_natCast (algebraMap A B)]
    exact hu.map _
  · intro h
    obtain ⟨v, hv, hd, _⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := A)
    apply completion_of_surjective B w hw v hv hd
    intro x
    obtain ⟨y, hy⟩ := h x
    refine ⟨y, dvd_trans ?_ hy⟩
    simpa only [parameter, map_pow, map_natCast] using
      map_dvd (algebraMap (powerBoundedSubring A) (plus A B)) hd

end ScottishTwenty
end
