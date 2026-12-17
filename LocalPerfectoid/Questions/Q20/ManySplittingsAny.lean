module
public import LocalPerfectoid.Questions.Q20.TargetAny
public import LocalPerfectoid.Questions.Q20.ManySplittings

/-! # Families of generators with separate splitting covers -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Polynomial

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))
    (hs : SwanSeminormal B)

include hs in
theorem solvable_generators_any (X : Set B)
    (hX : ∀ b ∈ X, Solvable.Split (A := A) b)
    (hf : ∀ (q : Ideal (Algebra.adjoin A X)) [q.IsPrime] (x : B), Descent.ScalarFibre q x) :
    PerfectoidCompletion B w p hw := by
  apply generated w hw X _ hf
  intro b hb
  obtain ⟨G, _, _, _, R, _, _, _, _, _, n, x, F, hi, he, hx⟩ := hX b hb
  have hF : F.Monic := hi.monic_map_iff.mpr (by
    rw [hx]
    exact monic_prod_of_monic _ _ fun i _ ↦ monic_X_sub_C _)
  have := Algebra.IsInvariant.isIntegral A R G
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, hj, ⟨ρ⟩⟩ := Solvable.target_any (p := p) G hi
  have ht := Ordered.map_factor ρ.toRingHom hx
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A R) = algebraMap A P from
    RingHom.ext ρ.commutes] at ht
  exact from_equation w hw hs hF b he G hj (fun i ↦ ρ (x i)) ht

variable {D : Type} [CommRing D] [Algebra A D]

include hs in
theorem solvable_subintegral_any (j : D →ₐ[A] B)
    (hj : Subintegral j.toRingHom) (X : Set D) (hgen : Algebra.adjoin A X = ⊤)
    (hX : ∀ b ∈ X, Solvable.Split (A := A) (j b)) :
    PerfectoidCompletion B w p hw := by
  apply solvable_generators_any w hw hs (j '' X)
  · rintro _ ⟨b, hb, rfl⟩
    exact hX b hb
  rw [Algebra.adjoin_image, hgen, Algebra.map_top]
  intro q hq b
  exact hj.scalar_map (RingHom.id B) j.rangeRestrict.toRingHom (fun _ ↦ rfl) b q

end ScottishTwenty.Image
end
