module
public import LocalPerfectoid.Questions.Q20.ManyImages
public import LocalPerfectoid.Questions.Q20.SolvableCover
public import LocalPerfectoid.Questions.Q20.SwanEquation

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

omit [Algebra.IsIntegral A B] [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] in
include hs in
lemma from_subintegral {R S : Type} [CommRing R] [CommRing S]
    [Algebra A R] [Algebra A S] [Algebra R S] [IsScalarTower A R S]
    [Algebra.IsIntegral A S]
    (hj : Subintegral (algebraMap R S))
    (b : B) (e : R →ₐ[A] B) (x : R) (hx : e x = b)
    (hc : PerfectoidCompletion S w p hw) : FromCompletion w hw p b := by
  let j := IsScalarTower.toAlgHom A R S
  obtain ⟨g, hg⟩ := Subintegral.algebra_lift (e := j) hj hs e
  exact ⟨S, _, _, _, g, hc, j x, (hg x).trans hx⟩

omit [Algebra.IsIntegral A B] in
include hs in
theorem from_equation {F : A[X]} (hF : F.Monic) (b : B) (hb : aeval b F = 0)
    {P : Type} [CommRing P] [UniformSpace P] [IsUniformAddGroup P] [IsTopologicalRing P]
    [IsTateRing P] [CompleteSpace P] [T2Space P] [IsPerfectoidTateRing p P]
    [Algebra A P] (G : Type) [Group G] [Fintype G] [MulSemiringAction G P]
    [ContinuousConstSMul G P] [SMulCommClass G A P] [Algebra.IsInvariant A P G]
    (he : IsEmbedding (algebraMap A P)) {n : ℕ} (x : Fin n → P)
    (hx : F.map (algebraMap A P) = ∏ i, (X - C (x i))) :
    FromCompletion w hw p b := by
  let R := AdjoinRoot F
  let S := SwanObject.ring R
  let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Module.Finite A R := hF.finite_adjoinRoot
  have : Algebra.IsIntegral A S := Algebra.IsIntegral.trans R
  let e : R →ₐ[A] B := AdjoinRoot.liftAlgHom F (Algebra.ofId A B) b hb
  apply from_subintegral w hw hs (R := R) (S := ↥S) (SwanObject.subintegral R) b e
    (AdjoinRoot.root F)
    (AdjoinRoot.liftAlgHom_root _ _ _ _)
  exact Ordered.perfectoid_quotient (B := ↥S) (S := ↥S) G he (SwanObject.swan R)
    (u := IsScalarTower.toAlgHom A R S) (SwanObject.subintegral R).swanMap (AlgHom.id A S)
    (fun y ↦ ⟨y, rfl⟩) x hx w hw

include hs in
theorem solvable_generators (hu : IsUnit (p : A)) (X : Set B)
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
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, _, _, _, hj, ⟨ρ⟩⟩ := Solvable.target G hu hi
  have ht := Ordered.map_factor ρ.toRingHom hx
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A R) = algebraMap A P from
    RingHom.ext ρ.commutes] at ht
  exact from_equation w hw hs hF b he G hj (fun i ↦ ρ (x i)) ht

variable {D : Type} [CommRing D] [Algebra A D]

include hs in
theorem solvable_subintegral (hu : IsUnit (p : A)) (j : D →ₐ[A] B)
    (hj : Subintegral j.toRingHom) (X : Set D) (hgen : Algebra.adjoin A X = ⊤)
    (hX : ∀ b ∈ X, Solvable.Split (A := A) (j b)) :
    PerfectoidCompletion B w p hw := by
  apply solvable_generators w hw hs hu (j '' X)
  · rintro _ ⟨b, hb, rfl⟩
    exact hX b hb
  rw [Algebra.adjoin_image, hgen, Algebra.map_top]
  intro q hq b
  exact hj.scalar_map (RingHom.id B) j.rangeRestrict.toRingHom (fun _ ↦ rfl) b q

end ScottishTwenty.Image
end
