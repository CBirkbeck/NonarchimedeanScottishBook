module
public import LocalPerfectoid.Questions.Q20.Specialize

/-! # Testing generators over different coefficient rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))

/-- Each element can come from an integral algebra over a different Tate
ring. We only need continuity of the scalar maps, with no comparison of
the choices of pseudo-uniformizer. -/
def Specialized (A : Type) [CommRing A] [UniformSpace A] [Algebra A B] (p : ℕ) [Fact p.Prime]
    (x : B) : Prop :=
  ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsTopologicalRing R)
    (_ : IsTateRing R) (v : powerBoundedSubring R) (hv : IsPseudoUniformizer (v : R))
    (C : Type) (_ : CommRing C) (_ : Algebra R C) (_ : Algebra.IsIntegral R C)
    (f : R →+* A) (g : C →+* B), Continuous f ∧
    (∀ r, g (algebraMap R C r) = algebraMap A B (f r)) ∧
    PerfectoidCompletion C v p hv ∧ ∃ y, g y = x

theorem generated_specialized (X : Set B) (hX : ∀ x ∈ X, Specialized A p x)
    (hf : ∀ (q : Ideal (Algebra.adjoin A X)) [q.IsPrime] (x : B), Descent.ScalarFibre q x) :
    PerfectoidCompletion B w p hw := by
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have HB := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis HB
  have hun : IsUniform B := Solvable.uniform HB
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let i : B →+* Completion B := Completion.coeRingHom
  let f := i.comp (algebraMap A B)
  have hc : Continuous f := (Completion.continuous_coe B).comp (continuous_constants (hw := hw) HB)
  obtain ⟨P, _, _, _, _, _, _, _, _, g, hg, ha, hr⟩ := source p f hc
  let D := g.range.topologicalClosure
  have hA (a : A) : i (algebraMap A B a) ∈ D := Subring.le_topologicalClosure _ (ha a)
  have hR (r : system p (Completion B)) : r.val 0 ∈ D :=
    Subring.le_topologicalClosure _ (hr r)
  have h (x : B) (hx : x ∈ Algebra.adjoin A X) : i x ∈ D := by
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨R, _, _, _, _, v, hv, C, _, _, _, t, φ, ht, he, hφ, y, rfl⟩ := hX x hx
      exact hit_over (hw := hw) ht φ he HB D g.range.isClosed_topologicalClosure hA hR hφ y
    | algebraMap a => exact hA a
    | add x y _ _ hx hy => rw [map_add]; exact D.add_mem hx hy
    | mul x y _ _ hx hy => rw [map_mul]; exact D.mul_mem hx hy
  let E := Algebra.adjoin A X
  have : Algebra.IsIntegral E B := Algebra.IsIntegral.tower_top A
  have hj : Subintegral (algebraMap E B) :=
    ⟨fun _ ↦ Algebra.IsIntegral.isIntegral _, fun x he ↦
      show IsNilpotent x from ⟨1, by rw [pow_one]; exact Subtype.ext he⟩, hf⟩
  exact ⟨hun, dense p g hg (dense_subintegral p g hg hj i Completion.denseRange_coe
    fun x ↦ h x.val x.property)⟩

open Polynomial

omit [IsUniformAddGroup A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsTopologicalRing A] [IsPerfectoidTateRing p A] [Algebra.IsIntegral A B] in
theorem Specialized.root {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] (f : R →+* A) (hf : Continuous f) (v : powerBoundedSubring R)
    (hv : IsPseudoUniformizer (v : R)) (F : R[X]) (hF : F.Monic)
    (h : let : Module.Finite R (AdjoinRoot F) := hF.finite_adjoinRoot
         SwanObject.Statement p v hv (AdjoinRoot F))
    (hs : SwanSeminormal B) (x : B) (hx : aeval x (F.map f) = 0) :
    Specialized A p x := by
  let D := AdjoinRoot F
  have : Module.Finite R D := hF.finite_adjoinRoot
  let S := SwanObject.ring D
  let : Algebra R S := ((algebraMap D S).comp (algebraMap R D)).toAlgebra
  let : IsScalarTower R D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : Algebra.IsIntegral R S := Algebra.IsIntegral.trans D
  rw [aeval_def, eval₂_map] at hx
  let e := AdjoinRoot.lift ((algebraMap A B).comp f) x hx
  obtain ⟨g, hg, _⟩ := SwanObject.universal D hs e
  refine ⟨R, _, _, _, _, v, hv, ↥S, inferInstance, inferInstance, inferInstance, f, g, hf,
    fun r ↦ ?_, h, algebraMap D S (AdjoinRoot.root F), ?_⟩
  · exact (DFunLike.congr_fun hg (algebraMap R D r)).trans (AdjoinRoot.lift_of hx)
  exact (DFunLike.congr_fun hg _).trans (AdjoinRoot.lift_root hx)

end ScottishTwenty.Image
end
