module
public import LocalPerfectoid.Questions.Q20.QuadraticAction

/-! # Perfectoid completion for arbitrary two-generator finite algebras -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Descent

variable {A B D : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B] [CommRing D] [Algebra A D]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]


omit [Algebra.IsIntegral A B] in
set_option maxHeartbeats 1400000 in
/-- For a degree-two equation the single-root algebra is also a splitting
algebra. Lift its reflection directly to the Swan object. -/
theorem Image.from_quadratic (hs : SwanSeminormal B) (b : B)
    {F : A[X]} (hF : F.Monic) (hd : F.natDegree ≤ 2) (hb : aeval b F = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    Image.FromCompletion w hw p b := by
  rcases hd.eq_or_lt with hd | hd
  · let R := AdjoinRoot F
    let P := SwanObject.ring R
    have : Algebra.IsIntegral A R := AdjoinRoot.isIntegral_of_monic hF
    let : Algebra A P := ((algebraMap R P).comp (algebraMap A R)).toAlgebra
    have : IsScalarTower A R P := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Algebra.IsIntegral A P := Algebra.IsIntegral.trans R
    let j : R →ₐ[A] P := IsScalarTower.toAlgHom A R P
    have hj := SwanObject.subintegral R
    have hP : SwanSeminormal P := SwanObject.swan R
    obtain ⟨hi,v,hv,hfix⟩ := Quadratic.action hF hd (Laurent.perfectoid_swan (p := p))
      (perfect_residue p) hP j (SwanObject.subintegral R)
    let l := AdjoinRoot.liftAlgHom F (Algebra.ofId A B) b hb
    obtain ⟨g,hg⟩ := Subintegral.algebra_lift (C := R) (B := ↥P) (P := B) (A := A)
      (e := j) (by exact hj) hs (show R →ₐ[A] B from l)
    refine ⟨P,inferInstance,inferInstance,inferInstance,g,?_,j (AdjoinRoot.root F),
      (hg _).trans (AdjoinRoot.liftAlgHom_root _ _ _ _)⟩
    by_cases h : p = 2
    · subst p
      exact Involution.perfectoid_two hP hi v hfix hv w hw
    exact Tame.perfectoid_tame_any hP hi v hfix (show 0 < 2 by decide)
      ((Nat.coprime_primes Nat.prime_two hp.out).mpr (Ne.symm h)) hv w hw
  apply Image.from_quartic hs b hF (by omega) _ hb w hw
  have h : F.natDegree = 0 ∨ F.natDegree = 1 := by omega
  rcases h with e | e <;> simp [e]

/-- Allow arbitrary relations and different equations for each generator. -/
theorem perfectoid_quadratic_family (hs : SwanSeminormal B)
    (j : D →ₐ[A] B) (hj : Subintegral j.toRingHom)
    (U : Set D) (hgen : Algebra.adjoin A U = ⊤)
    (hX : ∀ b ∈ U, ∃ F : A[X], F.Monic ∧ F.natDegree ≤ 2 ∧ aeval b F = 0)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  apply Image.generated w hw (j '' U)
  · rintro _ ⟨b,hb,rfl⟩
    obtain ⟨F,hF,hd,he⟩ := hX b hb
    exact Image.from_quadratic hs (j b) hF hd (by rw [aeval_algHom_apply,he,map_zero]) w hw
  rw [Algebra.adjoin_image,hgen,Algebra.map_top]
  intro q hq b
  exact hj.scalar_map (RingHom.id B) j.rangeRestrict.toRingHom (fun _ ↦ rfl) b q

namespace SwanObject
variable (A D) [Module.Finite A D]
local notation "d" => Submodule.spanFinrank (⊤ : Submodule A D)

/-- Cayley–Hamilton for finite modules avoids any assumption of flatness. -/
theorem two_generators (hd : d ≤ 2)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    let S := ring D
    let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
    let : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    let : Algebra.IsIntegral A S := Algebra.IsIntegral.trans D
    PerfectoidCompletion S w p hw := by
  intro S alg tower intS
  apply perfectoid_quadratic_family (B := ↥S) (swan D) (IsScalarTower.toAlgHom A D S)
    (subintegral D) Set.univ (by simp) _ w hw
  intro x _
  obtain ⟨F,hF,hdeg,he⟩ :=
    LinearMap.exists_monic_and_natDegree_eq_and_aeval_eq_zero A (Algebra.lmul A D x)
  refine ⟨F,hF,hdeg.le.trans hd,?_⟩
  rw [aeval_algHom_apply] at he
  exact Algebra.lmul_injective (R := A) <| by simpa using he

end SwanObject

end ScottishTwenty
end
