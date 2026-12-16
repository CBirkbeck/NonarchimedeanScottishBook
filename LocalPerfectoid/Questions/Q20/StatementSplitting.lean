module
public import LocalPerfectoid.Questions.Q20.OrderedGeneration
public import LocalPerfectoid.Questions.Q20.FiniteQuestion
public import LocalPerfectoid.Questions.Q20.CompletedAny

/-! # From the single-root statement to a symmetric perfectoid splitting cover -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanObject
open Function Polynomial TauCeti TauCeti.Huber TauCeti.Perfectoid

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

open Topology Descent Ordered

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    {w : powerBoundedSubring A} {hw : IsPseudoUniformizer (w:A)}
    {P : A[X]} [Algebra.IsIntegral A (AdjoinRoot P)]

/-- The single-root statement suffices for an algebra generated up to
subintegrality by any number of roots of this same equation. -/
theorem Statement.from_roots (h : Statement p w hw (AdjoinRoot P))
    {D B : Type} [CommRing D] [Algebra A D] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    (j : D →ₐ[A] B) (hj : Subintegral j.toRingHom) (hs : SwanSeminormal B)
    (U : Set D) (hgen : Algebra.adjoin A U = ⊤) (hU : ∀ d ∈ U, aeval d P = 0) :
    PerfectoidCompletion B w p hw := by
  apply Image.generated w hw (j '' U)
  · rintro _ ⟨d,hd,rfl⟩
    have he : aeval (j d) P = 0 := by rw [aeval_algHom_apply,hU d hd,map_zero]
    let e := AdjoinRoot.liftAlgHom P (Algebra.ofId A B) (j d) he
    have hx : e (AdjoinRoot.root P) = j d := AdjoinRoot.liftAlgHom_root _ _ _ _
    exact hx ▸ h.hit hs e (AdjoinRoot.root P)
  rw [Algebra.adjoin_image,hgen,Algebra.map_top]
  intro q hq b
  exact hj.scalar_map (RingHom.id B) j.rangeRestrict.toRingHom (fun _ ↦ rfl) b q

/-- A perfectoid completion for the Swan object of the single-root algebra
produces a perfectoid splitting cover with symmetric group invariants equal
to the base, without a separability or invertibility assumption. -/
theorem Statement.splitting (h : Statement p w hw (AdjoinRoot P)) (hP : P.Monic) :
    let G := Equiv.Perm (Fin P.natDegree)
    ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (_ : IsPerfectoidTateRing p R) (_ : Algebra A R) (_ : MulSemiringAction G R)
      (_ : ContinuousConstSMul G R) (_ : SMulCommClass G A R) (_ : Algebra.IsInvariant A R G),
      IsEmbedding (algebraMap A R) ∧ ∃ x : Fin P.natDegree → R,
        P.map (algebraMap A R) = ∏ i : Fin P.natDegree, ((X : R[X]) - C (x i)) := by
  intro G
  have hA := Laurent.perfectoid_swan (A := A) (p := p)
  have := reduced_of_swan hA
  obtain ⟨D,_,_,_,y,u,hD,hy,hgen,ho,hm,_,ht⟩ := generated_orbit hP
  let S := ring D
  let : Algebra A S := ((algebraMap D S).comp (algebraMap A D)).toAlgebra
  have : IsScalarTower A D S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A S := Algebra.IsIntegral.trans D
  let j : D →ₐ[A] S := IsScalarTower.toAlgHom A D S
  have hS : SwanSeminormal S := swan D
  obtain ⟨hi,act,hc,hInv,_⟩ := lift_action (S := ↥S) hA (perfect_residue p) hS (j := j)
    (subintegral D) hD u ho hm ht
  have hperf : PerfectoidCompletion S w p hw := by
    apply h.from_roots (B := ↥S) j (subintegral D) hS (Set.range y) hgen
    rintro _ ⟨i,rfl⟩
    rw [aeval_def,← eval_map,hy,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  obtain ⟨R,cr,us,ag,tr,ta,co,sep,per,al,ac,sct,sm,inv,he,⟨ρ⟩⟩ := Solvable.cover_any G hi hw hperf
  let l := ρ.comp j
  have hρ := map_factor l.toRingHom hy
  rw [Polynomial.map_map,show l.toRingHom.comp (algebraMap A D) = algebraMap A R from
    RingHom.ext l.commutes] at hρ
  exact ⟨R,cr,us,ag,tr,ta,co,sep,per,al,ac,sct,sm,inv,he,fun i ↦ l (y i),hρ⟩

end ScottishTwenty.SwanObject
end
