module
public import LocalPerfectoid.Questions.Q20.IntegralSplit
public import LocalPerfectoid.Questions.Q20.SeparableModel
public import LocalPerfectoid.Questions.Q20.StatementSplitting

/-! # Tame critical loci without rational critical sections -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000



variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
local notation "S" => powerBoundedSubring A

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] in
private theorem change_equation {P Q : A[X]} (hP : P.Monic) (hQ : Q.Monic)
    (he : P = Q) (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot P) := hP.finite_adjoinRoot
    let _ : Module.Finite A (AdjoinRoot Q) := hQ.finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot P) →
      SwanObject.Statement p w hw (AdjoinRoot Q) := by
  subst Q
  exact id

/-- A derivative that is a unit times a small power of a monic separable
polynomial suffices. Neither the roots of that polynomial nor roots of
the critical values need to be supplied. -/
theorem of_power {F H : (S)[X]} {c : ↥(S)} (hF : F.Monic) (hH : H.Monic)
    (hs : H.Separable) (hc : IsUnit c) {n : ℕ} (hn : n < p)
    (hd : F.derivative = C c * H^n)
    (w : S) (hw : IsPseudoUniformizer (w:A)) :
    let _ : Module.Finite A (AdjoinRoot (F.map (algebraMap (S) A))) := (hF.map _).finite_adjoinRoot
    SwanObject.Statement p w hw (AdjoinRoot (F.map (algebraMap (S) A))) := by
  let P := H.map (algebraMap (S) A)
  have hP : P.Monic := hH.map _
  have : Module.Finite A (AdjoinRoot P) := hP.finite_adjoinRoot
  let G := Equiv.Perm (Fin P.natDegree)
  obtain ⟨R,_,_,_,_,_,_,_,_,_,act,cont,sm,inv,he,x,hx⟩ :=
    (SwanObject.of_separable p hH hs w hw).splitting hP
  let T := powerBoundedSubring R
  let φ := ((algebraMap A R).comp (S).subtype).codRestrict T fun b ↦
    mem_powerBoundedSubring.mpr <| IsPowerBounded.map_of_isPseudoUniformizer
      hw he.continuous.continuousAt (mem_powerBoundedSubring.mp b.property)
  obtain ⟨a,ha,hsp⟩ := split_integral hH hs φ x (by rw [Polynomial.map_map] at hx;exact hx)
  have hd' : (F.map φ).derivative = C (φ c) * ∏ i, (X-C (a i))^n := by
    rw [derivative_map,hd,Polynomial.map_mul,map_C,Polynomial.map_pow,hsp,Finset.prod_pow]
  have hr (k : ℕ) (hk : 0 < k) (hl : k ≤ n) : IsRegular (k:T) := by
    have : IsIntegralPerfectoid p T :=
      (isRingOfIntegralElements_powerBoundedSubring R).isIntegralPerfectoid
    exact (Tame.unit_order hk (hp.out.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hk (hl.trans_lt hn))).symm).isRegular
  obtain ⟨v,hv⟩ := exists_parameter R
  apply SwanObject.base_descent p G he w hw v hv _ (hF.map (algebraMap (S) A))
  apply change_equation p ((hF.map φ).map (algebraMap T R))
    ((hF.map (algebraMap (S) A)).map (algebraMap A R)) _ v hv
  · exact separated_of_regular p (n := fun _ ↦ n) (hF.map φ) ha (hc.map φ) hd' (fun _ ↦ hr) v hv
  · rw [Polynomial.map_map,Polynomial.map_map]
    rfl

end ScottishTwenty.Critical
end
