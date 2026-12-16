module
public import LocalPerfectoid.Questions.Q20.FixedBase

/-! # Recovering perfectoid completion via a larger equivariant algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

open Polynomial

/-- The completion assertion for invariant algebras where the group order is a unit. -/
def Solved (p : ℕ) [Fact p.Prime] (G : Type) [Group G] : Prop :=
  ∀ {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G],
    IsUnit (Nat.card G:A) → Injective (algebraMap A B) → SwanSeminormal B →
    ∀ (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)),
      PerfectoidCompletion B w p hw

variable {p : ℕ} [hp : Fact p.Prime] {A B D K : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [CommRing D] [Algebra A D] [CommRing K] [UniformSpace K] [IsUniformAddGroup K]
    [IsTopologicalRing K] [IsTateRing K] [CompleteSpace K] [T2Space K]
    [IsPerfectoidTateRing p K] [Algebra A K] [Algebra K D] [IsScalarTower A K D]
    {G : Type} [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    [MulSemiringAction G D] [SMulCommClass G A D] [Algebra.IsInvariant A D G]

theorem descent (G : Type) [Group G] [Fintype G]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    [MulSemiringAction G D] [SMulCommClass G A D] [Algebra.IsInvariant A D G]
    [Algebra.IsIntegral A D] (hu : IsUnit (Nat.card G:A))
    (hs : SwanSeminormal B) (hi : Injective (algebraMap A D)) (j : B →ₐ[A] D)
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))
    (hc : PerfectoidCompletion D w p hw) : PerfectoidCompletion B w p hw := by
  obtain ⟨P,_,_,_,_,_,_,_,_,_,_,_,_,_,he,⟨ρ⟩⟩ := cover_order G hu hi hw hc
  obtain ⟨v⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  apply Descent.perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨F,hF⟩ := (mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts A B G b.val)
  have hb : aeval b.val F = 0 := by
    rw [aeval_def, ← eval_map, hF, MulSemiringAction.eval_charpoly]
  let f := ρ.comp j
  apply Descent.scaled_of_splitting G he v b hs (fun g : G ↦ f (g • b.val)) F hb
  have h := congrArg (Polynomial.map f.toRingHom) hF
  rw [Polynomial.map_map, show f.toRingHom.comp (algebraMap A B) =
    algebraMap A P from RingHom.ext f.commutes, MulSemiringAction.charpoly_eq] at h
  simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 160000 in
theorem reduce_to_subgroup (H : Subgroup G) [Fintype H] [IsReduced D]
    [SMulCommClass H K D] [Algebra.IsInvariant K D H]
    (hu : IsUnit (Nat.card G:A)) (hs : SwanSeminormal B) (hk : IsEmbedding (algebraMap A K))
    (ht : ∀ x : powerBoundedSubring K, IsIntegral (powerBoundedSubring A) x.val)
    (hi : Injective (algebraMap K D)) (f : B →ₐ[A] D)
    (hH : Solved p H) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A)) :
    PerfectoidCompletion B w p hw := by
  have hu' : IsUnit (Nat.card H:K) := by
    rw [← map_natCast (algebraMap A K)];exact (unit_subgroup H hu).map _
  have := Algebra.IsInvariant.isIntegral A D G
  obtain ⟨E,_,_,_,_,_,j,hj,hE,he⟩ := enlarge (A := A) H (Laurent.perfectoid_swan (p := p)) hi
    (by rwa [← Nat.card_eq_fintype_card])
  let _ : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  have : IsScalarTower A K E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let i := j.restrictScalars A
  have hKE : Injective (algebraMap K E) :=
    fun a b h ↦ hi (hj (by rw [j.commutes,j.commutes,h]))
  have hAE : Injective (algebraMap A E) := hKE.comp hk.injective
  have : SMulCommClass G A E := comm_of_fix (fun g a ↦ by
    rw [← i.commutes]
    exact (he g _).trans (congrArg j (smul_algebraMap g a)))
  have : Algebra.IsInvariant A E G := by
    constructor
    intro z hz
    obtain ⟨k,hk⟩ := Algebra.IsInvariant.isInvariant (A := K) (G := H) z (fun h ↦ hz h.val)
    have ht (g : G) : g • algebraMap K D k = algebraMap K D k := by
      apply hj
      rw [← he,j.commutes,hk,hz]
    obtain ⟨a,ha⟩ := Algebra.IsInvariant.isInvariant (A := A) _ ht
    exact ⟨a,(i.commutes a).symm.trans ((congrArg j ha).trans ((j.commutes k).trans hk))⟩
  have := Algebra.IsInvariant.isIntegral A E G
  have := Algebra.IsInvariant.isIntegral K E H
  obtain ⟨v,hv⟩ := exists_parameter K
  have hE' : PerfectoidCompletion E v p hv := hH hu' hKE hE v hv
  exact descent G hu hs hAE (i.comp f) w hw (tower_any hk.continuous ht v hv hE' w hw)

end ScottishTwenty.Solvable
end
