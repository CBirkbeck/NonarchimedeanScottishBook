module
public import LocalPerfectoid.Questions.Q20.Subgroup

/-! # Extension step for finite group descent -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {p : ℕ} [hp : Fact p.Prime] {A B D G : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [CommRing D] [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D]
    [IsTateRing D] [CompleteSpace D] [T2Space D] [IsReduced D]
    [Algebra A D] [MulSemiringAction G D] [ContinuousConstSMul G D]
    [SMulCommClass G A D] [Algebra.IsInvariant A D G] (H : Subgroup G)
    {w : powerBoundedSubring A}
local notation "C" => FixedPoints.subalgebra A B H

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
theorem reduce_completed [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [Algebra.IsInvariant A B G] (hu : IsUnit (Nat.card G:A))
    (hi : Injective (algebraMap A B)) (hs : SwanSeminormal B)
    (hw : IsPseudoUniformizer (w:A))
    (hb : (𝓝 (0:B)).HasBasis (fun _ : ℕ ↦ True)
      fun n ↦ (awayNhd (parameter B w) B n : Set B))
    (f : B →ₐ[A] D) (hf : IsUniformInducing f) (hd : DenseRange f)
    (he : IsEmbedding (algebraMap A D))
    (heq : ∀ (g : G) (x : B), g • f x = f (g • x))
    (hc : PerfectoidCompletion (C) w p hw) (hH : Solved p H) :
    PerfectoidCompletion B w p hw := by
  let _ := Fintype.ofFinite H
  have hi' : Injective (algebraMap A (C)) := fun _ _ h ↦ hi (congrArg Subtype.val h)
  obtain ⟨K,_,_,_,_,_,_,_,_,_,i,k,hk,hid,hke,he'⟩ :=
    extend_base hw hb f hf (C).val Subtype.val_injective hi' hc
  let _ := k.toRingHom.toAlgebra
  have : IsScalarTower A K D := IsScalarTower.of_algebraMap_eq (fun a ↦ (k.commutes a).symm)
  have hfix (s : H) (x : K) : s • k x = k x := by
    refine hid.induction_on x (isClosed_eq
      ((continuous_const_smul s.val).comp hke.continuous) hke.continuous) ?_
    intro c
    change s.val • k (i c) = k (i c)
    rw [he',heq]
    exact congrArg f (c.property s)
  have : SMulCommClass H K D := comm_of_fix hfix
  have hcf (s : H) : Continuous (MulSemiringAction.toRingHom H D s) :=
    continuous_const_smul s.val
  have hu' : IsUnit (Nat.card H:K) := by
    rw [← map_natCast (algebraMap A K)];exact (unit_subgroup H hu).map _
  have : Algebra.IsInvariant K D H :=
    invariant_of_closed f.toRingHom hd hcf (fun g ↦ heq g.val)
      (by rwa [← Nat.card_eq_fintype_card]) hke.isClosed_range
      (fun x hx ↦ ⟨i ⟨x,hx⟩, he' _⟩)
  exact reduce_to_subgroup H hu hs hk (integral_intermediate G he (K := K) hke.isEmbedding)
    hke.injective f hH w hw

set_option maxHeartbeats 1400000 in
set_option synthInstance.maxHeartbeats 180000 in
/-- Perfectoid completion for invariants under a finite extension of groups follows
from the assertions for its normal subgroup and quotient. -/
theorem extension [H.Normal] (hH : Solved p H) (hQ : Solved p (G ⧸ H)) : Solved p G := by
  intro A B _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu hi hs w hw
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have hb := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis hb
  have : IsUniform B := uniform hb
  have : IsReduced (Completion B) := IsUniform.isReduced
  obtain ⟨a,act,hc,hcomm,hInv,he,hej,heq⟩ := completed (G := G) hw hb hi
    (by rwa [← Nat.card_eq_fintype_card])
  let f : B →ₐ[A] Completion B :=
    { Completion.coeRingHom with commutes' := fun a ↦ (hej a).symm }
  have hfix : PerfectoidCompletion (FixedPoints.subalgebra A B H) w p hw :=
    hQ (unit_quotient H hu) (fun _ _ h ↦ hi (congrArg Subtype.val h)) (swan_fixed A B H hs) w hw
  exact reduce_completed H (D := Completion B) (G := G) (A := A) (B := B)
    (p := p) hu hi hs hw hb f (Completion.isUniformInducing_coe _)
    Completion.denseRange_coe he heq hfix hH

end ScottishTwenty.Solvable
end
