module
public import LocalPerfectoid.Questions.Q20.SolvableAny
public import Mathlib.GroupTheory.Sylow

/-! # Perfectoidness detected on invariants of a solvable subgroup -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 200000

variable {p : ℕ} [hp : Fact p.Prime] {A B G : Type}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Algebra.IsIntegral A B]
    [Group G] [Finite G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] (H : Subgroup G) (hi : Injective (algebraMap A B))
    (hs : SwanSeminormal B) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))
local notation "C" => FixedPoints.subalgebra A B H

include hi hs

/-- Passing to a fixed subalgebra preserves perfectoid completion,
even if the subgroup is not normal or solvable. -/
theorem perfectoid_fixed_any (h : PerfectoidCompletion B w p hw) :
    PerfectoidCompletion C w p hw := by
  let := Fintype.ofFinite G
  obtain ⟨P,_,_,_,_,_,_,_,_,_,_,_,_,_,he,⟨ρ⟩⟩ := cover_any G hi hw h
  obtain ⟨v⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  apply Descent.perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨F,hF⟩ := (mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts A B G b.val.val)
  have hb : aeval b.val F = 0 := by
    apply (show Injective (C).val from Subtype.val_injective)
    rw [←aeval_algHom_apply,map_zero,aeval_def,←eval_map,hF]
    exact MulSemiringAction.eval_charpoly G _
  apply Descent.scaled_of_splitting G he v b (swan_fixed A B H hs)
    (fun g : G ↦ ρ (g • b.val.val)) F hb
  have h' := congrArg (Polynomial.map ρ.toRingHom) hF
  rw [Polynomial.map_map, show ρ.toRingHom.comp (algebraMap A B) = algebraMap A P from
    RingHom.ext ρ.commutes, MulSemiringAction.charpoly_eq] at h'
  simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h'

/-- The nonnormal subgroup step, for a single given algebra. -/
theorem perfectoid_iff_fixed_of_solved (hH : SolvedAny p H) :
    PerfectoidCompletion B w p hw ↔ PerfectoidCompletion C w p hw := by
  refine ⟨perfectoid_fixed_any H hi hs w hw,fun hfix ↦ ?_⟩
  let _ := Fintype.ofFinite G
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := localize B w hw
  let : UniformSpace B := awayUniformSpace (parameter B w) B
  let : IsUniformAddGroup B := isUniformAddGroup_awayUniformSpace (π := parameter B w)
  let : IsTopologicalRing B := isTopologicalRing_awayTopology (π := parameter B w)
  have hb := hasBasis_nhds_zero_awayTopology (π := parameter B w) (A := B)
  let : IsTateRing B := isTateRing_of_hasBasis hb
  have : IsUniform B := uniform hb
  have : IsReduced (Completion B) := IsUniform.isReduced
  obtain ⟨a,act,hc,hcomm,hInv,he,hej,heq⟩ := completed_any (G := G) (p := p) hw hb hi
  let f : B →ₐ[A] Completion B :=
    { Completion.coeRingHom with commutes' := fun a ↦ (hej a).symm }
  exact reduce_any H (D := Completion B) (G := G) (A := A) (B := B)
    (p := p) hi hs hw hb f (Completion.isUniformInducing_coe _)
    Completion.denseRange_coe he heq hfix hH

theorem perfectoid_iff_fixed [Group.IsSolvable H] :
    PerfectoidCompletion B w p hw ↔ PerfectoidCompletion C w p hw :=
  perfectoid_iff_fixed_of_solved H hi hs w hw (solved_any p H)

end ScottishTwenty.Solvable
end
