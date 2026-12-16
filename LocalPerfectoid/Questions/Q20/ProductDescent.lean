module
public import LocalPerfectoid.Questions.Q20.ProductSwan
public import LocalPerfectoid.Questions.Q20.GroupReduction
public import LocalPerfectoid.Questions.Q20.IntegralTower

/-! # Changing the perfectoid base of a finite group problem -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Vertical

open Polynomial Function MulSemiringAction

variable {A B E : Type} [CommRing A] [CommRing B] [Algebra A B]
    [CommRing E] [Algebra A E]


open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology

variable {p : ℕ} [hp : Fact p.Prime]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w:A))


theorem descent (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H]
    [MulSemiringAction G B] [SMulCommClass G A B] [Algebra.IsInvariant A B G]
    [MulSemiringAction H E] [SMulCommClass H A E] [Algebra.IsInvariant A E H]
    [Algebra.IsIntegral A B] [Algebra.IsIntegral A E]
    (hs : SwanSeminormal B) (hi : Injective (algebraMap A E)) (j : B →ₐ[A] E)
    (hc : PerfectoidCompletion E w p hw) : PerfectoidCompletion B w p hw := by
  obtain ⟨P,_,_,_,_,_,_,_,_,_,_,_,_,_,he,⟨ρ⟩⟩ := Ordered.cover H hi hc
  obtain ⟨v⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  apply Descent.perfectoid_of_scaled v _ w hw
  intro b
  obtain ⟨F,hF⟩ := (mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts A B G b.val)
  have hb : aeval b.val F = 0 := by
    rw [aeval_def, ← eval_map, hF, MulSemiringAction.eval_charpoly]
  let f := ρ.comp j
  apply Descent.scaled_of_splitting H he v b hs (fun g : G ↦ f (g • b.val)) F hb
  have h := congrArg (Polynomial.map f.toRingHom) hF
  rw [Polynomial.map_map, show f.toRingHom.comp (algebraMap A B) =
    algebraMap A P from RingHom.ext f.commutes, MulSemiringAction.charpoly_eq] at h
  simpa only [Polynomial.map_prod, Polynomial.map_sub, map_X, map_C,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom] using h

variable [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E] [IsTateRing E]
    [CompleteSpace E] [T2Space E] [IsPerfectoidTateRing p E]

set_option maxHeartbeats 1500000 in
/-- One may pass to a faithful perfectoid invariant extension of the base.
Its group need not have invertible order and it need not be flat. -/
theorem change_base (G H : Type) [Group G] [Fintype G] [Group H] [Fintype H]
    [MulSemiringAction H E] [SMulCommClass H A E] [Algebra.IsInvariant A E H]
    [ContinuousConstSMul H E]
    (hk : IsEmbedding (algebraMap A E)) (v : powerBoundedSubring E)
    (hv : IsPseudoUniformizer (v:E)) (hc : Ordered.groupCase p v hv G) :
    Ordered.groupCase p w hw G := by
  intro B _ _ _ _ _ _ hi hs
  obtain ⟨D,_,_,_,_,_,_,_,_,_,_,_,_,hA,hE,hD,⟨j⟩⟩ :=
    base_change H G (Laurent.perfectoid_swan (p := p)) (Laurent.perfectoid_swan (p := p))
      (Descent.perfect_residue p) (Descent.perfect_residue p) hi hk.injective
  have ht := Solvable.integral_intermediate H hk (K := E)
    (show IsEmbedding (algebraMap E E) from IsEmbedding.id)
  exact descent w hw G (H × G) hs hA j
    (Solvable.tower_any hk.continuous ht v hv (hc D hE hD) w hw)

end ScottishTwenty.Vertical
end
