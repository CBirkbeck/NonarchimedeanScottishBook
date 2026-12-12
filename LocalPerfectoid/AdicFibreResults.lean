module

public import LocalPerfectoid.AdicFibreUniform
public import LocalPerfectoid.AdicFibreSpace
public import LocalPerfectoid.FibreStable

/-!
# Scottish Book 34

The map of complete Tate domains below gives a morphism of affinoid adic
spaces. Every completed fibre is perfectoid, both as a completed pushout
of Huber pairs and as a pullback of adic spaces. The total space is stably
uniform but admits no open perfectoid atlas, even allowing the prime and
the ring of integral elements of each putative chart to vary.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Sparse CategoryTheory
set_option maxHeartbeats 2000000

def FibreCounterexample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (S : Type) (_ : NormedCommRing S) (_ : IsDomain S) (_ : CharP S p)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsTateRing S)
    (hR : IsSheafyForEveryPresentation (Pair.powerBounded R).plus)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded S).plus)
    (u : Pair.Hom (Pair.powerBounded R) (Pair.powerBounded S)),
    IsPerfectoidTateRing p R ∧ IsStablyUniform S ∧ IsUniform S ∧ Isometry u.toRingHom ∧
    UniformSections (ofPair (Pair.powerBounded S) hS).obj ∧
    PerfectoidAtlas (ofPair (Pair.powerBounded R) hR).obj ∧
    PerfectFibres p u ∧ AdicPerfectFibres p hR hS u ∧
    (∀ (v : Spv S) (hv : v.IsContinuous),
      letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
      IsPerfectoidTateRing p (residueFieldValuation v).Completion) ∧
    ¬ PerfectoidAtlas (ofPair (Pair.powerBounded S) hS).obj

theorem problem34 (p : ℕ) (h : p.Prime) (hne : p ≠ 2) :
    letI : Fact p.Prime := ⟨h⟩
    FibreCounterexample p := by
  have : Fact p.Prime := ⟨h⟩
  have hp := h.odd_of_ne_two hne
  obtain ⟨K,_,_,_,_⟩ := exists_scalar_field p
  obtain ⟨F,_,_,_,⟨g⟩⟩ := GaussMap.exists_complete K ℚ
  have : CharP F p := charP_of_injective_ringHom g.C.injective p
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  have : CharP (A g p) p :=
    ((A g p).subtype.charP_iff (A g p).subtype_injective p).mpr inferInstance
  let _ := tate g (Base p)
  let _ := tate g (Allowed p)
  let _ := (poly g (Base p)).isClosed_topologicalClosure.completeSpace_coe
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have := base_perfect g p
  have hs := stable g p
  have hR := (isSheafyRing_of_perfectRing
    (CharP.cast_eq_zero (A g p) p)).isSheafyForEveryPresentation
      (Pair.powerBounded (A g p)).isRingOfIntegralElements
  have hS := (isSheafyRing_of_isStablyUniform (A := B g p)).isSheafyForEveryPresentation
    (Pair.powerBounded (B g p)).isRingOfIntegralElements
  have hi : Isometry (i g p) := Isometry.of_dist_eq fun _ _ => rfl
  let u := Pair.powerBoundedHom (i g p) hi.continuous
  have hFib : PerfectFibres p u := gauss_perfect_fibres g hp
  refine ⟨A g p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, B g p, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, hR, hS, u, IsPerfectoidTateRing.of_perfectRing,
    hs, IsStablyUniform.isUniform, ?_, uniform_sections _ hS,
    atlas_of_perfectoid _ hR (p := p) IsPerfectoidTateRing.of_perfectRing,
    hFib, hFib.adic hR hS, gauss_perfectoid_residue g hp,
    fun ha => imperfect g hp (perfect_of_atlas p _ hS ha)⟩
  rw [show u.toRingHom = i g p from Pair.Hom.toRingHom_powerBoundedHom _ _]
  exact hi

theorem problem34_three : FibreCounterexample 3 := problem34 3 Nat.prime_three (by decide)

end
end LocalPerfectoid.Fibres
