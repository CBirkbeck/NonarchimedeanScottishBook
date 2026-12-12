module

public import LocalPerfectoid.AdicTowerObstruction
public import LocalPerfectoid.AdicFibreResults

/-!
# Scottish Book 40

The tower is constant on a stably uniform affinoid adic space over an
affinoid perfectoid base, with identity transitions. All of its base changes
to completed residue pairs have a perfectoid tilde-limit, but a global
perfectoid tilde-limit would violate the chart density condition above
the origin. In particular, uniqueness of perfectoid limits is not needed.
-/

@[expose] public section

namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Sparse LocalPerfectoid.Fibres CategoryTheory

set_option maxHeartbeats 2000000

theorem no_density_of_eq {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    (g : GaussMap K ℚ F) {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [CompleteSpace F] [IsUltrametricDist F] (hp : Odd p) :
    letI := tate g (Allowed p)
    letI := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
    ∀ (Ap : Subring (B g p)) (ha : plus g p = Ap)
      (hA : ∀ ⦃a : B g p⦄, a ∈ Ap → IsPowerBounded a)
      (P : PairOfDefinition (B g p)) (hP : P.ringOfDefinition ≤ Ap)
      {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
      [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
      [CharP R p] [PerfectRing R p] (S : Pair R)
      (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
      (f : affine Q S hQ ⟶ chart P Ap hA hP),
      IsOpenMap f.base → (∃ y, f.base y = (show spa Ap from ha ▸ zeroPt g p)) →
      ¬ Dense (fromOpens hA hP S.isRingOfIntegralElements.isPowerBounded_of_mem hQ f) := by
  intro Ap ha
  subst Ap
  intro hA P hP R _ _ _ _ _ _ _ _ _ S Q hQ f ho h0
  exact no_density_at_zero g S.isRingOfIntegralElements.isPowerBounded_of_mem hQ
    hA hP hp f ho h0

/-- In characteristic p the identity tower on the Gauss example has no
perfectoid tilde-limit, even allowing arbitrary affinoid density charts. -/
theorem no_limit {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
    (g : GaussMap K ℚ F) {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [CharP F p] [CompleteSpace F] [IsUltrametricDist F] (hp : Odd p) :
    letI := tate g (Allowed p)
    letI := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
    ∀ hs : IsSheafyForEveryPresentation (Pair.powerBounded (B g p)).plus,
      ¬ HasPerfectoidIdentityLimit (ofPair (Pair.powerBounded (B g p)) hs) := by
  let _ := tate g (Allowed p)
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  intro hs h
  obtain ⟨P,hP,_⟩ := hs.exists_compatible_isSheaf
  have ha : plus g p = (Pair.powerBounded (B g p)).plus := Pair.powerBounded_plus.symm
  obtain ⟨R,_,_,_,_,_,_,_,_,_,S,Q,hQ,f,ho,h0,hd⟩ :=
    chart_of_limit (Pair.powerBounded (B g p)) hs p (ha ▸ zeroPt g p) P hP h
  exact no_density_of_eq g hp _ ha
    (Pair.powerBounded (B g p)).isRingOfIntegralElements.isPowerBounded_of_mem P hP S Q hQ f ho h0 hd

/-- Fibrewise positive and globally negative answer for the same tower.
The fibre square is a pullback in adic spaces. Each transition on the
chosen pullback is the identity, the base change of the identity. -/
def IdentityTowerCounterexample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (S : Type) (_ : NormedCommRing S) (_ : IsDomain S) (_ : CharP S p)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsTateRing S)
    (hR : IsSheafyForEveryPresentation (Pair.powerBounded R).plus)
    (hS : IsSheafyForEveryPresentation (Pair.powerBounded S).plus)
    (u : Pair.Hom (Pair.powerBounded R) (Pair.powerBounded S)),
    IsPerfectoidTateRing p R ∧ PerfectoidAtlas (ofPair (Pair.powerBounded R) hR).obj ∧
    IsStablyUniform S ∧ Isometry u.toRingHom ∧
    (∀ x : spa (Pair.powerBounded R).plus,
      letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
        ((mem_spa_iff _ _).mp x.property).1
      ∃ (E : Type) (_ : CommRing E) (_ : UniformSpace E) (_ : IsUniformAddGroup E)
        (_ : IsTopologicalRing E) (_ : IsTateRing E) (_ : CompleteSpace E) (_ : T2Space E)
        (W : Pair E) (a : Pair.Hom (Pair.powerBounded S) W)
        (j : Pair.Hom (residueFieldCompletionPair x.val) W)
        (hW : IsSheafyForEveryPresentation W.plus)
        (hH : IsSheafyForEveryPresentation (residueFieldCompletionPair x.val).plus),
        IsPullback (comapOfPair hS hW a) (comapOfPair hH hW j)
          (comapOfPair hR hS u)
          (comapOfPair hR hH (residueFieldCompletionHom (Pair.powerBounded R) x)) ∧
        IsPerfectoidTateRing p E ∧ PerfectoidAtlas (ofPair W hW).obj ∧
        HasPerfectoidIdentityLimit (ofPair W hW)) ∧
    ¬ HasPerfectoidIdentityLimit (ofPair (Pair.powerBounded S) hS)

theorem problem40 (p : ℕ) (h : p.Prime) (hne : p ≠ 2) :
    letI : Fact p.Prime := ⟨h⟩
    IdentityTowerCounterexample p := by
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
  have hstable := stable g p
  have hR := (isSheafyRing_of_perfectRing
    (CharP.cast_eq_zero (A g p) p)).isSheafyForEveryPresentation
      (Pair.powerBounded (A g p)).isRingOfIntegralElements
  have hS := (isSheafyRing_of_isStablyUniform (A := B g p)).isSheafyForEveryPresentation
    (Pair.powerBounded (B g p)).isRingOfIntegralElements
  have hi : Isometry (i g p) := Isometry.of_dist_eq fun _ _ => rfl
  let u := Pair.powerBoundedHom (i g p) hi.continuous
  have hFib : PerfectFibres p u := gauss_perfect_fibres g hp
  refine ⟨A g p,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,B g p,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,hR,hS,u,IsPerfectoidTateRing.of_perfectRing,
    atlas_of_perfectoid _ hR (p := p) IsPerfectoidTateRing.of_perfectRing,
    hstable,?_,?_,no_limit g hp hS⟩
  · rw [show u.toRingHom = i g p from Pair.Hom.toRingHom_powerBoundedHom _ _]
    exact hi
  intro x
  obtain ⟨E,_,_,_,_,_,_,_,W,a,j,hW,hH,hperf,ha,hpull⟩ := hFib.adic hR hS x
  exact ⟨E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,W,a,j,hW,hH,hpull,hperf,ha,limit_of_affinoid W hW ha⟩

theorem problem40_three : IdentityTowerCounterexample 3 := problem40 3 Nat.prime_three (by decide)

end
end LocalPerfectoid.ScottishBook.Tower
