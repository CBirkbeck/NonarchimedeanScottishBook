module

public import LocalPerfectoid.Questions.Q02.LaurentStep
public import LocalPerfectoid.Shared.PerfectoidStable
public import LocalPerfectoid.Shared.SpaCover
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Recovering a perfectoid Laurent cover

Given a strict square, test the two *local* maps to the overlap after
imposing the opposite Laurent relation. Bijectivity of these maps suffices.
The induced maps on the actual completed localisations of the global ring
are then isomorphisms by exactness and open mapping. No assumption on the
completed localisations of the global ring is made.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.Sparse Topology TopologicalSpace
open scoped Classical Uniformity

private theorem inverse_continuous {R T : Type} [CommRing R] [UniformSpace R]
    [IsUniformAddGroup R] [CompleteSpace R] [IsTopologicalRing R] [IsTateRing R]
    [CommRing T] [UniformSpace T] [IsUniformAddGroup T] [CompleteSpace T]
    [IsTopologicalRing T] [IsTateRing T] [T2Space T]
    (e : R ≃+* T) (he : Continuous e) : Continuous e.symm := by
  have _ : (𝓤 T).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  let := e.toRingHom.toAlgebra
  let : ContinuousConstSMul R T :=
    ⟨fun a ↦ (continuous_const (y := e a)).mul continuous_id⟩
  let L : R →ₗ[R] T := Algebra.linearMap R T
  have ho : IsOpenMap e := L.isOpenMap_of_isTateRing e.surjective he.continuousAt
  exact e.toEquiv.continuous_symm_iff.mpr ho

variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B]
  [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
  {p : ℕ} [Fact p.Prime]

/-- A graph quotient of a local chart computes a perfectoid completed
Laurent localisation. The map on the graph quotients need only be a
continuous bijective ring homomorphism. -/
theorem recover [IsPerfectoidTateRing p B]
    (hA : IsPowMul (norm : A → ℝ)) (hB : IsPowMul (norm : B → ℝ))
    (P : PairOfDefinition A) (t s : A) (h : t = 1 ∨ s = 1)
    (v w : B) (hv : v = 1 ∨ w = 1)
    (H : ∃ j : Square.Mod (relation t s) →+* Square.Mod (relation v w),
      Continuous j ∧ Function.Bijective j) :
    IsPerfectoidTateRing p (Laurent P t s h) := by
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  obtain ⟨j, hj, hj'⟩ := H
  obtain ⟨e, -, he⟩ := laurent_presentation P hA t s h
  obtain ⟨d, hd, -⟩ := laurent_presentation Q hB v w hv
  let E := e.symm.trans ((RingEquiv.ofBijective j hj').trans d)
  have hE : Continuous E := hd.comp (hj.comp he)
  let c : RationalChart B := ⟨w, {v, w}, span_pair v w hv⟩
  have _ : IsPerfectoidTateRing p (Laurent Q v w hv) :=
    LocalPerfectoid.ScottishBook.Step.rational p c Q
  exact IsPerfectoidTateRing.of_ringEquiv (p := p) E.symm (inverse_continuous E hE) hE

namespace Square.Strict
variable {S : Square A B C D} (H : S.Strict)

/-- Only tests the annulus and the overlap, before forming the global
Laurent quotient. -/
def annulusTest (u : A) : Prop :=
  Function.Bijective (H.adjoin.modOut (relation u 1)).g

/-- Only tests the disc and the overlap. -/
def discTest (u : A) : Prop :=
  Function.Bijective (H.adjoin.modOut (relation 1 u)).f

omit [CompleteSpace C] [CompleteSpace D] [IsTateRing C] [IsTateRing D] in
theorem recover_disc [IsPerfectoidTateRing p B]
    (hA : IsPowMul (norm : A → ℝ)) (hB : IsPowMul (norm : B → ℝ))
    (hD : IsPowMul (norm : D → ℝ)) (u : A) (ht : H.annulusTest u)
    (P : PairOfDefinition A) : IsPerfectoidTateRing p (Laurent P u 1 (Or.inr rfl)) := by
  have hi := (H.exact_graph (fun x ↦ hD x (by decide)) u 1 (Or.inr rfl)).left ht
  apply recover hA hB P u 1 _ (S.l u) (S.l 1) (Or.inr (map_one S.l))
  have hL : ∃ j : Mod (relation u 1) →+* Mod (extend H.cl (relation u 1)),
      Continuous j ∧ Function.Bijective j :=
    ⟨_, continuous_reduce (continuous_extend H.cl) rfl, hi⟩
  rwa [extend_relation] at hL

omit [CompleteSpace B] [CompleteSpace D] [IsTateRing B] [IsTateRing D] in
theorem recover_annulus [IsPerfectoidTateRing p C]
    (hA : IsPowMul (norm : A → ℝ)) (hC : IsPowMul (norm : C → ℝ))
    (hD : IsPowMul (norm : D → ℝ)) (u : A) (ht : H.discTest u)
    (P : PairOfDefinition A) : IsPerfectoidTateRing p (Laurent P 1 u (Or.inl rfl)) := by
  have hi := (H.exact_graph (fun x ↦ hD x (by decide)) 1 u (Or.inl rfl)).right ht
  apply recover hA hC P 1 u _ (S.r 1) (S.r u) (Or.inl (map_one S.r))
  have hL : ∃ j : Mod (relation 1 u) →+* Mod (extend H.cr (relation 1 u)),
      Continuous j ∧ Function.Bijective j :=
    ⟨_, continuous_reduce (continuous_extend H.cr) rfl, hi⟩
  rwa [extend_relation] at hL

omit [CompleteSpace D] [IsTateRing D] in
/-- A two-element cover by completed perfectoid rational localisations,
tested against all continuous valuations, including those of higher rank. -/
theorem perfectoid_cover [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p C]
    (hA : IsPowMul (norm : A → ℝ)) (hB : IsPowMul (norm : B → ℝ))
    (hC : IsPowMul (norm : C → ℝ)) (hD : IsPowMul (norm : D → ℝ))
    (u : A) (ht : H.annulusTest u) (ht' : H.discTest u) :
    ∃ (T : Bool → Finset A) (d : Bool → A),
      (∀ i, Ideal.span (T i : Set A) = ⊤) ∧
      (∀ (P : PairOfDefinition A) (i : Bool),
        ∃ hd : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
          IsPerfectoidTateRing p (ratLoc P (T i) (d i) hd)) ∧
      spa (powerBoundedSubring A) =
        ⋃ i, rationalSubset (powerBoundedSubring A) (T i) (d i) := by
  let c : Bool → RationalChart A := fun i ↦ if i then
    ⟨1, {u, 1}, span_pair u 1 (Or.inr rfl)⟩ else ⟨u, {1, u}, span_pair 1 u (Or.inl rfl)⟩
  refine ⟨fun i ↦ (c i).nums, fun i ↦ (c i).den, fun i ↦ (c i).span, ?_,
    RationalChart.spa_eq_iUnion c ?_ _⟩
  · intro P i
    refine ⟨(c i).hden P, ?_⟩
    cases i
    · exact H.recover_annulus hA hC hD u ht' P
    · exact H.recover_disc hA hB hD u ht P
  · intro Γ _ _ v _
    rcases le_total (v u) 1 with h | h
    · refine ⟨true, ?_⟩
      simp [c, RationalChart.Contains, h]
    · refine ⟨false, ?_⟩
      have hv : v u ≠ 0 := (zero_lt_one.trans_le h).ne'
      simp [c, RationalChart.Contains, h, hv]

end Square.Strict
end ScottishBook.Question02.Graph
end
end
