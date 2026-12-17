module
public import LocalPerfectoid.Questions.Q20.PrimeCover

/-! # Finite group actions on uniform completions and their fixed rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {G A B : Type} [Group G] [CommRing A] [CommRing B]

theorem trace_fixed [Fintype G] [MulSemiringAction G B] (x : B) (s : G) :
    s • (∑ g : G, g • x) = ∑ g : G, g • x := by
  rw [Finset.smul_sum]
  simp only [← mul_smul]
  exact Equiv.sum_comp (Equiv.mulLeft s) (fun g ↦ g • x)

theorem comm_of_fix [Algebra A B] [MulSemiringAction G B]
    (h : ∀ g : G, ∀ a, g • algebraMap A B a = algebraMap A B a) :
    SMulCommClass G A B := by
  constructor
  intro g a b
  rw [Algebra.smul_def, Algebra.smul_def, smul_mul', h]

/-- A continuous action on the completion, compatible with the dense map. -/
theorem complete_action (G B : Type) [Group G] [CommRing B] [UniformSpace B]
    [IsUniformAddGroup B] [IsTopologicalRing B] [MulSemiringAction G B] [ContinuousConstSMul G B] :
    ∃ _ : MulSemiringAction G (Completion B),
      (∀ s, Continuous (MulSemiringAction.toRingHom G (Completion B) s)) ∧
      ∀ (s : G) (x : B), MulSemiringAction.toRingHom G (Completion B) s (x : Completion B) =
      ↑(s • x) := by
  let u (s : G) := Completion.mapRingHom (MulSemiringAction.toRingHom G B s)
    (continuous_const_smul s)
  have hu (s : G) (x : B) : u s (x : Completion B) = ↑(s • x) :=
    Completion.mapRingHom_coe _ x
  have hc (s : G) : Continuous (u s) := Completion.continuous_extension
  let act : MulSemiringAction G (Completion B) := {
    smul g x := u g x
    one_smul x := by
      refine Completion.induction_on x (isClosed_eq (hc 1) continuous_id) ?_
      intro b
      change u 1 _ = _
      rw [hu, one_smul]
    mul_smul g h x := by
      refine Completion.induction_on x (isClosed_eq (hc (g * h)) ((hc g).comp (hc h))) ?_
      intro b
      change u (g * h) _ = u g (u h _)
      rw [hu, hu, hu, mul_smul]
    smul_zero g := map_zero (u g)
    smul_add g := map_add (u g)
    smul_one g := map_one (u g)
    smul_mul g := map_mul (u g) }
  exact ⟨act, hc, hu⟩

end ScottishTwenty.Solvable

namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {G A B D : Type} [Group G] [CommRing A] [CommRing B] [CommRing D]
    [MulSemiringAction G B] [MulSemiringAction G D] [TopologicalSpace D] [IsTopologicalRing D]

/-- A closed subalgebra containing the old invariants contains all new invariants. -/
theorem invariant_of_closed [Fintype G] [Algebra A D]
    (i : B →+* D) (hi : DenseRange i)
    (hc : ∀ s, Continuous (MulSemiringAction.toRingHom G D s))
    (he : ∀ (s : G) (x : B), s • i x = i (s • x))
    (hu : IsUnit (Fintype.card G : A))
    (h : IsClosed (Set.range (algebraMap A D)))
    (hf : ∀ x : B, (∀ g : G, g • x = x) → ∃ a : A, algebraMap A D a = i x) :
    Algebra.IsInvariant A D G := by
  let t : D → D := fun z ↦ ∑ g : G, g • z
  have ht : Continuous t := continuous_finsetSum _ (fun g _ ↦ hc g)
  have ht' (z : D) : t z ∈ Set.range (algebraMap A D) := by
    refine hi.induction_on z (h.preimage ht) ?_
    intro b
    obtain ⟨a, ha⟩ := hf _ (trace_fixed (G := G) b)
    refine ⟨a, ha.trans ?_⟩
    rw [map_sum]
    exact sum_congr rfl fun g _ ↦ (he _ _).symm
  constructor
  intro z hz
  obtain ⟨a, ha⟩ := ht' z
  obtain ⟨b, hb⟩ := hu.dvd (a := a)
  have hv : IsUnit (Fintype.card G : D) := by
    rw [← map_natCast (algebraMap A D)]
    exact hu.map _
  refine ⟨b, hv.mul_left_cancel ?_⟩
  simpa only [t, hb, map_mul, map_natCast, hz, sum_const, card_univ, nsmul_eq_mul] using ha

end ScottishTwenty.Solvable
end
