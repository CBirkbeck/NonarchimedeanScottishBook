module

public import LocalPerfectoid.Questions.Q39.Scalars

/-! # A fixed-thickening criterion for integral adic cohomology

Only the abstract subring and a distinguished element are used in
the test. It is expressed on the special fibres of the blowups, using
the sheaves of local fractions at one finite thickness.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory CategoryTheory.Limits
  TopologicalSpace Opposite Inverse Integral

variable {B : Type} [CommRing B] {R : Subring B} {π : R} {i : Model π}

/-- Use only the thickness N+1. In degree zero one may first subtract
one constant. In all other degrees the scaled class itself must die. -/
def Test (π : R) (N j : ℕ) : Prop :=
  (∀ (i : Model π) (z : (additiveSheaf (N + 1) i).H 0),
    ∃ r : R, Dies (N + 1) (Sheaf.H.map (multiply (N + 1) i (π ^ N)) 0 z -
      constantClass (N + 1) i r)) ∧
  ∀ (k : Fin j) (i : Model π) (z : (additiveSheaf (N + 1) i).H (k.val + 1)),
    Dies (N + 1) (Sheaf.H.map (multiply (N + 1) i (π ^ N)) (k.val + 1) z)

variable [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
  [CompleteSpace B] [T0Space B] [IsTateRing B] {P : PairOfDefinition B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (Integral.sections P R).IsSheaf) (hπ : IsPseudoUniformizer (π : B))
  (ho : IsOpen (R : Set B)) (n : ℕ)

include ho in
theorem representatives (q : ℕ) (x : (quotientSheaf hR hP hs π n).H q) :
    ∃ (i : Model π) (z : (additiveSheaf n i).H q), whole _ (analyticMap hR hP hs hπ n i) q z =
    x := by
  obtain ⟨i, z, hz⟩ := ((coefficients hπ ho n).continuity
    (coconeMap hR hP hs hπ ho n) (cocone_compat hR hP hs hπ ho n)
    (germ_kernel hR hP hs hπ ho n) (germ_lift hR hP hs hπ ho n) q).1 x
  exact ⟨OrderDual.ofDual i, z, hz⟩

include ho in
theorem dies_iff_zero (q : ℕ) (z : (additiveSheaf n i).H q) :
    Dies n z ↔ whole _ (analyticMap hR hP hs hπ n i) q z = 0 := by
  exact (dies_iff n hπ ho z).trans (((coefficients hπ ho n).continuity
    (coconeMap hR hP hs hπ ho n) (cocone_compat hR hP hs hπ ho n)
    (germ_kernel hR hP hs hπ ho n) (germ_lift hR hP hs hπ ho n) q).2
      (OrderDual.toDual i) z).symm

omit [IsTateRing B] in
theorem whole_multiply (q : ℕ) (r : R) (z : (additiveSheaf n i).H q) :
    whole _ (analyticMap hR hP hs hπ n i) q (Sheaf.H.map (multiply n i r) q z) =
      Sheaf.H.map (modMult hR hP hs π n r) q (whole _ (analyticMap hR hP hs hπ n i) q z) :=
  whole_comm _ _ (analyticMap_mult hR hP hs hπ n i r) q z

include hπ ho in
/-- A test on the abstract plus-ring and a chosen pseudouniformizer.
The same N works on both sides. -/
theorem range_iff_test (hic : ∀ b : B, IsIntegral R b → b ∈ R) (N j : ℕ) :
    (∀ k : Fin (j + 1), ∀ z : Integral.H hR hP hs (k.val + 1), π ^ N • z = 0) ↔
      Test π N j := by
  rw [range_iff_modMult hR hP hs hπ N j, bounded_iff_modMult_lift hR hP hs hπ N 0]
  constructor
  · rintro ⟨h₀, h⟩
    constructor
    · intro i z
      obtain ⟨y, hy⟩ := h₀ (whole _ (analyticMap hR hP hs hπ (N + 1) i) 0 z)
      obtain ⟨r, rfl⟩ := integralClass_surjective hR hP hs hic y
      refine ⟨r, (dies_iff_zero hR hP hs hπ ho (N + 1) 0 _).mpr ?_⟩
      rw [map_sub, whole_multiply, whole_constant, hy, sub_self]
    intro k i z
    apply (dies_iff_zero hR hP hs hπ ho (N + 1) _ _).mpr
    rw [whole_multiply]
    exact h k _
  rintro ⟨h₀, h⟩
  constructor
  · intro x
    obtain ⟨i, z, rfl⟩ := representatives hR hP hs hπ ho (N + 1) 0 x
    obtain ⟨r, hr⟩ := h₀ i z
    have he := (dies_iff_zero hR hP hs hπ ho (N + 1) 0 _).mp hr
    rw [map_sub, whole_multiply, whole_constant] at he
    exact ⟨integralClass hR hP hs r, (sub_eq_zero.mp he).symm⟩
  intro k x
  obtain ⟨i, z, rfl⟩ := representatives hR hP hs hπ ho (N + 1) _ x
  rw [← whole_multiply]
  exact (dies_iff_zero hR hP hs hπ ho (N + 1) _ _).mp (h k i z)

end ScottishThirtyNine.Charts.Center.Fibre
end
