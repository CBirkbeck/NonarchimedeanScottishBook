module

public import LocalPerfectoid.Questions.Q39.Clearing
public import LocalPerfectoid.Questions.Q39.TorsionTree
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StronglyNoetherian
public import TauCeti.Topology.Category.TopCommRingCat.CompleteSeparated.Limits

/-! # Elementwise torsion in positive integral adic cohomology

Using binary Laurent refinements it suffices to clear denominators for
the difference map on sections. All cohomology groups here are those
of the additive sheaf of integral sections on the actual adic spectrum.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Integral
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
  CategoryTheory TopologicalSpace Opposite ScottishNine.LaurentTree

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (sections P R).IsSheaf) {π : R}

theorem torsion [IsTateRing B] (hπ : IsPseudoUniformizer (π : B))
    (k : ℕ) (z : (plusSheaf hR hP hs).H (k + 1)) :
    ∃ n : ℕ, (Sheaf.H.map (mult hR hP hs π) (k + 1))^[n] z = 0 := by
  apply Mayer.spa_torsion P
  intro p c a b hp hb h
  exact split hR hP hs hπ _ _ (admissible_branch hp c a b) (admissible_branch hp c b a)
    (Laurent.branch_sections hR hp hb h a)

private theorem mult_ext (r : R) (g : plusSheaf hR hP hs ⟶ plusSheaf hR hP hs)
    (h : ∀ (U : Opens ↥(spa R)) (z : Plus hR hP U),
      scalar P U r * incl hR hP U z = incl hR hP U (g.hom.app (op U) z)) :
    mult hR hP hs r = g := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  apply funext
  rintro ⟨U⟩
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro z
  apply incl_inj hR hP U
  exact (mult_apply hR hP hs r U z).trans (h U z)

theorem mult_one : mult hR hP hs 1 = 𝟙 _ := by
  apply mult_ext
  intro U z
  rw [Subring.coe_one, scalar, map_one, map_one, one_mul]
  rfl

theorem mult_mul (r s : R) : mult hR hP hs (r * s) =
    mult hR hP hs s ≫ mult hR hP hs r := by
  apply mult_ext
  intro U z
  change _ = incl hR hP U ((mult hR hP hs r).hom.app (op U) ((mult hR hP hs s).hom.app (op U) z))
  erw [mult_apply, mult_apply]
  simp only [scalar, Subring.coe_mul, map_mul, mul_assoc]

theorem mult_add (r s : R) : mult hR hP hs (r + s) =
    mult hR hP hs r + mult hR hP hs s := by
  apply mult_ext
  intro U z
  change _ = incl hR hP U (((mult hR hP hs r).hom.app (op U) z : Plus hR hP U) +
      (mult hR hP hs s).hom.app (op U) z)
  erw [map_add, mult_apply, mult_apply]
  simp only [scalar, Subring.coe_add, map_add, add_mul]

/-- Ordinary sheaf cohomology of the additive sheaf of integral sections. -/
abbrev H (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
    (hs : (sections P R).IsSheaf) (k : ℕ) := (plusSheaf hR hP hs).H k

/-- Action of the model ring via multiplication on the integral sheaf. -/
scoped instance (k : ℕ) : Module R (H hR hP hs k) where
  smul r x := Sheaf.H.map (mult hR hP hs r) k x
  one_smul x := by
    change Sheaf.H.map (mult hR hP hs 1) k x = x
    rw [mult_one, Sheaf.H.map_id_apply]
  mul_smul r s x := by
    change Sheaf.H.map (mult hR hP hs (r * s)) k x = _
    rw [mult_mul, Sheaf.H.map_comp_apply]
    rfl
  smul_zero r := map_zero _
  smul_add r x y := map_add _ _ _
  add_smul r s x := by
    change Sheaf.H.map (mult hR hP hs (r + s)) k x = _
    rw [mult_add, Sheaf.H.map_add_apply]
    rfl
  zero_smul x := by
    have h := Sheaf.H.map_add_apply (mult hR hP hs 0) (mult hR hP hs 0) (n := k) x
    rw [← mult_add, zero_add] at h
    exact (add_left_cancel ((add_zero _).trans h)).symm

theorem iterate (k n : ℕ) (z : H hR hP hs k) :
    (Sheaf.H.map (mult hR hP hs π) k)^[n] z = π ^ n • z := by
  induction n with
  | zero => rw [pow_zero, one_smul]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_smul]
    rfl

theorem power_torsion [IsTateRing B] (hπ : IsPseudoUniformizer (π : B))
    (k : ℕ) (z : H hR hP hs (k + 1)) : ∃ n : ℕ, π ^ n • z = 0 := by
  obtain ⟨n, hn⟩ := torsion hR hP hs hπ k z
  exact ⟨n, (iterate hR hP hs _ n z).symm.trans hn⟩

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
theorem sheaf [IsTateRing B] [IsStronglyNoetherian B] (P : PairOfDefinition B)
    (hP : P.ringOfDefinition ≤ R) (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) :
    (sections P R).IsSheaf := by
  rw [sections, presentationLimitPresheafInCommRingCat_def]
  exact Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
    (presentationLimitPresheaf P R ⋙ TopCommRingCat.isCompleteSeparated.ι)
    (forget₂ TopCommRingCat CommRingCat)
    (Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
      (presentationLimitPresheaf P R) TopCommRingCat.isCompleteSeparated.ι
      (isSheaf_presentationLimitPresheaf_of_isStronglyNoetherian P hP hR))

theorem stronglyNoetherian_torsion [IsTateRing B] [IsStronglyNoetherian B]
    (hπ : IsPseudoUniformizer (π : B)) (k : ℕ)
    (z : H hR hP (sheaf P hP hR) (k + 1)) : ∃ n : ℕ, π ^ n • z = 0 :=
  power_torsion hR hP _ hπ k z

end ScottishThirtyNine.Charts.Integral
end
