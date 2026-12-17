module

public import LocalPerfectoid.Questions.Q39.ModelSheaf
public import LocalPerfectoid.Questions.Q39.ChartSection
public import LocalPerfectoid.Questions.Q39.GermMap
public import LocalPerfectoid.Questions.Q39.Residue

/-!
# From a special fibre to the analytic quotient sheaf

The map from the stalk of a model sheaf at the center to the analytic
quotient stalk is induced by evaluation of local fractions. Around each
point a single chart fraction represents a model section. Represent
that fraction by an integral analytic section before passing to the
quotient sheaf. The resulting germs glue uniquely.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.Huber TauCeti.ValuationSpectrum

universe v
variable {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (Integral.sections P R).IsSheaf) {π : R}
  (hπ : IsPseudoUniformizer (π : B)) (n : ℕ) {i : Model π}

/-- The center projection as a continuous map. -/
abbrev centerHom (i : Model π) : TopCat.of ↥(spa R) ⟶ TopCat.of (Fibre i) :=
  TopCat.ofHom ⟨center hπ i, continuous_center hπ i⟩

/-- The image in the sheaf quotient of a section of the integral presheaf. -/
def reducedSection (π : R) (n : ℕ) {U : Opens ↥(spa R)}
    (z : Integral.Plus hR hP U) : (Integral.quotientSheaf hR hP hs π n).obj.obj (op U) :=
  (cokernel.π (Integral.mult hR hP hs (π ^ n))).hom.app (op U) z

theorem reducedSection_germ {U : Opens ↥(spa R)} (z : Integral.Plus hR hP U)
    (x : spa R) (hx : x ∈ U) :
    (Integral.quotientStalkIso hR hP hs x hπ n).hom
      (GermMap.germ (X := TopCat.of ↥(spa R)) (Integral.quotientSheaf hR hP hs π n) U x hx
        (reducedSection hR hP hs π n z)) =
    Ideal.Quotient.mk (Ideal.span {plusBase hR hP x hπ π ^ n})
      ((presentationLimitPlusPresheaf hR hP).germ U x hx z) := by
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of ↥(spa R))
    (C := AddCommGrpCat.{v}) (F := Integral.plusSections hR hP hs) U x hx
    (cokernel.π (Integral.mult hR hP hs (π ^ n))).hom z
  exact (congrArg (Integral.quotientStalkIso hR hP hs x hπ n).hom e.symm).trans
    (Integral.quotientStalkIso_germ hR hP hs x hπ n U hx z)

/-- The morphism on stalks induced by evaluation of local fractions. -/
def analyticStalk (i : Model π) (x : spa R) :
    GermMap.Stalk (X := TopCat.of (Fibre i)) (additiveSheaf n i) (center hπ i x) →+
    GermMap.Stalk (X := TopCat.of ↥(spa R)) (Integral.quotientSheaf hR hP hs π n) x :=
  (Integral.quotientStalkIso hR hP hs x hπ n).inv.hom.comp
    ((toTarget hR hP x hπ (i := i) n rfl).toAddMonoidHom.comp
      (additiveStalkIso n (center hπ i x)).hom.hom)

private theorem apply_inv {A B C D : AddCommGrpCat.{v}} (e : D ≅ C)
    (f : B →+ C) (g : A ⟶ B) (x : A) :
    e.hom ((e.inv.hom.comp (f.comp g.hom)) x) = f (g x) :=
  Iso.inv_hom_id_apply e (f (g x))

theorem analyticStalk_germ (x : spa R) (U : Opens (Fibre i)) (hx : center hπ i x ∈ U)
    (s : sections n U) :
    (Integral.quotientStalkIso hR hP hs x hπ n).hom
      (analyticStalk hR hP hs hπ n i x
        ((additivePresheaf n i).germ U (center hπ i x) hx s)) =
      toTarget hR hP x hπ (i := i) n rfl (s.val ⟨center hπ i x, hx⟩) := by
  refine (apply_inv (Integral.quotientStalkIso hR hP hs x hπ n)
    (toTarget hR hP x hπ (i := i) n rfl).toAddMonoidHom
    (additiveStalkIso n (center hπ i x)).hom
    ((additivePresheaf n i).germ U (center hπ i x) hx s)).trans ?_
  exact congrArg (toTarget hR hP x hπ (i := i) n rfl)
    (additiveStalkIso_germ n (center hπ i x) U hx s)

omit [CompleteSpace B] [T0Space B] [IsUniformAddGroup B] in
theorem toTarget_fraction (x : spa R) {d : i.I} {a b : C d}
    (hb : center hπ i x ∈ principal d b) (w : Residue n (center hπ i x))
    (hw : atMod n (active hb) b * w = atMod n (active hb) a)
    (z : PlusStalk hR hP x) (hx : x ∈ domain i.I d.val)
    (hz : z * chartPlus hR hP x hπ d.property hx b = chartPlus hR hP x hπ d.property hx a) :
    Ideal.Quotient.mk (Ideal.span {plusBase hR hP x hπ π ^ n}) z =
      toTarget hR hP x hπ (i := i) n rfl w := by
  apply ((unit_atMod n hb).map (toTarget hR hP x hπ (i := i) n rfl)).mul_right_inj.mp
  rw [← map_mul, hw, toTarget_chart, toTarget_chart, ← map_mul, mul_comm, hz]

/-- Around each analytic point the image of a model section can be
represented by a single section of the integral analytic presheaf. -/
theorem analytic_representative (U : Opens (Fibre i)) (s : sections n U)
    (x : spa R) (hx : center hπ i x ∈ U) :
    ∃ (V : Opens ↥(spa R)) (j : V ≤ (Opens.map (centerHom hπ i)).obj U) (_ : x ∈ V)
      (z : Integral.Plus hR hP V), ∀ y (hy : y ∈ V),
      Ideal.Quotient.mk (Ideal.span {plusBase hR hP y hπ π ^ n})
        ((presentationLimitPlusPresheaf hR hP).germ V y hy z) =
          toTarget hR hP y hπ (i := i) n rfl (s.val ⟨center hπ i y, j hy⟩) := by
  obtain ⟨d, hd⟩ := (center hπ i x).cover
  obtain ⟨V, hxV, j, a, b, hf⟩ := loc_fraction n s.val s.property (center hπ i x) hx d hd
  obtain ⟨hb, _⟩ := hf ⟨_, hxV⟩
  obtain ⟨W, hxW, hW, z, hz⟩ := chartPlus_fraction_section hR hP x hπ i.fg d.property
    (active_mem x hπ (i := i) rfl hd) a b (map_unit hR hP x hπ (i := i) rfl hb)
  let T := (Opens.map (centerHom hπ i)).obj V ⊓ W
  have h : T ≤ (Opens.map (centerHom hπ i)).obj U :=
    inf_le_left.trans ((Opens.map (centerHom hπ i)).map (homOfLE j)).le
  let k : T ⟶ W := homOfLE inf_le_right
  refine ⟨T, h, ⟨hxV, hxW⟩, (presentationLimitPlusPresheaf hR hP).map k.op z, fun y hy ↦ ?_⟩
  obtain ⟨hb', hw⟩ := hf ⟨center hπ i y, hy.1⟩
  rw [TopCat.Presheaf.germ_res_apply]
  exact toTarget_fraction hR hP hπ n y hb' _ hw _ (hW hy.2) (hz y hy.2).2

/-- The maps on stalks are locally represented by sections. -/
theorem analytic_local (i : Model π) :
    GermMap.Local (F := additiveSheaf n i) (G := Integral.quotientSheaf hR hP hs π n)
      (centerHom hπ i) (analyticStalk hR hP hs hπ n i) := by
  intro U s x hx
  change sections n U at s
  obtain ⟨V, j, hxV, z, hz⟩ := analytic_representative hR hP hπ n U s x hx
  refine ⟨V, j, hxV, reducedSection hR hP hs π n z, fun y hy ↦ ?_⟩
  apply (ConcreteCategory.bijective_of_isIso (Integral.quotientStalkIso hR hP hs y hπ n).hom).1
  exact (reducedSection_germ hR hP hs hπ n z y hy).trans
    ((hz y hy).trans (analyticStalk_germ hR hP hs hπ n y U (j hy) s).symm)

/-- Evaluation from a model sheaf to the direct image of the analytic
quotient sheaf. The quotient is the cokernel in abelian sheaves. -/
def analyticMap (i : Model π) : additiveSheaf n i ⟶
    (Inverse.push (centerHom hπ i)).obj (Integral.quotientSheaf hR hP hs π n) :=
  GermMap.glue _ _ (analytic_local hR hP hs hπ n i)

theorem analyticMap_germ (x : spa R) (U : Opens (Fibre i)) (hx : center hπ i x ∈ U)
    (s : sections n U) :
    (Integral.quotientStalkIso hR hP hs x hπ n).hom
      (GermMap.germ (X := TopCat.of ↥(spa R)) (Integral.quotientSheaf hR hP hs π n)
        ((Opens.map (centerHom hπ i)).obj U) x hx
        ((analyticMap hR hP hs hπ n i).hom.app (op U) s)) =
      toTarget hR hP x hπ (i := i) n rfl (s.val ⟨center hπ i x, hx⟩) := by
  exact (congrArg (Integral.quotientStalkIso hR hP hs x hπ n).hom
    (GermMap.germ_glue _ _ (analytic_local hR hP hs hπ n i) U s x hx)).trans
    (analyticStalk_germ hR hP hs hπ n x U hx s)

end ScottishThirtyNine.Charts.Center.Fibre
end
