module

public import LocalPerfectoid.Questions.Q39.LimitCohomology
public import LocalPerfectoid.Questions.Q39.AnalyticMap
public import LocalPerfectoid.Questions.Q39.Detect

/-! # Adic cohomology modulo powers from the special fibres

Use actual sheaves of local chart fractions on the special fibres and
the cokernel of multiplication on the integral analytic sheaf. No
cohomological representation or vanishing hypothesis is imposed.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
  TauCeti.Huber TauCeti.ValuationSpectrum Continuity Inverse

universe v
variable {B : Type v} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (Integral.sections P R).IsSheaf) {π : R}
  (hπ : IsPseudoUniformizer (π : B)) (ho : IsOpen (R : Set B)) (n : ℕ) {i j : Model π}

def atCenter (x : spa R) {y : Fibre i} (hy : center hπ i x = y) :
    ModStalk n y →+ (Integral.stalkAt x).obj (Integral.quotientSheaf hR hP hs π n) :=
  (Integral.quotientStalkIso hR hP hs x hπ n).inv.hom.comp
    ((toTarget hR hP x hπ n hy).toAddMonoidHom.comp (identify n y).toAddMonoidHom)

theorem atCenter_heq (x : spa R) {y : Fibre i} (hy : center hπ i x = y) :
    HEq (atCenter hR hP hs hπ n x hy) (analyticStalk hR hP hs hπ n i x) := by
  subst y
  rfl

theorem analyticStalk_compat (h : j ≤ i) (x : spa R) :
    HEq ((analyticStalk hR hP hs hπ n j x).comp
      (transitionStalk hπ ho n h (center hπ j x))) (analyticStalk hR hP hs hπ n i x) := by
  have e := (transition_center hπ ho h x).symm
  refine HEq.trans (heq_of_eq ?_) (atCenter_heq hR hP hs hπ n x e)
  apply AddMonoidHom.ext
  intro t
  apply congrArg (Integral.quotientStalkIso hR hP hs x hπ n).inv
  change toTarget hR hP x hπ n (i := j) rfl
      (identify n _ (transitionStalk hπ ho n h (center hπ j x) t)) =
    toTarget hR hP x hπ n e (identify n _ t)
  rw [transitionStalk_apply]
  exact toTarget_transition hR hP x hπ ho n h _ rfl e _

variable [IsTateRing B]

def coconeMap (i : (Model π)ᵒᵈ) : (coefficients hπ ho n).F i ⟶
    (push ((projections hπ ho).p i)).obj (Integral.quotientSheaf hR hP hs π n) :=
  analyticMap hR hP hs hπ n (OrderDual.ofDual i)

theorem cocone_compat {i j : (Model π)ᵒᵈ} (e : i ≤ j) :
    HEq (compose _ _ ((coefficients hπ ho n).a e) (coconeMap hR hP hs hπ ho n j))
      (coconeMap hR hP hs hπ ho n i) :=
  GermMap.glue_comp_of_eq _ _ (transition_local hπ ho n e) _ _
    (analytic_local hR hP hs hπ n (OrderDual.ofDual j))
    (analytic_local hR hP hs hπ n (OrderDual.ofDual i))
    ((projections hπ ho).factor e) (analyticStalk_compat hR hP hs hπ ho n e)

theorem germ_lift :
    (coefficients hπ ho n).GermLift (coconeMap hR hP hs hπ ho n) := by
  intro x y
  let E := Integral.quotientStalkIso hR hP hs x hπ n
  obtain ⟨i, z, hz⟩ := toTarget_surjective hR hP x hπ n ho (E.hom y)
  obtain ⟨U, hx, s, hsz⟩ := section_surj n (center hπ i x) z
  refine ⟨OrderDual.toDual i, U, hx, s, (ConcreteCategory.bijective_of_isIso E.hom).1 ?_⟩
  exact (analyticMap_germ hR hP hs hπ n x U hx s).trans
    ((congrArg (toTarget hR hP x hπ n (i := i) rfl) hsz).trans hz)

omit [UniformSpace B] [IsTateRing B] [IsUniformAddGroup B] [CompleteSpace B] [T0Space B]
  [IsTopologicalRing B] in
theorem value_eq {U : Opens (Fibre i)} (s : sections n U)
    {y z : Fibre i} (h : y = z) (hz : z ∈ U) (hy : y ∈ U) :
    (h.symm ▸ s.val ⟨z, hz⟩ : Residue n y) = s.val ⟨y, hy⟩ := by
  subst z
  rfl

theorem germ_kernel :
    (coefficients hπ ho n).GermKernel (coconeMap hR hP hs hπ ho n) := by
  intro x k U hx s he
  let i := OrderDual.ofDual k
  have hz : toTarget hR hP x hπ n (i := i) rfl
      ((show sections n U from s).val ⟨center hπ i x, hx⟩) = 0 := by
    refine (analyticMap_germ hR hP hs hπ n x (i := i) U hx s).symm.trans ?_
    exact (congrArg (Integral.quotientStalkIso hR hP hs x hπ n).hom he).trans (map_zero _)
  obtain ⟨j, e, hj⟩ := toTarget_zero hR hP x hπ ho n (i := i) rfl _ hz
  refine ⟨OrderDual.toDual j, e, ?_⟩
  have hw := transition_center hπ ho e x
  have hw' : transition hπ ho e (center hπ j x) ∈ U := hw.symm ▸ hx
  apply (identify n (center hπ j x)).injective
  refine (identify_germ n (center hπ j x) (pullOpenSet hπ ho e U) hw'
    ((show sections n (pullOpenSet hπ ho e U) from
      ((coefficients hπ ho n).a (i := k) (j := OrderDual.toDual j) e).hom.app (op U) s))).trans ?_
  refine Eq.trans ?_ (map_zero (identify n (center hπ j x))).symm
  have ht : (show sections n (pullOpenSet hπ ho e U) from
      ((coefficients hπ ho n).a (i := k) (j := OrderDual.toDual j) e).hom.app (op U) s) =
      sectionTransition hπ ho n e U s := coefficients_section hπ ho n e U s
  refine (congrArg (fun t : sections n (pullOpenSet hπ ho e U) ↦ t.val
    ⟨center hπ j x, hw'⟩) ht).trans ?_
  exact (congrArg (transitionMod hπ ho n e (center hπ j x))
    (value_eq n (i := i) s hw hx hw').symm).trans (hj hw)

open scoped Classical

/-- The canonical map from the direct limit of the special-fibre groups to
analytic cohomology modulo a fixed power. -/
def comparison (q : ℕ) := assembled (coefficients hπ ho n).a (coconeMap hR hP hs hπ ho n)
  (projections hπ ho).factor (cocone_compat hR hP hs hπ ho n) q

theorem comparison_bijective (q : ℕ) : Function.Bijective (comparison hR hP hs hπ ho n q) := by
  obtain ⟨sur, ker⟩ := (coefficients hπ ho n).continuity
    (coconeMap hR hP hs hπ ho n) (cocone_compat hR hP hs hπ ho n)
    (germ_kernel hR hP hs hπ ho n) (germ_lift hR hP hs hπ ho n) q
  exact assembled_bijective _ _ (projections hπ ho).factor
    (cocone_compat hR hP hs hπ ho n) q sur ker

/-- Cohomology of the sheaf quotient as a direct limit, in every degree. -/
def comparisonEquiv (q : ℕ) :
    AddCommGroup.DirectLimit
      (fun i : (Model π)ᵒᵈ ↦ ((coefficients hπ ho n).F i).H q)
      (fun _ _ e ↦ whole _ ((coefficients hπ ho n).a e) q) ≃+
    (Integral.quotientSheaf hR hP hs π n).H q :=
  AddEquiv.ofBijective _ (comparison_bijective hR hP hs hπ ho n q)

theorem comparisonEquiv_of (q : ℕ) (i : Model π) (z : (additiveSheaf n i).H q) :
    comparisonEquiv hR hP hs hπ ho n q (AddCommGroup.DirectLimit.of
      (fun i : (Model π)ᵒᵈ ↦ ((coefficients hπ ho n).F i).H q)
      (fun _ _ e ↦ whole _ ((coefficients hπ ho n).a e) q) (OrderDual.toDual i) z) =
      whole _ (analyticMap hR hP hs hπ n i) q z :=
  assembled_of (coefficients hπ ho n).a (coconeMap hR hP hs hπ ho n)
    (projections hπ ho).factor (cocone_compat hR hP hs hπ ho n) q (OrderDual.toDual i) z

end ScottishThirtyNine.Charts.Center.Fibre
end
