module

public import LocalPerfectoid.Questions.Q39.ZeroEvaluation
public import LocalPerfectoid.Questions.Q39.TupleEval
public import LocalPerfectoid.Questions.Q39.PairTest
public import LocalPerfectoid.Questions.Q39.LiftChart

/-! # Degree-zero compatibility of the model and adic comparisons

The same numerator equations hold on every active chart of a model
point. They give an integral value in its local ring before reduction.
The resulting model section maps to the reduction of the integral
analytic class. This argument does not require integral closedness of R.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre.Tuple

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory CategoryTheory.Limits
  TopologicalSpace Opposite Inverse

variable {B : Type} [CommRing B] {R : Subring B} {π : R} {i : Model π}
    {α : Type} [Fintype α] {f : α → R} (hfg : ideal f = i.I)
    (hf : Admissible f π)

omit [Fintype α] in
private theorem scalar_entry (z : closed f 1) {m : ℕ} {y : Cochains R α 1}
    (hy : ScottishThirtyNine.Charts.fraction f m y = z.val) (t : Fin 1 → α) (x : V hfg t) :
    x.val.scalar (den f t) ^ m * atPoint hfg t x ⟨z.val t, z.property.1.1 t⟩ =
      x.val.scalar (y t) := by
  have e : algebraMap R (chart f t) (den f t) ^ m *
      (⟨z.val t, z.property.1.1 t⟩ : chart f t) = algebraMap R _ (y t) := by
    apply Subtype.ext
    change algebraMap R (Loc f t) (den f t) ^ m * z.val t = algebraMap R _ (y t)
    rw [← ScottishThirtyNine.Charts.spec f m y t, hy]
  have h := congrArg (atPoint hfg t x) e
  rw [map_mul, map_pow, atPoint_base, atPoint_base] at h
  exact h

include hf in
/-- The value before reduction is independent of the active chart. -/
theorem atPoint_zero_eq (hp : IsUnit (π : B)) (z : closed f 1)
    (t u : Fin 1 → α) (x : Fibre i) (ht : x ∈ V hfg t) (hu : x ∈ V hfg u) :
    atPoint hfg t ⟨x, ht⟩ ⟨z.val t, z.property.1.1 t⟩ =
      atPoint hfg u ⟨x, hu⟩ ⟨z.val u, z.property.1.1 u⟩ := by
  obtain ⟨m, y, hy, he⟩ := Global.represents_value f hp hf z
  have eq : den f u ^ m * y t = den f t ^ m * y u := by
    apply Subtype.ext
    rw [Subring.coe_mul, Subring.coe_mul, Subring.coe_pow, Subring.coe_pow, he, he, mul_left_comm]
  have h := congrArg x.scalar eq
  rw [map_mul, map_mul, map_pow, map_pow] at h
  let a := atPoint hfg t ⟨x, ht⟩ ⟨z.val t, z.property.1.1 t⟩
  let b := atPoint hfg u ⟨x, hu⟩ ⟨z.val u, z.property.1.1 u⟩
  have ha : x.scalar (den f t) ^ m * a = x.scalar (y t) := scalar_entry hfg z hy t ⟨x, ht⟩
  have hb : x.scalar (den f u) ^ m * b = x.scalar (y u) := scalar_entry hfg z hy u ⟨x, hu⟩
  apply ((den_regular hfg u ⟨x, hu⟩).pow m).left
  apply ((den_regular hfg t ⟨x, ht⟩).pow m).left
  change x.scalar (den f t) ^ m * (x.scalar (den f u) ^ m * a) =
    x.scalar (den f t) ^ m * (x.scalar (den f u) ^ m * b)
  rw [hb, mul_left_comm, ha, h]

omit [Fintype α] in
private theorem cover_one (hU : ⨆ a, U hfg a = ⊤) (x : Fibre i) :
    ∃ t : Fin 1 → α, x ∈ V hfg t := by
  obtain ⟨a, ha⟩ := Opens.mem_iSup.mp (hU.ge (Opens.mem_top x))
  exact ⟨fun _ ↦ a, (mem hfg).mpr fun _ ↦ (mem_principal_one ..).mp ha⟩

include hf in
theorem zero_section (hp : IsUnit (π : B)) (n : ℕ) (hU : ⨆ a, U hfg a = ⊤)
    (z : closed f 1) :
    ∃ s : sections n (⊤ : Opens (Fibre i)), ∀ (t : Fin 1 → α) (x : V hfg t),
      s.val ⟨x.val, Opens.mem_top _⟩ =
        quotient n x.val (atPoint hfg t x ⟨z.val t, z.property.1.1 t⟩) := by
  choose t ht using cover_one hfg hU
  let w := fun x : (⊤ : Opens (Fibre i)) ↦ quotient n x.val
    (atPoint hfg (t x.val) ⟨x.val, ht x.val⟩ ⟨z.val _, z.property.1.1 _⟩)
  have hw (u : Fin 1 → α) (x : V hfg u) :
      w ⟨x.val, Opens.mem_top _⟩ =
        quotient n x.val (atPoint hfg u x ⟨z.val u, z.property.1.1 u⟩) :=
    congrArg (quotient n x.val) (atPoint_zero_eq hfg hf hp z _ _ _ (ht _) x.property)
  refine ⟨⟨w, ?_⟩, hw⟩
  intro x
  let u := t x.val
  let a : chart f u := ⟨z.val u, z.property.1.1 u⟩
  refine ⟨V hfg u, ht _, homOfLE le_top, first hfg u, ?_⟩
  have he : (fun y : V hfg u ↦ w ⟨y.val, Opens.mem_top _⟩) =
      fun y ↦ reducedPoint hfg u n y (Thick.reduce f π n u a) := funext (hw u)
  exact he.symm ▸ isFraction hfg u n (Thick.reduce f π n u a)

variable [LinearOrder α] (n : ℕ) (hb : ComponentsBijective hfg n) (hU : ⨆ a, U hfg a = ⊤)
    (hF : Leray.acyclic (X := TopCat.of (Fibre i)) (U hfg) (additiveSheaf n i))

include hf in
/-- Evaluation of the class of the reduced integral cocycle at a model point. -/
theorem iso_reduceClass_sections (hp : IsUnit (π : B)) (z : closed f 1)
    (t : Fin 1 → α) (x : V hfg t) :
    (show sections n (⊤ : Opens (Fibre i)) from
      Sheaf.H.equiv₀ (additiveSheaf n i) isTerminalTop
        ((iso hfg n hb).sheafEquiv hU hF 0 (Thick.reduceClass f π n 0 z))).val
          ⟨x.val, Opens.mem_top _⟩ =
        quotient n x.val (atPoint hfg t x ⟨z.val t, z.property.1.1 t⟩) := by
  obtain ⟨s, hs⟩ := zero_section hfg hf hp n hU z
  have he : Sheaf.H.equiv₀ (additiveSheaf n i) isTerminalTop
      ((iso hfg n hb).sheafEquiv hU hF 0 (Thick.reduceClass f π n 0 z)) = s := by
    refine (iso hfg n hb).degree_zero hU hF (Thick.reduceCycles f π n 0 z) s ?_
    intro v
    change restrict n (isTerminalTop.from (V hfg v)) s =
      component hfg v n (Thick.reduce f π n v ⟨z.val v, z.property.1.1 v⟩)
    apply Subtype.ext
    funext w
    exact hs v w
  exact (congrArg (fun a : sections n (⊤ : Opens (Fibre i)) ↦ a.val
    ⟨x.val, Opens.mem_top _⟩) he).trans (hs t x)

variable [Nonempty α] [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B] [CompleteSpace B]
  [T0Space B]
    {P : PairOfDefinition B} (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a)
    (hP : P.ringOfDefinition ≤ R) (hs : (Integral.sections P R).IsSheaf)
    (hπ : IsPseudoUniformizer (π : B))

/-- Reduction in degree zero commutes with the map from model cohomology
to adic cohomology, for every admissible stage. -/
theorem whole_reduceClass (z : closed f 1) :
    whole _ (analyticMap hR hP hs hπ n i) 0
        ((iso hfg n hb).sheafEquiv hU hF 0 (Thick.reduceClass f π n 0 z)) =
      Sheaf.H.map (Integral.reduce hR hP hs (π ^ n)) 0
        (Integral.toZero hR hP hs hπ f hf z) := by
  let s : sections n (⊤ : Opens (Fibre i)) := Sheaf.H.equiv₀ (additiveSheaf n i) isTerminalTop
    ((iso hfg n hb).sheafEquiv hU hF 0 (Thick.reduceClass f π n 0 z))
  apply (Sheaf.H.equiv₀ (Integral.quotientSheaf hR hP hs π n) isTerminalTop).injective
  refine (whole_sections _ (analyticMap hR hP hs hπ n i) _).trans ?_
  apply GermMap.section_ext (X := TopCat.of ↥(spa R)) (Integral.quotientSheaf hR hP hs π n) ⊤
  intro x hx
  apply (ConcreteCategory.bijective_of_isIso (Integral.quotientStalkIso hR hP hs x hπ n).hom).1
  refine (analyticMap_germ hR hP hs hπ n x ⊤ hx s).trans ?_
  obtain ⟨t, ht⟩ := cover_one hfg hU (center hπ i x)
  let y : V hfg t := ⟨center hπ i x, ht⟩
  refine (congrArg (toTarget hR hP x hπ (i := i) n rfl)
    (iso_reduceClass_sections hfg hf n hb hU hF hπ.isUnit z t y)).trans ?_
  have hx' : x.val.valuation ↑(den f t) ≠ 0 := by
    have hd := (active_center hπ i x (gen hfg (t 0))).mp ((mem hfg).mp ht 0)
    have he : den f t = (gen hfg (t 0)).val := by simp [den, gen]
    rw [he]
    exact hd.1
  let φ := (toPlus hR hP x hπ (i := i) rfl).comp (atPoint hfg t y)
  have hφ (a : R) : φ (algebraMap R (chart f t) a) = plusBase hR hP x hπ a := by
    unfold φ
    rw [RingHom.comp_apply, atPoint_base]
    exact toPlus_base hR hP x hπ (i := i) rfl a
  exact (Integral.toZero_reduce_germ_eval hR hP hs x hπ f hf z n t hx' φ hφ).symm

end ScottishThirtyNine.Charts.Center.Fibre.Tuple
end
