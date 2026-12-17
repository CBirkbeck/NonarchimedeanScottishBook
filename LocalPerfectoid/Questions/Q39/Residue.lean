module

public import LocalPerfectoid.Questions.Q39.ModelSheaf
public import LocalPerfectoid.Questions.Q39.Quotient

/-! # Evaluation of the local rings on the special fibres

The evaluation is first defined on the local ring for a chosen chart.
Uniqueness on every active chart follows from cancellation in the analytic
stalk, before reduction.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre
open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.ValuationSpectrum
universe v

variable {B : Type v} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (x : spa R) {π : R} (hπ : IsPseudoUniformizer (π : B)) {i j : Model π}

omit [TopologicalSpace B] [IsTopologicalRing B] in
theorem pivot_active (i : Model π) (y : Fibre i) : (y.coord y.pivot).isSome :=
  Option.isSome_iff_exists.mpr ⟨_, y.coord_pivot⟩

omit [IsTopologicalRing B] in
theorem active_mem {y : Fibre i} (hy : center hπ i x = y)
    {d : i.I} (hd : (y.coord d).isSome) : x ∈ domain i.I d.val :=
  (active_center hπ i x d).mp (hy.symm ▸ hd)

theorem map_unit {y : Fibre i} (hy : center hπ i x = y)
    {d : i.I} {z : C d} (hz : y ∈ principal d z) :
    IsUnit (chartPlus hR hP x hπ d.property (active_mem x hπ hy (active hz)) z) := by
  obtain ⟨p, hp, hz⟩ := hz
  obtain ⟨hx, rfl⟩ := (coord_center hπ i x d p).mp (by rw [hy]; exact hp)
  exact chartPlus_unit hR hP x hπ d.property hx ⟨z, hz⟩

def toPlus {y : Fibre i} (hy : center hπ i x = y) : At y →+* PlusStalk hR hP x :=
  IsLocalization.lift (M := y.prime.asIdeal.primeCompl) (g :=
    chartPlus hR hP x hπ y.pivot.property (active_mem x hπ hy (pivot_active i y)))
    (fun z ↦ map_unit hR hP x hπ hy (d := y.pivot) (z := z.val) ⟨_, y.coord_pivot, z.property⟩)

theorem toPlus_base {y : Fibre i} (hy : center hπ i x = y) (a : R) :
    toPlus hR hP x hπ hy (y.scalar a) = plusBase hR hP x hπ a := by
  unfold scalar toPlus
  rw [RingHom.comp_apply, IsLocalization.lift_eq, chartPlus_base]

theorem eval_unique {y : Fibre i} (hy : center hπ i x = y)
    (φ : At y →+* PlusStalk hR hP x)
    (hφ : ∀ a, φ (y.scalar a) = plusBase hR hP x hπ a)
    {d : i.I} (hd : (y.coord d).isSome) (z : C d) :
    φ (eval hd z) = chartPlus hR hP x hπ d.property (active_mem x hπ hy hd) z := by
  apply ambient_injective hR hP x
  have hx := active_mem x hπ hy hd
  obtain ⟨m, a, _, e⟩ := (Ideal.mem_affineBlowup_iff d.property).mp z.property
  have eq : algebraMap R (C d) d.val ^ m * z = algebraMap R _ a := Subtype.ext e
  apply (base_unit hR hP x (d.val ^ m : R)
    (by rw [Subring.coe_pow, map_pow]; exact pow_ne_zero _ hx.1)).mul_left_inj.mp
  rw [ambient_chartPlus, chartAmbient_fraction hR hP x hx z e, Subring.coe_pow, map_pow,
    mul_comm, ← ambient_plusBase hR hP x hπ, ← hφ, ← eval_base hd, ← map_pow, ← map_mul,
    ← map_pow, ← map_mul, ← map_pow, ← map_mul, eq, eval_base, hφ, ambient_plusBase]

theorem toPlus_unique {y : Fibre i} (hy : center hπ i x = y)
    (φ : At y →+* PlusStalk hR hP x)
    (hφ : ∀ a, φ (y.scalar a) = plusBase hR hP x hπ a) :
    φ = toPlus hR hP x hπ hy := by
  apply IsLocalization.ringHom_ext y.prime.asIdeal.primeCompl
  apply RingHom.ext
  intro z
  rw [RingHom.comp_apply, RingHom.comp_apply, ← eval_pivot y (pivot_active i y),
    eval_unique hR hP x hπ hy φ hφ,
    eval_unique hR hP x hπ hy _ (toPlus_base hR hP x hπ hy)]

variable (n : ℕ)

def toTarget {y : Fibre i} (hy : center hπ i x = y) :
    Residue n y →+* Stage.Target hR hP x hπ n :=
  Ideal.quotientMap _ (toPlus hR hP x hπ hy) (by
    rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_pow, toPlus_base]
    exact Ideal.subset_span (Set.mem_singleton _))

theorem toTarget_chart {y : Fibre i} (hy : center hπ i x = y)
    {d : i.I} (hd : (y.coord d).isSome) (z : C d) :
    toTarget hR hP x hπ n hy (atMod n hd z) = Ideal.Quotient.mk _
      (chartPlus hR hP x hπ d.property (active_mem x hπ hy hd) z) :=
  congrArg (Ideal.Quotient.mk _) (eval_unique hR hP x hπ hy _ (toPlus_base hR hP x hπ hy) hd z)

end ScottishThirtyNine.Charts.Center.Fibre
end
