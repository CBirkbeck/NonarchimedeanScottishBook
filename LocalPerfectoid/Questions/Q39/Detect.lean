module

public import LocalPerfectoid.Questions.Q39.Residue
public import LocalPerfectoid.Questions.Q39.Transition

/-! # Representation and detection at the centers

A new chart with three generators suffices both to lift a germ and to
detect vanishing of a germ by a product refinement.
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

variable (ho : IsOpen (R : Set B)) (n : ℕ)

theorem toTarget_transition (h : j ≤ i) (y : Fibre j) (hy : center hπ j x = y)
    (hz : center hπ i x = transition hπ ho h y) (z : Residue n (transition hπ ho h y)) :
    toTarget hR hP x hπ n hy (transitionMod hπ ho n h y z) =
      toTarget hR hP x hπ n hz z := by
  obtain ⟨a, rfl⟩ := quotient_surjective n _ z
  have e : (toPlus hR hP x hπ hy).comp (transitionAt hπ ho h y) = toPlus hR hP x hπ hz := by
    apply toPlus_unique
    intro r
    rw [RingHom.comp_apply, transitionAt_scalar, toPlus_base]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun e a)

def triple (f : Fin 3 → R) (hf : Admissible f π) : Model π :=
  ⟨ideal f, Submodule.fg_span (Set.finite_range f), hf⟩

theorem toTarget_surjective (ho : IsOpen (R : Set B)) (u : Stage.Target hR hP x hπ n) :
    ∃ (i : Model π) (z : Residue n (center hπ i x)), toTarget hR hP x hπ n rfl z = u := by
  obtain ⟨f, hf, hx, z, rfl⟩ := chart_mod_surjective hR hP x hπ ho n u
  let d : (triple f hf).I := ⟨f 0, Ideal.subset_span (Set.mem_range_self _)⟩
  have ha := (active_center hπ (triple f hf) x d).mpr hx
  exact ⟨triple f hf, atMod n ha z, toTarget_chart hR hP x hπ n rfl ha z⟩

/-- The product with one three-generator blowup detects vanishing. -/
theorem toTarget_zero {y : Fibre i} (hy : center hπ i x = y)
    (z : Residue n y) (hz : toTarget hR hP x hπ n hy z = 0) :
    ∃ (j : Model π) (e : j ≤ i), ∀ hw : transition hπ ho e (center hπ j x) = y,
        transitionMod hπ ho n e (center hπ j x) (hw.symm ▸ z) = 0 := by
  obtain ⟨u, rfl⟩ := quotient_surjective n y z
  obtain ⟨⟨a, b⟩, he⟩ := IsLocalization.surj y.prime.asIdeal.primeCompl u
  have hb : y ∈ principal y.pivot b.val := ⟨_, y.coord_pivot, b.property⟩
  have he' : quotient n y u * atMod n (active hb) b.val = atMod n (active hb) a := by
    change quotient n y u * quotient n y (eval _ b.val) = quotient n y (eval _ a)
    rw [eval_pivot, ← map_mul, he]
  have az := congrArg (toTarget hR hP x hπ n hy) he'
  rw [map_mul, hz, zero_mul, toTarget_chart] at az
  obtain ⟨f, hf, hx, hd⟩ := (chart_dvd_iff hR hP x hπ y.pivot.property
    (active_mem x hπ hy (active hb)) a n).mp
    (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp az.symm))
  let j := triple f hf
  let c : j.I := ⟨f 0, Ideal.subset_span (Set.mem_range_self _)⟩
  let w := center hπ (i * j) x
  have hp : (w.coord (Model.pair y.pivot c)).isSome := by
    apply (active_center hπ (i * j) x (Model.pair y.pivot c)).mpr
    change x ∈ ((i.chart y.pivot).prod (j.chart c)).U
    rw [Index.U_prod]
    exact ⟨active_mem x hπ hy (active hb), hx⟩
  let e := Model.le_left i j
  refine ⟨i * j, e, ?_⟩
  intro hw
  clear hz az hy
  subst y
  let d := (transition hπ ho e w).pivot
  apply ((unit_atMod n hb).map (transitionMod hπ ho n e w)).mul_right_cancel
  rw [zero_mul, ← map_mul, he', transitionMod_eval hπ ho n e w (active hb) hp
    (left d.property c.property)]
  obtain ⟨r, hr⟩ := hd
  erw [hr, map_mul, map_pow, atMod_base, ← map_pow, scalar_zero, zero_mul]

end ScottishThirtyNine.Charts.Center.Fibre
end
