module

public import LocalPerfectoid.Questions.Q39.Quotient

/-!
# Representing chart functions by integral analytic sections

Write a chart function with denominator a power of the distinguished
element. The equation after clearing denominators holds in the integral
stalk and hence locally. The denominator can be cancelled in each
ambient analytic stalk on the chart, and the integral stalk injects
there. The same argument with the equation for an inverse treats local
fractions whose denominator is a unit in the integral stalk.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts.Center

open CategoryTheory TopologicalSpace TauCeti.Huber TauCeti.ValuationSpectrum

universe u
variable {B : Type u} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (x : spa R) {π : R} (hπ : IsPseudoUniformizer (π : B))
  {I : Ideal R} {d : R}

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
private theorem equal_near {W : Opens ↥(spa R)} (hx : x ∈ W)
    (s t : Integral.Plus hR hP W)
    (h : (presentationLimitPlusPresheaf hR hP).germ W x hx s =
      (presentationLimitPlusPresheaf hR hP).germ W x hx t) :
    ∃ (V : Opens ↥(spa R)) (_ : x ∈ V) (e : V ≤ W), ∀ y (hy : y ∈ V),
      (presentationLimitPlusPresheaf hR hP).germ W y (e hy) s =
        (presentationLimitPlusPresheaf hR hP).germ W y (e hy) t := by
  let F := presentationLimitPlusPresheaf hR hP
  obtain ⟨V, hxV, i, j, he⟩ := F.germ_eq x hx hx s t h
  refine ⟨V, hxV, i.le, fun y hy ↦ ?_⟩
  exact (F.germ_res_apply i y hy s).symm.trans
    ((congrArg (F.germ V y hy) he).trans (F.germ_res_apply j y hy t))

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsTopologicalRing B] in
private theorem open_of_fg (hfg : I.FG) (d : R) : IsOpen (domain I d) := by
  obtain ⟨s, hs, e⟩ := Submodule.fg_def.mp hfg
  let _ := hs.fintype
  have ha : ideal (Subtype.val : s → R) = I := by rw [ideal, Subtype.range_val]; exact e
  rw [← ha]
  exact open_domain _ _

/-- Each algebraic chart function is represented locally on the entire
chart domain. No division by a nonunit in an integral stalk is used. -/
theorem chartPlus_section (hfg : I.FG) (hd : d ∈ I) (hx : x ∈ domain I d) (a : Ring I d) :
    ∃ (U : Opens ↥(spa R)) (_ : x ∈ U) (hu : (U : Set _) ⊆ domain I d)
      (z : Integral.Plus hR hP U), ∀ y (hy : y ∈ U),
      (presentationLimitPlusPresheaf hR hP).germ U y hy z = chartPlus hR hP y hπ hd (hu hy) a := by
  let F := presentationLimitPlusPresheaf hR hP
  obtain ⟨n, r, _, e⟩ := (Ideal.mem_affineBlowup_iff hd).mp a.property
  have ha : algebraMap R (Ring I d) (d ^ n) * a = algebraMap R _ r := by
    rw [map_pow]
    exact Subtype.ext e
  let O : Opens ↥(spa R) := ⟨domain I d, open_of_fg hfg d⟩
  obtain ⟨W, hwo, hxW, z, hz⟩ := F.exists_le_germ_eq (chartPlus hR hP x hπ hd hx a)
    (show x ∈ O from hx)
  let c (b : R) : Integral.Plus hR hP W :=
    Integral.intoPlus hR hP W _ (Integral.scalar_mem hR hP W b)
  have hc (b : R) (y : spa R) (hy : y ∈ W) :
      F.germ W y hy (c b) = plusBase hR hP y hπ b :=
    Integral.plusGerm_scalar hR hP y hπ W hy b
  have he : F.germ W x hxW (c (d ^ n) * z) = F.germ W x hxW (c r) := by
    rw [map_mul, hc, hz, hc, ← chartPlus_base hR hP x hπ hd hx,
      ← chartPlus_base hR hP x hπ hd hx, ← map_mul, ha]
  obtain ⟨U, hxU, g, hg⟩ := equal_near hR hP x hxW _ _ he
  refine ⟨U, hxU, g.trans hwo, F.map (homOfLE g).op z, fun y hy ↦ ?_⟩
  have h := hg y hy
  have hyO : y ∈ domain I d := hwo (g hy)
  change F.germ W y _ _ = F.germ W y _ _ at h
  rw [map_mul, hc, hc] at h
  rw [TopCat.Presheaf.germ_res_apply]
  apply ambient_injective hR hP y
  apply (base_unit hR hP y (d ^ n : R)
    (by rw [Subring.coe_pow, map_pow]; exact pow_ne_zero _ hyO.1)).mul_right_inj.mp
  rw [ambient_chartPlus, ← ambient_plusBase hR hP y hπ, ← map_mul, h, ambient_plusBase,
    ambient_plusBase, mul_comm, chartAmbient_fraction hR hP y hyO a e]

/-- A single integral analytic section represents a chart fraction on
a neighbourhood of every point where its denominator is a unit in the
integral stalk. The denominator stays a unit throughout the neighbourhood. -/
theorem chartPlus_fraction_section (hfg : I.FG) (hd : d ∈ I) (hx : x ∈ domain I d)
    (a b : Ring I d) (hb : IsUnit (chartPlus hR hP x hπ hd hx b)) :
    ∃ (U : Opens ↥(spa R)) (_ : x ∈ U) (hu : (U : Set _) ⊆ domain I d)
      (z : Integral.Plus hR hP U), ∀ y (hy : y ∈ U),
      IsUnit (chartPlus hR hP y hπ hd (hu hy) b) ∧
        (presentationLimitPlusPresheaf hR hP).germ U y hy z * chartPlus hR hP y hπ hd (hu hy) b =
          chartPlus hR hP y hπ hd (hu hy) a := by
  let F := presentationLimitPlusPresheaf hR hP
  obtain ⟨A, hxA, hA, s, hs⟩ := chartPlus_section hR hP x hπ hfg hd hx a
  obtain ⟨B', hxB, hB, t, ht⟩ := chartPlus_section hR hP x hπ hfg hd hx b
  obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hb
  obtain ⟨W, hwAB, hxW, v, hv⟩ := F.exists_le_germ_eq w
    (show x ∈ A ⊓ B' from ⟨hxA, hxB⟩)
  let i := homOfLE (hwAB.trans (inf_le_left : A ⊓ B' ≤ A))
  let j := homOfLE (hwAB.trans (inf_le_right : A ⊓ B' ≤ B'))
  have he : F.germ W x hxW (F.map j.op t * v) = F.germ W x hxW 1 := by
    rw [map_mul, map_one, TopCat.Presheaf.germ_res_apply, hv, ht]
    exact hw
  obtain ⟨U, hxU, g, hg⟩ := equal_near hR hP x hxW _ _ he
  refine ⟨U, hxU, fun _ hy ↦ hB (j.le (g hy)), F.map (homOfLE g).op (F.map i.op s * v),
    fun y hy ↦ ?_⟩
  have h := hg y hy
  rw [map_mul, map_one, TopCat.Presheaf.germ_res_apply, ht] at h
  refine ⟨isUnit_iff_exists_inv.mpr ⟨_, h⟩, ?_⟩
  rw [TopCat.Presheaf.germ_res_apply, map_mul, TopCat.Presheaf.germ_res_apply,
    hs, mul_assoc, mul_comm _ (chartPlus _ _ _ _ _ _ b), h, mul_one]

end ScottishThirtyNine.Charts.Center
end
