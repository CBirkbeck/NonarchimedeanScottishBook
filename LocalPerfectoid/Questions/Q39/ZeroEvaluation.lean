module

public import LocalPerfectoid.Questions.Q39.DegreeZero
public import LocalPerfectoid.Questions.Q39.Quotient

/-! # Degree-zero chart functions at analytic stalks

The global integral lift agrees with evaluation of each chart entry
on its own domain. All denominators are cleared in the analytic stalk
before passing to the quotient sheaf.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Integral

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory CategoryTheory.Limits
  TopologicalSpace Opposite

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (sections P R).IsSheaf) (x : spa R) {π : R}
  (hπ : IsPseudoUniformizer (π : B)) {α : Type} [Fintype α] [Nonempty α]
  (f : α → R) (hf : Admissible f π) (z : closed f 1)

theorem toZero_ambient_germ :
    Center.ambient hR hP x
      ((presentationLimitPlusPresheaf hR hP).germ ⊤ x (Opens.mem_top x)
        (Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop (toZero hR hP hs hπ f hf z))) =
      Center.base hR x P (Global.value f hπ.isUnit hf z) := by
  have h := TopCat.Presheaf.stalkFunctor_map_germ_apply ⊤ x (Opens.mem_top x)
    (presentationLimitPlusPresheafι hR hP)
    (Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop (toZero hR hP hs hπ f hf z))
  refine h.trans ?_
  change (sections P R).germ ⊤ x (Opens.mem_top x) (incl hR hP ⊤
    (Sheaf.H.equiv₀ _ isTerminalTop (toZero hR hP hs hπ f hf z))) = _
  rw [← zero_coe]
  change (sections P R).germ ⊤ x (Opens.mem_top x)
    ((zeroEquiv hR hP hs) ((zeroEquiv hR hP hs).symm (Global.toGlobal hR hP hπ f hf z))).val = _
  rw [AddEquiv.apply_symm_apply]
  have he := germ_scalar hR x P ⊤ (Opens.mem_top x) (Global.value f hπ.isUnit hf z)
  rw [scalar, TopCat.Presheaf.germ_res_apply] at he
  exact he

/-- Every evaluation respecting the scalars has the prescribed germ.
In particular it is enough to evaluate in an intermediate local ring. -/
theorem toZero_germ_eval (t : Fin 1 → α) (hx : x.val.valuation ↑(den f t) ≠ 0)
    (φ : chart f t →+* Center.PlusStalk hR hP x)
    (hφ : ∀ a, φ (algebraMap R (chart f t) a) = Center.plusBase hR hP x hπ a) :
    (presentationLimitPlusPresheaf hR hP).germ ⊤ x (Opens.mem_top x)
      (Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop (toZero hR hP hs hπ f hf z)) =
        φ ⟨z.val t, z.property.1.1 t⟩ := by
  obtain ⟨m, y, hy, he⟩ := Global.represents_value f hπ.isUnit hf z
  let u : chart f t := ⟨z.val t, z.property.1.1 t⟩
  have hu : algebraMap R (chart f t) (den f t) ^ m * u = algebraMap R _ (y t) := by
    apply Subtype.ext
    change algebraMap R (Loc f t) (den f t) ^ m * z.val t = algebraMap R _ (y t)
    rw [← spec f m y t, hy]
  have H := congrArg (Center.ambient hR hP x) (congrArg φ hu)
  rw [map_mul, map_pow, hφ, hφ, map_mul, map_pow, Center.ambient_plusBase,
    Center.ambient_plusBase, he, map_mul, map_pow] at H
  apply Center.ambient_injective hR hP x
  rw [toZero_ambient_germ]
  exact ((Center.base_unit hR hP x _ hx).pow m).mul_right_inj.mp H.symm

theorem toZero_germ (a : α) (hx : x ∈ Center.domain (ideal f) (f a)) :
    (presentationLimitPlusPresheaf hR hP).germ ⊤ x (Opens.mem_top x)
      (Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop (toZero hR hP hs hπ f hf z)) =
        Center.chartPlus hR hP x hπ (den_mem f (fun _ : Fin 1 ↦ a))
          (by simpa [den] using hx) ⟨z.val _, z.property.1.1 _⟩ := by
  let t := fun _ : Fin 1 ↦ a
  have ht : x ∈ Center.domain (ideal f ^ 1) (den f t) := by simpa [t, den] using hx
  exact toZero_germ_eval hR hP hs x hπ f hf z t ht.1 _
    (Center.chartPlus_base hR hP x hπ (den_mem f t) ht)

/-- Reduction of the degree-zero class, computed by the same chart
evaluation followed by the quotient of the integral stalk. -/
theorem toZero_reduce_germ_eval (n : ℕ) (t : Fin 1 → α)
    (hx : x.val.valuation ↑(den f t) ≠ 0)
    (φ : chart f t →+* Center.PlusStalk hR hP x)
    (hφ : ∀ a, φ (algebraMap R (chart f t) a) = Center.plusBase hR hP x hπ a) :
    (quotientStalkIso hR hP hs x hπ n).hom
      (TopCat.Presheaf.germ (X := TopCat.of ↥(spa R))
        (quotientSheaf hR hP hs π n).obj ⊤ x (Opens.mem_top x)
        (Sheaf.H.equiv₀ (quotientSheaf hR hP hs π n) isTerminalTop
          (Sheaf.H.map (cokernel.π (mult hR hP hs (π ^ n))) 0 (toZero hR hP hs hπ f hf z)))) =
      Ideal.Quotient.mk (Ideal.span {Center.plusBase hR hP x hπ π ^ n})
        (φ ⟨z.val t, z.property.1.1 t⟩) := by
  let s := Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop (toZero hR hP hs hπ f hf z)
  have e := TopCat.Presheaf.stalkFunctor_map_germ_apply (X := TopCat.of ↥(spa R))
    (C := AddCommGrpCat) (F := plusSections hR hP hs) ⊤ x (Opens.mem_top x)
    (cokernel.π (mult hR hP hs (π ^ n))).hom s
  erw [← Sheaf.H.equiv₀_naturality]
  refine (congrArg (quotientStalkIso hR hP hs x hπ n).hom e.symm).trans ?_
  exact (quotientStalkIso_germ hR hP hs x hπ n ⊤ (Opens.mem_top x) s).trans
    (congrArg (Ideal.Quotient.mk _) (toZero_germ_eval hR hP hs x hπ f hf z t hx φ hφ))

theorem toZero_reduce_germ (n : ℕ) (a : α) (hx : x ∈ Center.domain (ideal f) (f a)) :
    (quotientStalkIso hR hP hs x hπ n).hom
      (TopCat.Presheaf.germ (X := TopCat.of ↥(spa R))
        (quotientSheaf hR hP hs π n).obj ⊤ x (Opens.mem_top x)
        (Sheaf.H.equiv₀ (quotientSheaf hR hP hs π n) isTerminalTop
          (Sheaf.H.map (cokernel.π (mult hR hP hs (π ^ n))) 0 (toZero hR hP hs hπ f hf z)))) =
      Ideal.Quotient.mk (Ideal.span {Center.plusBase hR hP x hπ π ^ n})
        (Center.chartPlus hR hP x hπ (den_mem f (fun _ : Fin 1 ↦ a))
          (by simpa [den] using hx) ⟨z.val _, z.property.1.1 _⟩) := by
  let t := fun _ : Fin 1 ↦ a
  have ht : x ∈ Center.domain (ideal f ^ 1) (den f t) := by simpa [t, den] using hx
  exact toZero_reduce_germ_eval hR hP hs x hπ f hf z n t ht.1 _
    (Center.chartPlus_base hR hP x hπ (den_mem f t) ht)

end ScottishThirtyNine.Charts.Integral
end
