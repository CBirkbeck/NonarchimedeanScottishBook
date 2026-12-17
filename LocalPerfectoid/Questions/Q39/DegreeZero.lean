module

public import LocalPerfectoid.Questions.Q39.Torsion

/-! # The comparison in degree zero with ordinary sheaf cohomology -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Integral
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory TopologicalSpace Opposite
  Global

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (sections P R).IsSheaf) {π : R}

def zeroEquiv : H hR hP hs 0 ≃+ presentationLimitPlusSubring hR hP ⊤ :=
  (Sheaf.H.equiv₀ (plusSheaf hR hP hs) Limits.isTerminalTop).trans
    (eqToIso (presentationLimitPlusPresheaf_obj hR hP (op ⊤))).commRingCatIsoToRingEquiv.toAddEquiv

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] in
theorem zero_coe (x : H hR hP hs 0) :
    (zeroEquiv hR hP hs x).val = incl hR hP ⊤
      (Sheaf.H.equiv₀ (plusSheaf hR hP hs) Limits.isTerminalTop x) := by
  rw [incl, presentationLimitPlusPresheafι_app]
  rfl

theorem zero_smul (r : R) (x : H hR hP hs 0) :
    (zeroEquiv hR hP hs (r • x)).val = globalMap P R r * (zeroEquiv hR hP hs x).val := by
  rw [zero_coe, zero_coe]
  change incl hR hP ⊤ (Sheaf.H.equiv₀ _ Limits.isTerminalTop
    (Sheaf.H.map (mult hR hP hs r) 0 x)) = _
  erw [← Sheaf.H.equiv₀_naturality, mult_apply, scalar]
  have he : (homOfLE (le_top : (⊤ : Opens ↥(spa R)) ≤ ⊤)).op = 𝟙 _ :=
    Subsingleton.elim _ _
  erw [he, CategoryTheory.Functor.map_id, CommRingCat.id_apply]

variable (hπ : IsPseudoUniformizer (π : B)) {α β : Type}
  [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : α → R) (hf : Admissible f π)

def toZero : closed f 1 →ₗ[R] H hR hP hs 0 where
  toFun z := (zeroEquiv hR hP hs).symm (toGlobal hR hP hπ f hf z)
  map_add' _ _ := by rw [map_add, map_add]
  map_smul' r z := by
    apply (zeroEquiv hR hP hs).injective
    apply Subtype.ext
    rw [RingHom.id_apply, zero_smul, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply,
      toGlobal_smul]

theorem toZero_injective : Function.Injective (toZero hR hP hs hπ f hf) :=
  (zeroEquiv hR hP hs).symm.injective.comp (toGlobal_injective hR hP hπ f hf)

theorem toZero_natural (h : β → R) (hg : Admissible (combine f h) π) (z : closed f 1) :
    toZero hR hP hs hπ (combine f h) hg ⟨_, restrict_closed f h z⟩ =
      toZero hR hP hs hπ f hf z :=
  congrArg (zeroEquiv hR hP hs).symm (toGlobal_natural hR hP hπ f hf h hg z)

theorem toZero_surjective (s : H hR hP hs 0) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (g : ι → R) (hg : Admissible g π)
      (x : cycles g 1 1), toZero hR hP hs hπ g hg (realize g 1 1 x) = s := by
  obtain ⟨ι, hi, hn, g, hg, x, hx⟩ := toGlobal_surjective hR hP hπ (zeroEquiv hR hP hs s)
  exact ⟨ι, hi, hn, g, hg, x, (zeroEquiv hR hP hs).symm_apply_eq.mpr hx⟩

end ScottishThirtyNine.Charts.Integral
end
