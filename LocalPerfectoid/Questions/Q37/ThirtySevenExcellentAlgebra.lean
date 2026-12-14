module
public import Mathlib.RingTheory.Adjoin.FGBaseChange
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.Localization.Free
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.FiniteStability

/-!
# Excellence of fields, algebraic preliminaries

A prime defining a component after base change to an algebraic closure is
generated over a finite subextension. This gives a finite algebra followed
by a flat map. The finite algebra is flat over a dense open in the base.
-/

public section
open TensorProduct
open scoped nonZeroDivisors

namespace ScottishThirtySeven

variable {k A K : Type} [Field k] [CommRing A] [Field K] [Algebra k A] [Algebra k K]

/-- Descend the generators of a tensor-product ideal to a finite field extension. -/
theorem finite_descend [Algebra.IsIntegral k K] (P : Ideal (A ⊗[k] K)) (h : P.FG) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra A U) (_ : Module.Finite A U)
      (f : U →ₐ[A] (A ⊗[k] K)), f.Flat ∧
        (P.comap f.toRingHom).map f.toRingHom = P := by
  classical
  obtain ⟨s, hs⟩ := h
  choose supp hsupp using (fun x : A ⊗[k] K ↦ TensorProduct.exists_finset x)
  let t := s.biUnion (fun x ↦ (supp x).image Prod.snd)
  let E := IntermediateField.adjoin k (t : Set K)
  have : FiniteDimensional k E :=
    IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
  let f : A ⊗[k] E →ₐ[A] A ⊗[k] K := Algebra.TensorProduct.lTensor A E.val
  have hflat : E.val.Flat := by
    change RingHom.Flat (algebraMap E K)
    rw [RingHom.flat_algebraMap_iff]
    infer_instance
  refine ⟨A ⊗[k] E, inferInstance, inferInstance, inferInstance, f,
    RingHom.Flat.lTensor _ hflat, le_antisymm Ideal.map_comap_le ?_⟩
  have hm : (s : Set (A ⊗[k] K)) ⊆ P := hs ▸ Submodule.subset_span
  conv_lhs => rw [← hs]
  apply Submodule.span_le.mpr
  intro x hx
  have hxs : x ∈ s := hx
  have hx' : x ∈ f.range := by
    rw [hsupp x]
    apply Subalgebra.sum_mem
    intro y hy
    have hy' : y.2 ∈ E := IntermediateField.subset_adjoin k (t : Set K)
      (Finset.mem_biUnion.mpr ⟨x, hxs, Finset.mem_image_of_mem _ hy⟩)
    exact ⟨y.1 ⊗ₜ[k] (⟨y.2,hy'⟩ : E), by simp [f]⟩
  obtain ⟨z, rfl⟩ := hx'
  exact Ideal.mem_map_of_mem f.toRingHom (I := P.comap f.toRingHom) (x := z) (hm hx)

/-- A prime extended from a finite intermediate algebra yields a flat map of quotients. -/
theorem tower_aux {T U : Type} [CommRing T] [CommRing U]
    [Algebra A T] [Algebra A U] [Module.Finite A U]
    [Algebra U T] [IsScalarTower A U T] [Module.Flat U T]
    (P : Ideal T) (hP : P.IsPrime) (hP0 : P.under A = ⊥)
    (h : (P.under U).map (algebraMap U T) = P) :
    ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : Algebra A V)
      (_ : Module.Finite A V) (_ : Algebra V (T ⧸ P)) (_ : IsScalarTower A V (T ⧸ P)),
      (⊥ : Ideal V).under A = ⊥ ∧ (⊥ : Ideal (T ⧸ P)).under V = ⊥ ∧ Module.Flat V (T ⧸ P) := by
  let I := P.under U
  have hI : I.IsPrime := Ideal.comap_isPrime _ _
  have hI0 : I.under A = ⊥ := Ideal.under_under P |>.trans hP0
  have hV0 : (⊥ : Ideal (U ⧸ I)).under A = ⊥ := by
    ext x
    rw [Ideal.under_def, Ideal.mem_comap, IsScalarTower.algebraMap_apply A U,
      Ideal.Quotient.algebraMap_eq, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    change x ∈ I.under A ↔ _
    rw [hI0]
  have h' : I.map (algebraMap U T) = P := h
  have hcompl : (I.map (algebraMap U T)).under U = I := by rw [h']
  clear h hP hP0
  refine ⟨U ⧸ I, inferInstance, inferInstance, inferInstance, inferInstance, ?_⟩
  rw [← h']
  have ht : IsScalarTower A (U ⧸ I) (T ⧸ I.map (algebraMap U T)) := by
    apply IsScalarTower.of_algebraMap_eq'
    rw [IsScalarTower.algebraMap_eq A U (U ⧸ I), ← RingHom.comp_assoc,
      ← IsScalarTower.algebraMap_eq U (U ⧸ I), ← IsScalarTower.algebraMap_eq A U]
  refine ⟨inferInstance, ht, hV0, ?_, Module.Flat.of_linearEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I).toLinearEquiv⟩
  ext x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.under_def, Ideal.mem_comap, ← Ideal.Quotient.algebraMap_eq,
    ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply U T,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.algebraMap_eq, Ideal.mem_bot, Ideal.mem_bot,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.Quotient.eq_zero_iff_mem]
  change x ∈ (I.map (algebraMap U T)).under U ↔ _
  rw [hcompl]

/-- A finite algebra over a Noetherian domain is flat above a nonempty basic open. -/
theorem flat_generic {V : Type} [CommRing V] [Algebra A V] [IsDomain A] [IsNoetherianRing A]
    [Module.Finite A V] :
    ∃ a : A, a ≠ 0 ∧ ∀ (q : Ideal V) [q.IsPrime], algebraMap A V a ∉ q →
      Module.Flat A (Localization.AtPrime q) := by
  have := Module.finitePresentation_of_finite A V
  let : Field (Localization A⁰) := IsFractionRing.toField A
  obtain ⟨a, ha, hf, _⟩ := Module.FinitePresentation.exists_free_localizedModule_powers A⁰
    (LocalizedModule.mkLinearMap A⁰ V) (Localization A⁰)
  refine ⟨a, nonZeroDivisors.ne_zero ha, fun q _ haq => ?_⟩
  let S := Submonoid.powers a
  let T := S.map (algebraMap A V)
  let W := Localization T
  have hle : T ≤ q.primeCompl := by
    rw [Submonoid.map_le_iff_le_comap]
    exact Submonoid.powers_le.mpr haq
  have hWl : IsLocalizedModule S (IsScalarTower.toAlgHom A V W).toLinearMap :=
    isLocalizedModule_iff_isLocalization.mpr (inferInstance : IsLocalization T W)
  have he := IsLocalizedModule.iso S (IsScalarTower.toAlgHom A V W).toLinearMap
  have : Module.Flat A (LocalizedModule.Away a V) :=
    (Module.flat_iff_of_isLocalization (Localization S) S _).mp inferInstance
  have : Module.Flat A W := Module.Flat.of_linearEquiv he.symm
  let := IsLocalization.localizationAlgebraOfSubmonoidLe W
    (Localization.AtPrime q) _ _ hle
  have := IsLocalization.localization_isScalarTower_of_submonoid_le W
    (Localization.AtPrime q) _ _ hle
  have := IsLocalization.isLocalization_of_submonoid_le W
    (Localization.AtPrime q) _ _ hle
  have : Module.Flat W (Localization.AtPrime q) :=
    IsLocalization.flat _ (q.primeCompl.map (algebraMap V W))
  have : IsScalarTower A W (Localization.AtPrime q) :=
    IsScalarTower.to₁₃₄ A V W (Localization.AtPrime q)
  exact Module.Flat.trans A W _

end ScottishThirtySeven
