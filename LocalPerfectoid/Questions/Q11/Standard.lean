module
import TauCeti.RingTheory.Affinoid.QuotientNorm
public import TauCeti.AlgebraicGeometry.Rigid.Affinoid.StandardCover
import TauCeti.Algebra.Category.Grp.IsSheafFor
public import TauCeti.RingTheory.Affinoid.Subdomain.Rational.Basis

/-! # Degree-zero Tate gluing on standard covers of affinoid subdomains -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti AffinoidSubdomain CategoryTheory CategoryTheory.Limits Opposite TauCeti.CategoryTheory

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
    {T : Finset A}

variable (K) in
def MaximalAt (T : Finset A) (t : A) (x : MaximalSpectrum A) : Prop :=
  pointNorm K x t ≠ 0 ∧ ∀ a ∈ T, pointNorm K x a ≤ pointNorm K x t

theorem standard_domains (h : Ideal.span (T : Set A) = ⊤) :
    ∃ U : ↥T → AffinoidSubdomain K A, ∀ t x, x ∈ U t ↔ MaximalAt K T t x := by
  let _ := hA.out.residueNormedCommRing
  let _ := hA.out.residueNormedAlgebra
  have := hA.out.isUltrametricDist_residueNormedCommRing
  have := hA.out.completeSpace_residueNormedCommRing
  let f := fun i : Fin T.card ↦ (T.equivFin.symm i).val
  have hspan (t : ↥T) : Ideal.span (insert t.val (Set.range f)) = ⊤ := by
    apply top_unique
    rw [← h]
    apply Ideal.span_mono
    intro a ha
    exact Set.mem_insert_of_mem _ ⟨T.equivFin ⟨a, ha⟩, by simp [f]⟩
  refine ⟨fun t ↦ ofMap (RationalFraction.isAffinoidSubdomainMap hA.out (hspan t)), ?_⟩
  intro t x
  rw [mem_ofMap, mem_rationalDomain]
  refine and_congr_right fun _ ↦ ⟨fun h a ha ↦ ?_, fun h i ↦ h _ (T.equivFin.symm i).property⟩
  simpa [f] using h (T.equivFin ⟨a, ha⟩)

theorem standard_glue (ht : T.Nonempty) (h : Ideal.span (T : Set A) = ⊤)
    (U : ↥T → AffinoidSubdomain K A) (hu : ∀ t x, x ∈ U t ↔ MaximalAt K T t x)
    (s : ∀ i, (U i).sections)
    (hs : ∀ i j (V : AffinoidSubdomain K A) (hi : V ≤ U i) (hj : V ≤ U j),
      restrict hi (s i) = restrict hj (s j)) :
    ∃ a : A, ∀ i, (U i).toSections a = s i := by
  let _ := hA.out.residueNormedCommRing
  let _ := hA.out.residueNormedAlgebra
  have := hA.out.isUltrametricDist_residueNormedCommRing
  have := hA.out.completeSpace_residueNormedCommRing
  have hq := quasiIso_cechAugmentation_of_span_eq_top ht h U hu
  rw [quasiIso_cechAugmentation_iff, ← Presieve.isSheafFor_comp_forget_addCommGrpCat_iff,
    Presieve.isSheafFor_arrows_iff] at hq
  have h' : ∃! a : (⊤ : AffinoidSubdomain K A).sections,
      ∀ i, restrict le_top a = s i :=
    hq.1 s (fun i j V a b _ ↦ hs i j V (leOfHom a) (leOfHom b))
  obtain ⟨a, ha, _⟩ := h'
  have idtop : IsAffinoidSubdomainMap (AlgHom.id K A)
      ((⊤ : AffinoidSubdomain K A) : Set (MaximalSpectrum A)) := by
    rw [coe_top]
    exact IsAffinoidSubdomainMap.id hA.out
  let e := (⊤ : AffinoidSubdomain K A).sectionsAlgEquiv idtop
  refine ⟨e a, fun i ↦ ?_⟩
  have h₀ : (⊤ : AffinoidSubdomain K A).toSections (e a) = a :=
    e.injective (sectionsAlgEquiv_toSections _ _ _)
  rw [← restrict_toSections (show U i ≤ ⊤ from le_top), h₀]
  exact ha i

theorem map_mono (V : AffinoidSubdomain K A)
    {W W' : AffinoidSubdomain K V.sections} (hw : W ≤ W') :
    V.mapSubdomain hA.out W ≤ V.mapSubdomain hA.out W' := by
  apply SetLike.coe_subset_coe.mp
  rw [coe_mapSubdomain, coe_mapSubdomain]
  exact Set.image_mono hw

theorem relative_glue (V : AffinoidSubdomain K A) {S : Finset V.sections}
    (ht : S.Nonempty) (h : Ideal.span (S : Set V.sections) = ⊤)
    (U : ↥S → AffinoidSubdomain K V.sections) (hu : ∀ t x, x ∈ U t ↔ MaximalAt K S t x)
    (s : ∀ i, (V.mapSubdomain hA.out (U i)).sections)
    (hs : ∀ i j (Z : AffinoidSubdomain K A) (hi : Z ≤ V.mapSubdomain hA.out (U i))
      (hj : Z ≤ V.mapSubdomain hA.out (U j)), restrict hi (s i) = restrict hj (s j)) :
    ∃ a : V.sections, ∀ i, restrict (V.mapSubdomain_le hA.out (U i)) a = s i := by
  have hm (W : AffinoidSubdomain K V.sections) :
      IsAffinoidSubdomainMap (W.toSections.comp V.toSections)
        (V.mapSubdomain hA.out W : Set (MaximalSpectrum A)) := by
    rw [coe_mapSubdomain]
    exact V.isAffinoidSubdomainMap.comp hA.out W.isAffinoidSubdomainMap
  let e (W : AffinoidSubdomain K V.sections) :=
    (V.mapSubdomain hA.out W).sectionsAlgEquiv
      (hm W)
  have he {W W' : AffinoidSubdomain K V.sections} (hw : W ≤ W') (x) :
      e W (restrict (map_mono V hw) x) = restrict hw (e W' x) := by
    exact AlgHom.congr_fun (sectionsAlgEquiv_restrict (map_mono V hw)
      (hm W')
      (hm W)
      (restrict hw) (by rw [← AlgHom.comp_assoc, restrict_comp_toSections])) x
  obtain ⟨a, ha⟩ := standard_glue ht h U hu (fun i ↦ e _ (s i))
    (fun i j Z hi hj ↦ by rw [← he, ← he, hs i j])
  refine ⟨a, fun i ↦ (e _).injective ?_⟩
  have h₀ : (e (U i)).toAlgHom.comp (restrict (V.mapSubdomain_le hA.out (U i))) =
      (U i).toSections := by
    apply V.isAffinoidSubdomainMap.algHom_ext (U i).isAffinoidAlgebra
    rw [AlgHom.comp_assoc, restrict_comp_toSections]
    exact AlgHom.ext fun b ↦ sectionsAlgEquiv_toSections _ _ _
  exact (AlgHom.congr_fun h₀ a).trans (ha i)

end ScottishEleven.Refine
end

/-! # Simultaneous maxima and rational refinement

A single standard cover, on all products of the numerator sets,
determines a maximum in each row. Dividing the denominators by the
corresponding maxima gives power-bounded functions whose pointwise
maximum is one. Their own standard cover refines the original cover.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine

open TauCeti AffinoidSubdomain

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A B : Type} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]
    {J : Type}

theorem spanning (hA : IsAffinoidAlgebra K A) {T : Finset A} :
    Ideal.span (T : Set A) = ⊤ ↔
      ∀ x : MaximalSpectrum A, ∃ t : ↥T, pointNorm K x t ≠ 0 := by
  constructor
  · intro hs x
    by_contra! h
    refine x.isMaximal.ne_top (top_unique ?_)
    rw [← hs, Ideal.span_le]
    exact fun a ha ↦ hA.pointNorm_eq_zero_iff.mp (h ⟨a, ha⟩)
  intro hx
  by_contra h
  obtain ⟨I, hi, hI⟩ := Ideal.exists_le_maximal _ h
  obtain ⟨t, ht⟩ := hx ⟨I, hi⟩
  exact ht (hA.pointNorm_eq_zero_iff.mpr (hI (Ideal.subset_span t.property)))

theorem point_product [Fintype J] (hA : IsAffinoidAlgebra K A)
    (x : MaximalSpectrum A) (v : J → A) :
    pointNorm K x (∏ i, v i) = ∏ i, pointNorm K x (v i) := by
  let p : A →* ℝ :=
    { toFun := pointNorm K x
      map_one' := pointNorm_one
      map_mul' := hA.pointNorm_mul x }
  exact map_prod p _ _

theorem simultaneous [Fintype J] (hA : IsAffinoidAlgebra K A)
    (S : J → Finset A) (hn : ∀ j, (S j).Nonempty)
    (hs : ∀ j, Ideal.span (S j : Set A) = ⊤) :
    ∃ T : Finset A, T.Nonempty ∧ Ideal.span (T : Set A) = ⊤ ∧
      ∀ t : ↥T, ∃ a : ∀ j, ↥(S j), ∀ x, MaximalAt K T t x →
        ∀ j, MaximalAt K (S j) (a j) x := by
  classical
  let p (a : ∀ j, ↥(S j)) := ∏ j, (a j).val
  let T := Finset.univ.image p
  choose u hu using hn
  refine ⟨T, ⟨_, Finset.mem_image_of_mem p (Finset.mem_univ (fun j ↦ ⟨u j, hu j⟩))⟩,
    (spanning hA).mpr ?_, ?_⟩
  · intro x
    choose a ha using fun j ↦ (spanning hA).mp (hs j) x
    refine ⟨⟨p a, Finset.mem_image_of_mem p (Finset.mem_univ a)⟩, ?_⟩
    change pointNorm K x (∏ j, (a j).val) ≠ 0
    rw [point_product hA]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ ha j
  rintro ⟨t, ht⟩
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨a, fun x hx j ↦ ?_⟩
  have hpos : 0 < pointNorm K x (p a) := (pointNorm_nonneg _).lt_of_ne hx.1.symm
  have hn : pointNorm K x (a j) ≠ 0 := by
    have e : pointNorm K x (∏ j, (a j).val) ≠ 0 := hpos.ne'
    rw [point_product hA] at e
    exact Finset.prod_ne_zero_iff.mp e j (Finset.mem_univ _)
  refine ⟨hn, fun b hb ↦ ?_⟩
  let a' := Function.update a j ⟨b, hb⟩
  have ep : p a * b = p a' * (a j).val := by
    have hb' : b = ∏ i : J, if i = j then b else 1 := by simp
    have ha' : (a j).val = ∏ i : J, if i = j then (a j).val else 1 := by simp
    dsimp only [p]
    conv_lhs => rhs; rw [hb']
    conv_rhs => rhs; rw [ha']
    rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases h : i = j
    · subst i; simp [a', mul_comm]
    simp [a', h]
  apply le_of_mul_le_mul_left _ hpos
  rw [← hA.pointNorm_mul, ep, hA.pointNorm_mul]
  exact mul_le_mul_of_nonneg_right
    (hx.2 _ (Finset.mem_image_of_mem p (Finset.mem_univ a'))) (pointNorm_nonneg _)

theorem ratios [Fintype J] [Nonempty J] (hB : IsAffinoidAlgebra K B)
    (φ : A →ₐ[K] B) (S : J → Finset A) (g : J → A)
    (a : ∀ j, ↥(S j))
    (ha : ∀ y : MaximalSpectrum B, ∀ j, MaximalAt K (S j) (a j) (hB.maximalSpectrumComap φ y))
    (hc : ∀ x, ∃ j, MaximalAt K (S j) (g j) x) :
    ∃ T : Finset B, T.Nonempty ∧ Ideal.span (T : Set B) = ⊤ ∧
      ∀ t : ↥T, ∃ j, ∀ y, MaximalAt K T t y →
        MaximalAt K (S j) (g j) (hB.maximalSpectrumComap φ y) := by
  classical
  have hu (j) : IsUnit (φ (a j)) :=
    hB.isUnit_iff_forall_pointNorm_ne_zero.mpr fun y ↦ by
      rw [← hB.pointNorm_maximalSpectrumComap]; exact (ha y j).1
  let r := fun j ↦ φ (g j) * (↑(hu j).unit⁻¹ : B)
  let T := Finset.univ.image r
  have hmul (y : MaximalSpectrum B) (j) :
      pointNorm K y (r j) * pointNorm K (hB.maximalSpectrumComap φ y) (a j) =
      pointNorm K (hB.maximalSpectrumComap φ y) (g j) := by
    rw [hB.pointNorm_maximalSpectrumComap, hB.pointNorm_maximalSpectrumComap,
      ← hB.pointNorm_mul]
    dsimp [r]
    rw [mul_assoc, (hu j).val_inv_mul, mul_one]
  have hone (y : MaximalSpectrum B) : ∃ j, 1 ≤ pointNorm K y (r j) := by
    obtain ⟨j, hj⟩ := hc (hB.maximalSpectrumComap φ y)
    refine ⟨j, le_of_mul_le_mul_right ?_
      ((pointNorm_nonneg _).lt_of_ne (ha y j).1.symm)⟩
    rw [hmul, one_mul]
    exact hj.2 _ (a j).property
  refine ⟨T, Finset.univ_nonempty.image _, (spanning hB).mpr ?_, ?_⟩
  · intro y
    obtain ⟨j, hj⟩ := hone y
    exact ⟨⟨r j, Finset.mem_image_of_mem r (Finset.mem_univ _)⟩, (zero_lt_one.trans_le hj).ne'⟩
  rintro ⟨t, ht⟩
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp ht
  refine ⟨j, fun y hy ↦ ?_⟩
  obtain ⟨i, hi⟩ := hone y
  have hle : 1 ≤ pointNorm K y (r j) :=
    hi.trans (hy.2 _ (Finset.mem_image_of_mem r (Finset.mem_univ _)))
  have eq := hmul y j
  have he : pointNorm K (hB.maximalSpectrumComap φ y) (a j) ≤
      pointNorm K (hB.maximalSpectrumComap φ y) (g j) := by
    rw [← eq]
    exact le_mul_of_one_le_left (pointNorm_nonneg _) hle
  exact ⟨(((pointNorm_nonneg _).lt_of_ne (ha y j).1.symm).trans_le he).ne',
    fun u hu ↦ ((ha y j).2 u hu).trans he⟩

end ScottishEleven.Refine
end
