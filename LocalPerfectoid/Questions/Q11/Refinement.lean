module

public import LocalPerfectoid.Questions.Q11.Standard
public import LocalPerfectoid.Questions.Q11.Approx
public import LocalPerfectoid.Questions.Q11.AffinoidSections

/-! # Refinement by standard covers of depth at most two -/

@[expose] public section
noncomputable section
namespace ScottishEleven.Refine
open TauCeti AffinoidSubdomain

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
    {I : Type} {V : AffinoidSubdomain K A}

theorem maxima_coverage {T : Finset A} (ht : T.Nonempty) (h : Ideal.span (T : Set A) = ⊤)
    (x : MaximalSpectrum A) : ∃ t : ↥T, MaximalAt K T t x := by
  obtain ⟨a, ha, he⟩ := Finset.exists_max_image T (pointNorm K x) ht
  obtain ⟨t, ht⟩ := (spanning hA.out).mp h x
  exact ⟨⟨a, ha⟩, (((pointNorm_nonneg _).lt_of_ne ht.symm).trans_le (he t t.property)).ne', he⟩

theorem standard_coverage {S : Finset V.sections} (ht : S.Nonempty)
    (h : Ideal.span (S : Set V.sections) = ⊤)
    (U : ↥S → AffinoidSubdomain K V.sections) (hu : ∀ t x, x ∈ U t ↔ MaximalAt K S t x) :
    ∀ x ∈ V, ∃ t, x ∈ V.mapSubdomain hA.out (U t) := by
  intro x hx
  have hr : x ∈ Set.range (V.isAffinoidAlgebra.maximalSpectrumComap V.toSections) := by
    rw [V.isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out]
    exact hx
  obtain ⟨y, rfl⟩ := hr
  obtain ⟨t, ht⟩ := maxima_coverage (K := K) ht h y
  refine ⟨t, ?_⟩
  rw [← SetLike.mem_coe, coe_mapSubdomain]
  exact ⟨y, (hu t y).mpr ht, rfl⟩

theorem map_subdomain_point (V : AffinoidSubdomain K A)
    (W : AffinoidSubdomain K V.sections) (x : MaximalSpectrum (V.mapSubdomain hA.out W).sections) :
    (V.mapSubdomain hA.out W).isAffinoidAlgebra.maximalSpectrumComap
      (restrict (V.mapSubdomain_le hA.out W)) x ∈ W := by
  have h := (isAffinoidSubdomainMap_restrict (V.mapSubdomain_le hA.out W))
    |>.range_maximalSpectrumComap_subset (Set.mem_range_self x)
  rw [Set.mem_preimage] at h
  obtain ⟨y, hy, he⟩ := (coe_mapSubdomain hA.out V W).le h
  exact (V.isAffinoidSubdomainMap.maximalSpectrumComap_injective hA.out he) ▸ hy

/-- Closure under standard covers, restricted to subdomains of the
chosen ambient subdomain. -/
def StandardLocal (V : AffinoidSubdomain K A) (P : AffinoidSubdomain K A → Prop) : Prop :=
  ∀ (X : AffinoidSubdomain K A), X ≤ V → ∀ (S : Finset X.sections), S.Nonempty →
    Ideal.span (S : Set X.sections) = ⊤ →
    ∀ U : ↥S → AffinoidSubdomain K X.sections, (∀ t x, x ∈ U t ↔ MaximalAt K S t x) →
      (∀ t, P (X.mapSubdomain hA.out (U t))) → P X

theorem reduce_maxima [Fintype I] [Nonempty I] {P : AffinoidSubdomain K A → Prop}
    (hs : StandardLocal V P)
    (S : I → Finset V.sections) (g : I → V.sections)
    (hg : ∀ i, g i ∈ S i) (hspan : ∀ i, Ideal.span (S i : Set V.sections) = ⊤)
    (hc : ∀ x, ∃ i, MaximalAt K (S i) (g i) x)
    (hleaf : ∀ i (X : AffinoidSubdomain K A),
      (X : Set (MaximalSpectrum A)) ⊆ V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ''
        {x | MaximalAt K (S i) (g i) x} → P X) : P V := by
  obtain ⟨T, ht, hT, hmax⟩ := simultaneous V.isAffinoidAlgebra S (fun i ↦ ⟨g i, hg i⟩) hspan
  obtain ⟨U, hu⟩ := standard_domains (K := K) hT
  refine hs V le_rfl T ht hT U hu fun t ↦ ?_
  obtain ⟨a, ha⟩ := hmax t
  let W := V.mapSubdomain hA.out (U t)
  have hw : W ≤ V := V.mapSubdomain_le hA.out _
  let φ := restrict hw
  obtain ⟨T', ht', hT', hr⟩ := ratios W.isAffinoidAlgebra φ S g a
    (fun y ↦ ha _ ((hu t _).mp (map_subdomain_point V (U t) y))) hc
  obtain ⟨U', hu'⟩ := standard_domains (K := K) hT'
  refine hs W hw T' ht' hT' U' hu' fun u ↦ ?_
  obtain ⟨i, hi⟩ := hr u
  apply hleaf i
  rw [coe_mapSubdomain]
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨_, hi x ((hu' u x).mp hx), ?_⟩
  have e := IsAffinoidAlgebra.maximalSpectrumComap_comp V.isAffinoidAlgebra
    W.isAffinoidAlgebra V.toSections φ
  rw [show φ.comp V.toSections = W.toSections from restrict_comp_toSections hw] at e
  exact congrFun e.symm x

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem rational_data {R : Type} [CommRing R] [Algebra K R]
    {W : Set (MaximalSpectrum R)} (hw : IsRationalDomain K W) :
    ∃ (S : Finset R) (g : R), g ∈ S ∧ Ideal.span (S : Set R) = ⊤ ∧
      W = {x | MaximalAt K S g x} := by
  classical
  obtain ⟨m, g, f, hgf, rfl⟩ := isRationalDomain_iff.mp hw
  refine ⟨insert g (Finset.univ.image f), g, Finset.mem_insert_self .., by simpa using hgf, ?_⟩
  ext x
  simp [MaximalAt, mem_rationalDomain]

theorem reduce_affinoids [Finite I] {P : AffinoidSubdomain K A → Prop}
    (hs : StandardLocal V P) (W : I → AffinoidSubdomain K A) (hW : ∀ i, W i ≤ V)
    (hc : ∀ x ∈ V, ∃ i, x ∈ W i)
    (hbase : ∀ i (X : AffinoidSubdomain K A), X ≤ W i → P X)
    (hempty : (∀ x, x ∉ V) → P V) : P V := by
  classical
  have := Fintype.ofFinite I
  choose J hJ U hU he using fun i ↦ gerritzen_grauert V.isAffinoidAlgebra
    (isAffinoidSubdomainMap_restrict (hW i))
  have hcover (x : MaximalSpectrum V.sections) :
      ∃ p : Σ i, J i, x ∈ U p.1 p.2 := by
    obtain ⟨i, hi⟩ := hc _ (V.isAffinoidSubdomainMap.range_maximalSpectrumComap_subset
      (Set.mem_range_self x))
    have h : x ∈ V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ⁻¹'
        (W i : Set (MaximalSpectrum A)) := hi
    rw [he] at h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    exact ⟨⟨i, j⟩, hj⟩
  by_cases hv : ∀ x, x ∉ V
  · exact hempty hv
  push Not at hv
  obtain ⟨x, hx⟩ := hv
  have hr : x ∈ Set.range (V.isAffinoidAlgebra.maximalSpectrumComap V.toSections) := by
    rw [V.isAffinoidSubdomainMap.range_maximalSpectrumComap hA.out]
    exact hx
  obtain ⟨y, _⟩ := hr
  have : Nonempty (Σ i, J i) := ⟨(hcover y).choose⟩
  choose S g hg hspan hsg using fun p : Σ i, J i ↦ rational_data (hU p.1 p.2)
  refine reduce_maxima hs S g hg hspan (fun x ↦ ?_) (fun p X hX ↦ hbase p.1 X ?_)
  · obtain ⟨p, hp⟩ := hcover x
    rw [hsg p] at hp
    exact ⟨p, hp⟩
  rw [← hsg p] at hX
  apply SetLike.coe_subset_coe.mp
  intro x hx
  obtain ⟨y, hy, rfl⟩ := hX hx
  exact show y ∈ V.isAffinoidAlgebra.maximalSpectrumComap V.toSections ⁻¹'
    (W p.1 : Set (MaximalSpectrum A)) by
      rw [he]
      exact Set.mem_iUnion.mpr ⟨p.2, hy⟩

end ScottishEleven.Refine
end

/-! # Tate gluing on the classical weak site

Compatible sections on a finite cover by arbitrary affinoid subdomains
glue uniquely. Refinement uses Gerritzen–Grauert over the algebra of
sections of the domain being covered and two stages of standard covers.
Faithfully flat separatedness checks that the local gluings agree.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Analytic

open TauCeti AffinoidSubdomain CategoryTheory Opposite ScottishEleven.Refine

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {A : Type} [CommRing A] [Algebra K A] [hA : Fact (IsAffinoidAlgebra K A)]
    {I : Type} [Finite I] {V : AffinoidSubdomain K A}

theorem finite_intersections (W : I → AffinoidSubdomain K A)
    (hc : ∀ x ∈ V, ∃ i, x ∈ W i) {X : AffinoidSubdomain K A} (hX : X ≤ V)
    {s t : X.sections} (h : ∀ i (Z : AffinoidSubdomain K A) (hz : Z ≤ X), Z ≤ W i →
      restrict hz s = restrict hz t) : s = t := by
  refine sections_ext_of_finite_cover (fun i ↦ X ⊓ W i) (fun i ↦ inf_le_left) ?_
    (fun i ↦ h i _ inf_le_left inf_le_right)
  intro x hx
  obtain ⟨i, hi⟩ := hc x (hX hx)
  refine ⟨i, ?_⟩
  rw [← SetLike.mem_coe, coe_inf]
  exact ⟨hx, hi⟩

/-- **Tate gluing.** This is the actual algebra of sections, including
all nilpotent functions, with the original restriction homomorphisms. -/
theorem tate_gluing (W : I → AffinoidSubdomain K A) (hW : ∀ i, W i ≤ V)
    (hc : ∀ x ∈ V, ∃ i, x ∈ W i) (s : ∀ i, (W i).sections)
    (hs : ∀ i j (Z : AffinoidSubdomain K A) (hi : Z ≤ W i) (hj : Z ≤ W j),
      restrict hi (s i) = restrict hj (s j)) :
    ∃! a : V.sections, ∀ i, restrict (hW i) a = s i := by
  let P (X : AffinoidSubdomain K A) := ∃ a : X.sections, ∀ i
    (Z : AffinoidSubdomain K A) (hz : Z ≤ X) (hi : Z ≤ W i), restrict hz a = restrict hi (s i)
  have hbase (i) (X : AffinoidSubdomain K A) (hi : X ≤ W i) : P X := by
    refine ⟨restrict hi (s i), fun j Z hz hj ↦ ?_⟩
    rw [restrict_restrict]
    exact hs i j Z _ _
  have hempty (hv : ∀ x, x ∉ V) : P V := by
    refine ⟨0, fun i Z hz hi ↦ ?_⟩
    exact sections_ext_of_finite_cover (fun k : Empty ↦ Z) (fun _ ↦ le_rfl)
      (fun x hx ↦ (hv x (hz hx)).elim) (fun k ↦ k.elim)
  have hlocal : StandardLocal V P := by
    intro X hx S ht h U hu hp
    choose b hb using hp
    have hb' : ∀ i j (Z : AffinoidSubdomain K A) (hi : Z ≤ X.mapSubdomain hA.out (U i))
        (hj : Z ≤ X.mapSubdomain hA.out (U j)), restrict hi (b i) = restrict hj (b j) := by
      intro i j Z hi hj
      apply finite_intersections W hc ((hi.trans (X.mapSubdomain_le hA.out _)).trans hx)
      intro k Y hy hk
      rw [restrict_restrict, restrict_restrict, hb i k Y _ hk, hb j k Y _ hk]
    obtain ⟨a, ha⟩ := relative_glue X ht h U hu b hb'
    refine ⟨a, fun i Z hz hi ↦ ?_⟩
    apply finite_intersections _ (standard_coverage ht h U hu) hz
    intro j Y hy hj
    rw [restrict_restrict, restrict_restrict]
    have he := congrArg (restrict hj) (ha j)
    rw [restrict_restrict] at he
    exact he.trans (hb j i Y hj (hy.trans hi))
  obtain ⟨a, ha⟩ := reduce_affinoids hlocal W hW hc hbase hempty
  have ha' (i : I) : restrict (hW i) a = s i := by
    rw [ha i _ _ le_rfl, restrict_refl]
    rfl
  refine ⟨a, ha', fun b hb ↦ sections_ext_of_finite_cover W hW hc ?_⟩
  exact fun i ↦ (hb i).trans (ha' i).symm

theorem sheafFor_finite (W : I → AffinoidSubdomain K A) (hW : ∀ i, W i ≤ V)
    (hc : ∀ x ∈ V, ∃ i, x ∈ W i) (R : Presieve V)
    (hR : ∀ i, R (homOfLE (hW i))) :
    Presieve.IsSheafFor (coordinates K A ⋙ forget CommRingCat) R := by
  intro s hs
  let t (i : I) : (W i).sections := s _ (hR i)
  have ht : ∀ i j (Z : AffinoidSubdomain K A) (hi : Z ≤ W i) (hj : Z ≤ W j),
      restrict hi (t i) = restrict hj (t j) :=
    fun i j Z hi hj ↦ hs (homOfLE hi) (homOfLE hj) (hR i) (hR j) (Subsingleton.elim ..)
  obtain ⟨a, ha, huniq⟩ := tate_gluing W hW hc t ht
  refine ⟨a, ?_, fun b hb ↦ huniq b (fun i ↦ hb _ (hR i))⟩
  intro X f hf
  change restrict (leOfHom f) a = _
  apply finite_intersections W hc (leOfHom f)
  intro i Z hz hi
  have he := congrArg (restrict hi) (ha i)
  rw [restrict_restrict] at he
  rw [restrict_restrict]
  exact he.trans (hs (homOfLE hi) (homOfLE hz) (hR i) hf (Subsingleton.elim ..))

variable (K A) in
/-- The coordinate presheaf on Tau Ceti's weak affinoid site is a sheaf. -/
theorem coordinates_isSheaf : Presheaf.IsSheaf (weak K A) (coordinates K A) := by
  apply (Presheaf.isSheaf_iff_isSheaf_forget _ _ (forget CommRingCat)).mpr
  apply (isSheaf_iff_isSheaf_of_type _ _).mpr
  intro V R hR
  obtain ⟨S, hf, he, hsub⟩ := mem_weakGTopology_grothendieckTopology_iff.mp hR
  have hm := (weakGTopology_covers_iff_of_finite hf).mpr he
  have hs := (weakGTopology_covers_iff.mp hm).1
  let : Finite S := hf
  refine sheafFor_finite (fun W : S ↦ W.val) (fun W ↦ hs W.val W.property)
    ?_ R.arrows (fun W ↦ hsub W.val (homOfLE (hs W.val W.property))
      ((GTopology.coverPresieve_apply _ _).mpr W.property))
  intro x hx
  have h : x ∈ ⋃₀ ((fun W : AffinoidSubdomain K A ↦ (W : Set (MaximalSpectrum A))) '' S) :=
    he.symm ▸ hx
  obtain ⟨_, ⟨W, hw, rfl⟩, hxw⟩ := h
  exact ⟨⟨W, hw⟩, hxw⟩

variable (K A) in
/-- Restriction of the strong analytic ring sheaf to the original
affinoid subdomains is naturally isomorphic to the coordinate rings. -/
theorem isIso_fromCoordinates : IsIso (fromCoordinates K A) :=
  isIso_of_isSheaf K A (coordinates_isSheaf K A)

variable (K A) in
theorem bijective_fromCoordinates (V : AffinoidSubdomain K A) :
    Function.Bijective ((fromCoordinates K A).app (op V)) := by
  have := isIso_fromCoordinates K A
  exact ConcreteCategory.bijective_of_isIso _

end ScottishEleven.Analytic
end
