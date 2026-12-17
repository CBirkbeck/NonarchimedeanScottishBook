module
public import LocalPerfectoid.Questions.Q21.Tilde
public import LocalPerfectoid.Questions.Q21.GaussLimit
public import LocalPerfectoid.Questions.Q21.SheafyTower
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform

/-! # Rational sections on the limit of the tower

A descended rational presentation uses a denominator from a single finite
stage. Every later stage inverts that denominator on its inverse image.
Sections of the form a divided by a power of the denominator are dense in
the actual presentation limit. Approximate just a by finite-stage global
sections, using the canonical maps of structure presheaves.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.Tilde
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open CategoryTheory Topology TopologicalSpace UniformSpace
attribute [local instance] Classical.decEq

variable {A R : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsTateRing A]
    [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [CompleteSpace R] [T0Space R] [IsTateRing R]

abbrev Sections (P : PairOfDefinition A) (U : Opens (Space A)) :=
  presentationLimit (P := P) (powerBoundedSubring A) U

def scalar (P : PairOfDefinition A) (U : Opens (Space A)) : A →+* Sections P U :=
  (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
    (toPresentationLimit (P := P) (powerBoundedSubring A) U).hom).val

theorem scalar_cont (P : PairOfDefinition A) (U : Opens (Space A)) : Continuous (scalar P U) :=
  (eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
    (toPresentationLimit (P := P) (powerBoundedSubring A) U).hom).property

theorem fractions_completion {A : Type} [CommRing A] {S : Type} [CommRing S] [Algebra A S] {s : A}
    [IsLocalization.Away s S] [UniformSpace S] [IsUniformAddGroup S] [IsTopologicalRing S]
    {Z : Type} [CommRing Z] [TopologicalSpace Z]
    (v : Completion S →+* Z) (hv : Continuous v) (h : Function.Surjective v)
    (u : A →+* Z) (he : ∀ a, v (algebraMap A S a) = u a) :
    IsUnit (u s) ∧ Dense {x : Z | ∃ n : ℕ, ∃ a, x * u s ^ n = u a} := by
  refine ⟨by rw [← he]; exact ((IsLocalization.Away.algebraMap_isUnit
    (S := S) s).map Completion.coeRingHom).map v, ?_⟩
  apply (show Dense (Set.range (v ∘ Completion.coe')) from
    h.denseRange.comp Completion.denseRange_coe hv).mono
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj s x
  exact ⟨n, a, by
    change v (x : Completion S) * _ = _
    rw [← he, ← he, ← map_pow, ← map_mul]
    have h := congrArg (Completion.coeRingHom : S →+* _) hx
    rw [map_mul, map_pow] at h
    exact congrArg v h⟩

theorem fractions (P : PairOfDefinition A) (T : Finset A) (s : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    let U := spaBasicOpen (powerBoundedSubring A) T s
    IsUnit (scalar P U s) ∧ Dense
      {x : Sections P U | ∃ n : ℕ, ∃ a, x * scalar P U s ^ n = scalar P U a} := by
  let U := spaBasicOpen (powerBoundedSubring A) T s
  let S := Localization.Away s
  let d := P.hasDenominatorPower_of_isOpen_span T s S hT
  let p : P.Presentation := ⟨T, s, d⟩
  let := P.locUniformSpace T s S d
  have := P.isUniformAddGroup_locUniformSpace T s S d
  have := P.isTopologicalRing_locUniformSpace T s S d
  let e := presentationLimitRationalIso (powerBoundedSubring A)
    (fun _ h ↦ mem_powerBoundedSubring.mp h) p hT
  let l := completionLocObj_obj P T s S d
  let v : TopCommRingCat.of (Completion S) ⟶ (Sections P U).obj := eqToHom l.symm ≫ e.inv.hom
  have hsur : Function.Surjective v.val :=
    (ConcreteCategory.bijective_of_isIso e.inv).2.comp
      (ConcreteCategory.bijective_of_isIso (eqToHom l.symm)).2
  apply fractions_completion (S := S) v.val v.property hsur
  have key : toPresentationLimit (P := P) (powerBoundedSubring A) U ≫ e.hom =
      p.toCompletionLocObjHom := by
    unfold e
    rw [presentationLimitRationalIso_hom, toPresentationLimit_comp_πToPresentation]
  have eq : (⟨P.toCompletionLoc T s S d, P.continuous_toCompletionLoc T s S d⟩ :
      TopCommRingCat.of A ⟶ TopCommRingCat.of (Completion S)) ≫ v =
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
        (toPresentationLimit (P := P) (powerBoundedSubring A) U).hom := by
    have hk := ((Iso.comp_inv_eq e).mpr key.symm).symm
    rw [hk, ObjectProperty.FullSubcategory.comp_hom,
      Presentation.toCompletionLocObjHom_hom]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rfl
  intro a
  rw [← P.toCompletionLoc_apply T s S d a]
  exact congrArg (fun f ↦ f.val a) eq

section Pullback
variable [IsStablyUniform R] (P : PairOfDefinition R) (Q : PairOfDefinition A)
  (φ : A →+* R) (hφ : Continuous φ) {V : Opens (Space A)} {U : Opens (Space R)}
  (h : U ≤ (Opens.map (spaComapTopHom φ hφ (plus hφ))).obj V)

/-- Pull back a section along the given morphism, then restrict. -/
def pullSection : Sections Q V →+* Sections P U :=
  (presentationLimitComap (P := Q) (P' := P) φ hφ (plus hφ)
    (fun _ h ↦ mem_powerBoundedSubring.mp h)
    (isSheaf_presentationLimitPresheaf_of_isStablyUniform P P.le_powerBoundedSubring
      (fun _ h ↦ mem_powerBoundedSubring.mp h)) V ≫ presentationLimitMap h).hom.val

theorem pullSection_scalar (a : A) :
    pullSection P Q φ hφ h (scalar Q V a) = scalar P U (φ a) := by
  let m := presentationLimitComap (P := Q) (P' := P) φ hφ (plus hφ)
    (fun _ h ↦ mem_powerBoundedSubring.mp h)
    (isSheaf_presentationLimitPresheaf_of_isStablyUniform P P.le_powerBoundedSubring
      (fun _ h ↦ mem_powerBoundedSubring.mp h)) V
  have key : eqToHom (CompleteSeparatedTopCommRingCat.of_obj A).symm ≫
      (toPresentationLimit (P := Q) (powerBoundedSubring A) V ≫ m ≫ presentationLimitMap h).hom =
      (⟨φ, hφ⟩ : TopCommRingCat.of A ⟶ TopCommRingCat.of R) ≫
      eqToHom (CompleteSeparatedTopCommRingCat.of_obj R).symm ≫
        (toPresentationLimit (P := P) (powerBoundedSubring R) U).hom := by
    unfold m
    rw [toPresentationLimit_comp_presentationLimitComap_assoc,
      toPresentationLimit_comp_presentationLimitMap]
    simp only [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.homMk_hom,
      Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (fun f ↦ f.val a) key
end Pullback

section Tower
variable [IsStablyUniform R] {I : Type} [Preorder I] {D : I → Type}
    [∀ i, CommRing (D i)] [∀ i, UniformSpace (D i)] [∀ i, IsUniformAddGroup (D i)]
    [∀ i, IsTopologicalRing (D i)] [∀ i, IsTateRing (D i)]
    [∀ i, CompleteSpace (D i)] [∀ i, T0Space (D i)]
    (P : PairOfDefinition R) (Q : ∀ i, PairOfDefinition (D i))
    (ι : ∀ i, D i →+* R) (hi : ∀ i, IsEmbedding (ι i))

/-- Images of sections on finite-stage rational opens whose inverse image
is exactly U, allowing all stages after a given one. -/
def approximants (i₀ : I) (U : Opens (Space R))
    (C : ∀ j, Opens (Space (D j)) → Prop) : Set (Sections P U) :=
  {x | ∃ j, i₀ ≤ j ∧ ∃ V ∈ spaRationalOpens (powerBoundedSubring (D j)),
    C j V ∧ ∃ h : U =
    (Opens.map (spaComapTopHom (ι j) (hi j).continuous (plus (hi j).continuous))).obj V,
    x ∈ Set.range (pullSection P (Q j) (ι j) (hi j).continuous h.le)}

variable [IsDirectedOrder I]
    (t : ∀ i j, i ≤ j → D i →+* D j)
    (hcomp : ∀ i j (h : i ≤ j), (ι j).comp (t i j h) = ι i)
    (hd : Dense (⋃ i, Set.range (ι i)))

include hcomp in
omit [∀ i, UniformSpace (D i)] [IsTopologicalRing R] [∀ i, IsTopologicalRing (D i)]
  [IsUniformAddGroup R] [CompleteSpace R] [T0Space R] [IsStablyUniform R] [IsTateRing R]
  [∀ i, IsUniformAddGroup (D i)] [∀ i, IsTateRing (D i)]
  [∀ i, CompleteSpace (D i)] [∀ i, T0Space (D i)] in
theorem later_dense (j : I) (hd : Dense (⋃ i, Set.range (ι i))) :
    Dense (⋃ i, ⋃ _ : j ≤ i, Set.range (ι i)) := by
  apply hd.mono
  rintro _ hx
  obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hx
  obtain ⟨k, hki, hkj⟩ := exists_ge_ge i j
  exact Set.mem_iUnion₂.mpr ⟨k, hkj, t i k hki a, DFunLike.congr_fun (hcomp i k hki) a⟩

include hcomp hd in
theorem dense_from_stage (i₀ i : I) (T : Finset (D i)) (s : D i)
    (hT : IsOpen (Ideal.span (T : Set (D i)) : Set (D i)))
    (C : ∀ j, Opens (Space (D j)) → Prop)
    (hC : ∀ j (h : i ≤ j), C j (spaBasicOpen (powerBoundedSubring (D j))
      (T.image (t i j h)) (t i j h s))) :
    Dense (approximants P Q ι hi i₀
      (spaBasicOpen (powerBoundedSubring R) (T.image (ι i)) (ι i s)) C) := by
  let U := spaBasicOpen (powerBoundedSubring R) (T.image (ι i)) (ι i s)
  have hT' := IsTateRing.isOpen_map_of_isOpen (ι i) hT
  rw [Ideal.map_span, ← Finset.coe_image] at hT'
  obtain ⟨hu, hf⟩ := fractions P _ (ι i s) hT'
  let u : Sections P U := ↑hu.unit⁻¹
  obtain ⟨j, hj, hj₀⟩ := exists_ge_ge i i₀
  have hd' := later_dense ι t hcomp j hd
  apply dense_iff_closure_eq.mpr
  apply Set.eq_univ_of_forall
  intro x
  have hm : x ∈ closure {x : Sections P U | ∃ n : ℕ, ∃ a,
      x * scalar P U (ι i s) ^ n = scalar P U a} := hf x
  refine closure_minimal ?_ isClosed_closure hm
  rintro w ⟨n, a, ha⟩
  have eq : scalar P U a * u ^ n = w := by
    rw [← ha, mul_assoc, ← mul_pow, show scalar P U (ι i s) * u = 1 from hu.mul_val_inv,
      one_pow, mul_one]
  rw [← eq]
  refine map_mem_closure (f := fun a ↦ scalar P U a * u ^ n)
    ((scalar_cont P U).mul (continuous_const (y := u ^ n))) (hd' a) ?_
  intro y hy
  obtain ⟨k, hk, b, rfl⟩ := Set.mem_iUnion₂.mp hy
  let τ := t i k (hj.trans hk)
  have he : (ι k).comp τ = ι i := hcomp i k _
  let V := spaBasicOpen (powerBoundedSubring (D k)) (T.image τ) (τ s)
  have hV := IsTateRing.isOpen_map_of_isOpen τ hT
  rw [Ideal.map_span, ← Finset.coe_image] at hV
  have h : U = (Opens.map (spaComapTopHom (ι k) (hi k).continuous
    (plus (hi k).continuous))).obj V := by
    unfold V U
    rw [map_spaComapTopHom_obj_spaBasicOpen, Finset.image_image]
    change _ = spaBasicOpen _ (T.image ((ι k).comp τ)) ((ι k).comp τ s)
    rw [he]
  let f := pullSection P (Q k) (ι k) (hi k).continuous h.le
  have hv := (fractions (Q k) _ (τ s) hV).1
  let v : Sections (Q k) V := ↑hv.unit⁻¹
  have hfv : f v = u := by
    apply hu.mul_left_cancel
    rw [show scalar P U (ι i s) * u = 1 from hu.mul_val_inv]
    change scalar P U (ι i s) * f v = 1
    rw [← DFunLike.congr_fun he s, RingHom.comp_apply]
    rw [← pullSection_scalar P (Q k) (ι k) (hi k).continuous h.le]
    exact (map_mul f _ _).symm.trans ((congrArg f hv.mul_val_inv).trans (map_one f))
  refine ⟨k, hj₀.trans hk, V, spaBasicOpen_mem_spaRationalOpens hV, hC k _, h,
    scalar (Q k) V b * v ^ n, ?_⟩
  change f _ = scalar P U (ι k b) * _
  rw [map_mul, map_pow, hfv]
  exact congrArg (· * u ^ n) (pullSection_scalar P (Q k) (ι k) (hi k).continuous h.le b)

/-- On every rational open the actual images of rational sections from
the stages are dense, for arbitrary choices of pairs of definition. -/
def DenseSections : Prop :=
  ∀ (P : PairOfDefinition R) (Q : ∀ i, PairOfDefinition (D i)) (i₀ : I)
    (U : Opens (Space R)), U ∈ spaRationalOpens (powerBoundedSubring R) →
    Dense (approximants P Q ι hi i₀ U (fun _ _ ↦ True))

include hcomp hd in
theorem dense_sections (hdesc : Descends ι hi) : DenseSections ι hi := by
  intro P Q i₀ U hU
  obtain ⟨i, V, hV, he⟩ := hdesc _ (mem_spaRationalOpens.mp hU)
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hV
  have eq : U = (Opens.map (spaComapTopHom (ι i) (hi i).continuous
      (plus (hi i).continuous))).obj (spaBasicOpen (powerBoundedSubring (D i)) T s) := by
    apply SetLike.ext
    intro x
    rw [Opens.mem_map, mem_spaBasicOpen]
    exact Set.ext_iff.mp he.symm x
  rw [eq, map_spaComapTopHom_obj_spaBasicOpen]
  exact dense_from_stage P Q ι hi t hcomp hd i₀ i T s hT _ (fun _ _ ↦ trivial)

/-- Preimages of one fixed rational open along the tower already
suffice. This holds after discarding any initial segment. -/
def DensePullbacks (ht : ∀ i j h, Continuous (t i j h)) : Prop :=
  ∀ (P : PairOfDefinition R) (Q : ∀ i, PairOfDefinition (D i)) (i₀ i : I)
    (V : Opens (Space (D i))), V ∈ spaRationalOpens (powerBoundedSubring (D i)) →
    Dense (approximants P Q ι hi i₀
      ((Opens.map (spaComapTopHom (ι i) (hi i).continuous (plus (hi i).continuous))).obj V)
      (fun j W ↦ ∃ h : i ≤ j,
        W = (Opens.map (spaComapTopHom (t i j h) (ht i j h) (plus (ht i j h)))).obj V))

include hcomp hd in
theorem dense_pullbacks (ht : ∀ i j h, Continuous (t i j h)) :
    DensePullbacks ι hi t ht := by
  intro P Q i₀ i V hV
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hV
  rw [map_spaComapTopHom_obj_spaBasicOpen]
  apply dense_from_stage P Q ι hi t hcomp hd i₀ i T s hT
  intro j h
  exact ⟨h, (map_spaComapTopHom_obj_spaBasicOpen _ _ _ _ _).symm⟩

end Tower

end ScottishTwentyOne.Tilde

namespace ScottishTwentyOne.Gauss
open TauCeti TauCeti.Huber Tilde

/-- For the same tower every rational neighbourhood has a cofinal family
of finite-stage rational models with dense images of sections. -/
theorem dense_limit {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) (c : K) [Fact p.Prime] [Fact (‖c‖ < 1)] [CharP K p] [PerfectRing K p]
    (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) :
    letI := stable_limit p c s hs he
    DenseSections (inclA p c) (inclA_embedding p c) := by
  have := stable_limit p c s hs he
  exact dense_sections _ _ (incl p c) (incl_compat p c) (dense_inclA p c) (limit_comparison p c).2

theorem dense_pullbacks_limit {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (p : ℕ) (c : K) [Fact p.Prime] [Fact (‖c‖ < 1)]
    [CharP K p] [PerfectRing K p] (s : K) (hs : IsPseudoUniformizer s) (he : c = s ^ p) :
    letI := stable_limit p c s hs he
    DensePullbacks (inclA p c) (inclA_embedding p c) (incl p c) (incl_continuous p c) := by
  have := stable_limit p c s hs he
  exact dense_pullbacks _ _ _ (incl_compat p c) (dense_inclA p c) (incl_continuous p c)

end ScottishTwentyOne.Gauss
end
