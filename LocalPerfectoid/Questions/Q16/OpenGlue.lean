module
public import LocalPerfectoid.Questions.Q16.ProfiniteChart
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.GlueMorphisms
public import TauCeti.AlgebraicGeometry.AdicSpace.PreAdicSpace.Gluing

/-! # Two charts glued along an open

We construct a binary gluing in Tau Ceti's category of adic spaces,
including the universal mapping property, the intersection of the
charts and the induced involution.
-/

@[expose] public section
noncomputable section

namespace ScottishSixteen.OpenGlue
open CategoryTheory CategoryTheory.Limits TauCeti
open TopologicalSpace
open scoped Classical

section Binary

variable {X U : AdicSpace.{0}} (a b : U ⟶ X)
    [PreAdicSpace.IsOpenImmersion a.hom] [PreAdicSpace.IsOpenImmersion b.hom]

def two : GlueData'.{0} PreAdicSpace.{0} where
  J := Bool
  U _ := X.obj
  V _ _ _ := U.obj
  f i _ _ := if i then b.hom else a.hom
  f_mono := by intro i j h; cases i <;> simp only [Bool.false_eq_true,
                 ↓reduceIte] <;> infer_instance
  f_hasPullback := by
    intro i j k hij hik
    cases i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance
  t _ _ _ := 𝟙 _
  t' := by intro i j k hij hik hjk; cases i <;> cases j <;> cases k <;> contradiction
  t_fac := by intro i j k hij hik hjk; cases i <;> cases j <;> cases k <;> contradiction
  t_inv := by intros; simp
  cocycle := by intro i j k hij hik hjk; cases i <;> cases j <;> cases k <;> contradiction

def data : PreAdicSpace.GlueData.{0} where
  toGlueData := GlueData.ofGlueData' (two a b)
  f_open := by
    intro i j
    change Bool at i j
    cases i <;> cases j <;>
      simp [GlueData.ofGlueData', GlueData'.f', two] <;> infer_instance

/-- Glue two copies along the indicated open embeddings. -/
def space : AdicSpace.{0} := ⟨(data a b).toGlueData.glued, (data a b).isAdic_glued_iff.mpr fun _ ↦
    X.property⟩

def inc (i : Bool) : X ⟶ space a b := ObjectProperty.homMk ((data a b).toGlueData.ι i)

instance (i : Bool) : PreAdicSpace.IsOpenImmersion (inc a b i).hom :=
  (data a b).ι_isOpenImmersion i

def overlap (i j : Bool) (h : i ≠ j) : U.obj ≅ (data a b).V (i, j) :=
  eqToIso (by simp [data, GlueData.ofGlueData', two, h])

@[reassoc] theorem overlap_f (i j : Bool) (h : i ≠ j) :
    (overlap a b i j h).hom ≫ (data a b).f i j = if i then b.hom else a.hom := by
  simp [overlap, data, GlueData.ofGlueData', GlueData'.f', two, h]
  erw [eqToIso.hom, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]

@[reassoc] theorem overlap_t (i j : Bool) (h : i ≠ j) :
    (overlap a b i j h).hom ≫ (data a b).t i j = (overlap a b j i h.symm).hom := by
  simp [overlap, data, GlueData.ofGlueData', two, h, h.symm]
  erw [eqToIso.hom, eqToHom_trans, eqToIso.hom]

theorem pre_pb : IsPullback a.hom b.hom (inc a b false).hom (inc a b true).hom := by
  have h : IsPullback ((data a b).f false true)
      ((data a b).t false true ≫ (data a b).f true false)
      (inc a b false).hom (inc a b true).hom :=
    IsPullback.of_isLimit ((data a b).vPullbackConeIsLimit false true)
  refine h.of_iso' (overlap a b false true (by decide)) (Iso.refl _) (Iso.refl _) (Iso.refl _)
    ?_ ?_ ((Category.id_comp _).trans (Category.comp_id _).symm)
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  · rw [overlap_f]
    exact (Category.comp_id _).symm
  · rw [overlap_t_assoc, overlap_f]
    exact (Category.comp_id _).symm

theorem condition : a ≫ inc a b false = b ≫ inc a b true :=
  ObjectProperty.hom_ext _ (pre_pb a b).w

theorem pb : IsPullback a b (inc a b false) (inc a b true) :=
  IsPullback.of_map PreAdicSpace.isAdic.ι (condition a b) (pre_pb a b)

theorem pre_po : IsPushout a.hom b.hom (inc a b false).hom (inc a b true).hom := by
  apply IsPushout.mk' (pre_pb a b).w
  · intro Y f g hf hg
    refine Multicoequalizer.hom_ext (data a b).diagram f g ?_
    intro i
    change Bool at i
    cases i
    · exact hf
    · exact hg
  · intro Y f g h
    let k : Bool → (X.obj ⟶ Y) := fun i ↦ if i then g else f
    have he : ∀ p : Bool × Bool, (data a b).diagram.fst p ≫ k p.1 =
        (data a b).diagram.snd p ≫ k p.2 := by
      rintro ⟨i, j⟩
      change (data a b).f i j ≫ k i = ((data a b).t i j ≫ (data a b).f j i) ≫ k j
      by_cases hij : i = j
      · subst j
        erw [GlueData.t_id, Category.id_comp]
      erw [← cancel_epi (overlap a b i j hij).hom, Category.assoc, overlap_f_assoc,
        overlap_t_assoc, overlap_f_assoc]
      cases i <;> cases j
      · contradiction
      · exact h
      · exact h.symm
      · contradiction
    refine ⟨Multicoequalizer.desc (data a b).diagram Y k he, ?_, ?_⟩
    · exact Multicoequalizer.π_desc (data a b).diagram Y k he false
    · exact Multicoequalizer.π_desc (data a b).diagram Y k he true

theorem po : IsPushout a b (inc a b false) (inc a b true) :=
  IsPushout.of_map PreAdicSpace.isAdic.ι (condition a b) (pre_po a b)

theorem cover (x : (space a b).obj) : ∃ i : Bool, ∃ y : X.obj, (inc a b i).hom.base y = x :=
  (data a b).ι_jointly_surjective x

theorem analytic (hx : X.IsAnalytic) : (space a b).IsAnalytic :=
  AdicSpace.IsAnalytic.of_jointly_surjective (inc a b) (fun _ ↦ hx) (cover a b)

theorem compact [CompactSpace X.obj] : CompactSpace (space a b).obj := by
  constructor
  have h : (Set.univ : Set (space a b).obj) =
      Set.range (inc a b false).hom.base ∪ Set.range (inc a b true).hom.base := by
    refine Set.eq_univ_iff_forall.mpr ?_ |>.symm
    intro x
    obtain ⟨i, y, hy⟩ := cover a b x
    cases i
    · exact Or.inl ⟨y, hy⟩
    · exact Or.inr ⟨y, hy⟩
  rw [h]
  exact (isCompact_range (inc a b false).hom.base.hom.continuous).union
    (isCompact_range (inc a b true).hom.base.hom.continuous)

theorem intersection :
    Set.range (a.hom ≫ (inc a b false).hom).base =
      Set.range (inc a b false).hom.base ∩ Set.range (inc a b true).hom.base := by
  let l := (inc a b false).hom
  let r := (inc a b true).hom
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    refine ⟨⟨a.hom.base x, rfl⟩, ?_⟩
    rw [(pre_pb a b).w]
    exact ⟨b.hom.base x, rfl⟩
  · rw [← PreAdicSpace.IsOpenImmersion.range_pullback_to_base_of_left l r]
    rintro _ ⟨x, rfl⟩
    let v := (pre_pb a b).lift (pullback.fst l r) (pullback.snd l r) pullback.condition
    refine ⟨v.base x, ?_⟩
    change ((v ≫ a.hom) ≫ l).base x = _
    rw [show v ≫ a.hom = pullback.fst l r from (pre_pb a b).lift_fst _ _ _]

theorem compact_overlap [CompactSpace X.obj] [QuasiSeparatedSpace (space a b).obj] :
    IsCompact (Set.range a.hom.base) := by
  apply (inc a b false).hom.isOpenEmbedding.isEmbedding.isCompact_iff.mpr
  rw [← Set.range_comp]
  change IsCompact (Set.range (a.hom ≫ (inc a b false).hom).base)
  rw [intersection]
  exact IsCompact.inter_of_isOpen (isCompact_range (inc a b false).hom.base.hom.continuous)
    (isCompact_range (inc a b true).hom.base.hom.continuous)
    (inc a b false).hom.isOpenEmbedding.isOpen_range
    (inc a b true).hom.isOpenEmbedding.isOpen_range

/-- If the two embeddings are interchanged by a change of coordinates
on the overlap, then the glued adic space has a chart interchange. -/
theorem interchange (e : U ⟶ U) (ha : e ≫ a = b) (hb : e ≫ b = a) :
    ∃ σ : space a b ⟶ space a b, σ ≫ σ = 𝟙 _ ∧ inc a b false ≫ σ = inc a b true ∧
      inc a b true ≫ σ = inc a b false := by
  have h : a ≫ inc a b true = b ≫ inc a b false := by
    have H := congrArg (fun f ↦ e ≫ f) (condition a b)
    rw [← Category.assoc, ← Category.assoc, ha, hb] at H
    exact H.symm
  let σ := (po a b).desc _ _ h
  have hl : inc a b false ≫ σ = inc a b true := (po a b).inl_desc _ _ _
  have hr : inc a b true ≫ σ = inc a b false := (po a b).inr_desc _ _ _
  refine ⟨σ, (po a b).hom_ext ?_ ?_, hl, hr⟩
  · rw [← Category.assoc, hl, hr, Category.comp_id]
  · rw [← Category.assoc, hr, hl, Category.comp_id]

/-- For an untwisted gluing the projection is the categorical quotient
by chart interchange in the category of adic spaces. -/
theorem untwisted (σ : space a a ⟶ space a a) (hl : inc a a false ≫ σ = inc a a true)
    (hr : inc a a true ≫ σ = inc a a false) :
    ∃ q : space a a ⟶ X, inc a a false ≫ q = 𝟙 _ ∧ inc a a true ≫ q = 𝟙 _ ∧
      Support.UniversalQuotient (fun _ ↦ True) σ q := by
  let q := (po a a).desc (𝟙 X) (𝟙 X) rfl
  have h₀ : inc a a false ≫ q = 𝟙 X := (po a a).inl_desc _ _ _
  have h₁ : inc a a true ≫ q = 𝟙 X := (po a a).inr_desc _ _ _
  refine ⟨q, h₀, h₁, (po a a).hom_ext ?_ ?_, fun Y _ f hf ↦ ?_⟩
  · rw [← Category.assoc, hl, h₀, h₁]
  · rw [← Category.assoc, hr, h₀, h₁]
  · refine ⟨inc a a false ≫ f, (po a a).hom_ext ?_ ?_, fun g hg ↦ ?_⟩
    · rw [← Category.assoc, h₀, Category.id_comp]
    · rw [← Category.assoc, h₁, Category.id_comp, ← hl, Category.assoc, hf]
    · rw [← hg, ← Category.assoc, h₀, Category.id_comp]

end Binary

section Opens

open PreAdicSpace.IsOpenImmersion

variable {X Y : AdicSpace.{0}} (U V : Opens X.obj)

/-- The subspace test for factorization of open immersions. -/
theorem factor : (∃ l : X.restrict V ⟶ X.restrict U, l ≫ X.ofRestrict U = X.ofRestrict V) ↔
    V ≤ U := by
  constructor
  · rintro ⟨l, h⟩ x hx
    let v : (X.restrict V).obj := ⟨x, hx⟩
    have he : (l.hom.base v).val = x := by
      rw [← X.ofRestrict_base_apply U (l.hom.base v)]
      change (l ≫ X.ofRestrict U).hom.base v = _
      rw [h, X.ofRestrict_base_apply]
    exact he ▸ (l.hom.base v).property
  · intro h
    have hs : Set.range (X.ofRestrict V).hom.base ⊆ Set.range (X.ofRestrict U).hom.base := by
      rw [AdicSpace.range_ofRestrict, AdicSpace.range_ofRestrict]
      exact h
    exact ⟨ObjectProperty.homMk (lift _ _ hs), ObjectProperty.hom_ext _ (lift_fac _ _ hs)⟩

/-- A cover of an open subspace by smaller open subspaces detects equality. -/
theorem cover_ext {ι : Type*} (O : ι → Opens X.obj)
    (hO : ∀ i, O i ≤ U) (hc : ∀ x ∈ U, ∃ i, x ∈ O i)
    (f g : X.restrict U ⟶ Y)
    (h : ∀ i, ∀ l : X.restrict (O i) ⟶ X.restrict U, l ≫ X.ofRestrict U = X.ofRestrict (O i) →
      l ≫ f = l ≫ g) : f = g := by
  apply ObjectProperty.hom_ext
  apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion
    (PreAdicSpace.isAdic_iff.mp (X.restrict U).property).1
  intro x
  obtain ⟨i, hi⟩ := hc x.val x.property
  have hs : Set.range (X.ofRestrict (O i)).hom.base ⊆ Set.range (X.ofRestrict U).hom.base := by
    rw [AdicSpace.range_ofRestrict, AdicSpace.range_ofRestrict]
    exact hO i
  let w := lift (X.ofRestrict U).hom (X.ofRestrict (O i)).hom hs
  have hw : w ≫ (X.ofRestrict U).hom = (X.ofRestrict (O i)).hom := lift_fac _ _ hs
  refine ⟨_, w, isOpenImmersion_lift _ _ hs, ?_, ?_⟩
  · let y : (X.restrict (O i)).obj := ⟨x.val, hi⟩
    refine ⟨y, (X.ofRestrict U).hom.isOpenEmbedding.injective ?_⟩
    change (w ≫ (X.ofRestrict U).hom).base y = _
    rw [hw, AdicSpace.ofRestrict_base_apply, AdicSpace.ofRestrict_base_apply]
  · exact congrArg (fun z ↦ z.hom) (h i (ObjectProperty.homMk w) (ObjectProperty.hom_ext _ hw))

end Opens

section Stone

open ScottishSixteen.Support

/-- Stone clopen for a subset of the naturals. -/
def bar (S : Set ℕ) : Opens K := ⟨{u | S ∈ u}, ultrafilter_isOpen_basic _⟩

/-- The open selected by the ideal. -/
def locus (I : Sys) : Opens K := ⨆ S : I, bar S

theorem bar_le_iff {I : Sys} (hI : SupportIdeal I) (S : Set ℕ) : bar S ≤ locus I ↔ S ∈ I := by
  constructor
  · intro h
    obtain ⟨s, hs⟩ := (ultrafilter_isClosed_basic S).isCompact.elim_finite_subcover
      (fun A : I ↦ (bar A : Set K)) (fun A ↦ (bar A).isOpen)
      (fun _ hu ↦ Set.mem_iUnion.mpr (Opens.mem_iSup.mp (h hu)))
    have hm (t : Finset I) : (⋃ A ∈ t, (A : Set ℕ)) ∈ I := by
      induction t using Finset.induction_on with
      | empty => simpa using hI.fin Set.finite_empty
      | @insert A t _ ih =>
        rw [Finset.set_biUnion_insert]
        exact hI.union A.property ih
    apply hI.lower _ (hm s)
    intro n hn
    obtain ⟨A, hA⟩ := Set.mem_iUnion.mp
      (@hs (pt n) (show S ∈ pt n from Ultrafilter.mem_pure.mpr hn))
    obtain ⟨hAs, hnA⟩ := Set.mem_iUnion.mp hA
    exact Set.mem_iUnion.mpr ⟨A, Set.mem_iUnion.mpr ⟨hAs, Ultrafilter.mem_pure.mp hnA⟩⟩
  · intro h
    exact le_iSup (fun A : I ↦ bar A) ⟨S, h⟩

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

open ScottishSixteen.ProfiniteChart

/-- Transport an open of the Stone space to the analytic chart. -/
def onStone (O : Opens K) : Opens (chart F p K).obj :=
  ⟨(points F p K).symm ⁻¹' O, O.isOpen.preimage (points F p K).symm.continuous⟩

def clopenProbe (S : Set ℕ) :=
  (chart F p K).ofRestrict (onStone F p (bar S))

def inclusion (I : Sys) := (chart F p K).ofRestrict (onStone F p (locus I))

instance (I : Sys) : PreAdicSpace.IsOpenImmersion (inclusion F p I).hom :=
  inferInstanceAs (PreAdicSpace.IsOpenImmersion
    ((chart F p K).ofRestrict (onStone F p (locus I))).hom)

theorem onStone_le (U V : Opens K) : onStone F p U ≤ onStone F p V ↔ U ≤ V := by
  constructor
  · intro h t ht
    obtain ⟨x, rfl⟩ := (points F p K).symm.surjective t
    exact h (show x ∈ onStone F p U from ht)
  · exact fun h _ hx ↦ h hx

/-- The two copies of the perfectoid Stone chart, glued along the open
of the ideal, form an effective union for the clopen probes. -/
def sheets {I : Sys} (hI : SupportIdeal I) : Sheets (clopenProbe F p) I where
  E := (chart F p K).restrict (onStone F p (locus I))
  Q := space (inclusion F p I) (inclusion F p I)
  e := inclusion F p I
  left := inc (inclusion F p I) (inclusion F p I) false
  right := inc (inclusion F p I) (inclusion F p I) true
  po := po _ _
  pb := pb _ _
  test S := (factor _ _).trans ((onStone_le F p _ _).trans (bar_le_iff hI S))
  cover f g h := by
    refine cover_ext _ (fun A : I ↦ onStone F p (bar A))
      (fun A ↦ (onStone_le F p _ _).mpr ((bar_le_iff hI _).mpr A.property))
      (fun x hx ↦ ?_) f g (fun A ↦ h A A.property)
    obtain ⟨A, hA⟩ := Opens.mem_iSup.mp (show (points F p K).symm x ∈ locus I from hx)
    exact ⟨A, hA⟩

theorem not_compact {I : Sys} (hI : SupportIdeal I) (hp : Set.univ ∉ I) :
    ¬ IsCompact (locus I : Set K) := by
  intro h
  have hd : Dense (locus I : Set K) := by
    apply Dense.mono _ (show DenseRange pt from denseRange_pure)
    rintro _ ⟨n, rfl⟩
    apply (bar_le_iff hI _).mpr (hI.fin (Set.finite_singleton n))
    exact Ultrafilter.mem_pure.mpr rfl
  apply hp
  apply (bar_le_iff hI _).mp
  intro x _
  exact h.isClosed.closure_eq.le (hd x)

theorem sheets_compact {I : Sys} (hI : SupportIdeal I) : CompactSpace (sheets F p hI).Q.obj := by
  have := (points F p K).compactSpace
  exact compact (inclusion F p I) (inclusion F p I)

theorem sheets_analytic {I : Sys} (hI : SupportIdeal I) : (sheets F p hI).Q.IsAnalytic :=
  analytic (inclusion F p I) (inclusion F p I) (ProfiniteChart.analytic F p K)

theorem sheets_nonqs {I : Sys} (hI : SupportIdeal I) (hp : Set.univ ∉ I) :
    ¬ QuasiSeparatedSpace (sheets F p hI).Q.obj := by
  intro h
  have := (points F p K).compactSpace
  have : QuasiSeparatedSpace (space (inclusion F p I) (inclusion F p I)).obj := h
  have hc := compact_overlap (inclusion F p I) (inclusion F p I)
  rw [inclusion, AdicSpace.range_ofRestrict] at hc
  apply not_compact hI hp
  convert hc.image (points F p K).symm.continuous using 1
  exact (Set.image_preimage_eq _ (points F p K).symm.surjective).symm

/-- The open gluing realizes the prescribed agreement on clopen probes.
Its chart interchange has the analytic Stone chart as categorical quotient. -/
theorem sheets_result {I : Sys} (hI : SupportIdeal I) :
    let Z := sheets F p hI
    agreement (clopenProbe F p) Z.left Z.right = I ∧
    ∃ (σ : Z.Q ⟶ Z.Q) (q : Z.Q ⟶ chart F p K),
      σ ≫ σ = 𝟙 _ ∧ Z.left ≫ σ = Z.right ∧ Z.right ≫ σ = Z.left ∧
      Z.left ≫ q = 𝟙 _ ∧ Z.right ≫ q = 𝟙 _ ∧
      UniversalQuotient (fun _ ↦ True) σ q := by
  refine ⟨(sheets F p hI).kernel, ?_⟩
  obtain ⟨σ, hσ, hl, hr⟩ := interchange (inclusion F p I) (inclusion F p I)
    (𝟙 _) (Category.id_comp _) (Category.id_comp _)
  obtain ⟨q, h₀, h₁, hq⟩ := untwisted (inclusion F p I) σ hl hr
  exact ⟨σ, q, hσ, hl, hr, h₀, h₁, hq⟩

end Stone

end ScottishSixteen.OpenGlue
end
