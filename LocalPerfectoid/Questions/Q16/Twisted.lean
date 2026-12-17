module
public import LocalPerfectoid.Questions.Q16.OpenGlue

/-! # The involution with prescribed overlap

Take the two closed sheets of the Stone space identified on the
nonprincipal ultrafilters. The profinite quotient has a concrete
realization by Boolean coordinates supported over the corresponding
principal points. The two affinoid perfectoid charts of the action are
glued by the sheet swap on the inverse image of the open of the ideal.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Twisted
open TauCeti CategoryTheory TopologicalSpace
open ScottishSixteen.Support ScottishSixteen.OpenGlue
open ScottishSixteen.ProfiniteChart
open scoped Classical

/-- Two sheets over principal points, a single sheet over every other point. -/
abbrev Double := {z : K × (ℕ → Bool) // ∀ n, z.2 n = true → pt n = z.1}

instance : CompactSpace Double := by
  refine (isCompact_iff_compactSpace (s :=
    {z : K × (ℕ → Bool) | ∀ n, z.2 n = true → pt n = z.1})).mp ?_
  apply IsClosed.isCompact
  rw [Set.ofPred_forall]
  apply isClosed_iInter
  intro n
  have h : IsClosed {z : K × (ℕ → Bool) | z.2 n ≠ true} :=
    (isClosed_discrete {x : Bool | x ≠ true}).preimage
      (show Continuous (fun z : K × (ℕ → Bool) ↦ z.2 n) from
        (continuous_apply n).comp continuous_snd)
  have h' : IsClosed {z : K × (ℕ → Bool) | pt n = z.1} :=
    isClosed_eq continuous_const continuous_fst
  convert h.union h' using 1
  ext z
  simp [imp_iff_not_or]

def coord : C(Double, K) := ⟨fun z ↦ z.val.1, continuous_fst.comp continuous_subtypeVal⟩

def tag (t : K) (n : ℕ) : Bool := decide (pt n = t)

theorem tag_continuous (n : ℕ) : Continuous (fun t ↦ tag t n) := by
  apply continuous_def.mpr
  intro V _
  have h : (fun t ↦ tag t n) ⁻¹' V =
      ({pt n} ∩ {t : K | true ∈ V}) ∪ ({pt n}ᶜ ∩ {t : K | false ∈ V}) := by
    ext t
    by_cases ht : t = pt n <;> simp [tag, ht, eq_comm]
  rw [h]
  exact ((pt_open n).inter isOpen_const).union
    (isClosed_singleton.isOpen_compl.inter isOpen_const)

def left : C(K, Double) :=
  ⟨fun t ↦ ⟨(t, fun _ ↦ false), by simp⟩,
    (continuous_id.prodMk continuous_const).subtype_mk (by simp)⟩

def right : C(K, Double) :=
  ⟨fun t ↦ ⟨(t, tag t), by simp [tag]⟩,
    (continuous_id.prodMk (continuous_pi tag_continuous)).subtype_mk (by simp [tag])⟩

def swap : C(Double, Double) where
  toFun z := ⟨(z.val.1, fun n ↦ z.val.2 n ^^ tag z.val.1 n), by
    intro n hn
    by_contra h
    have hz := mt (z.property n) h
    simp [tag, h, Bool.eq_false_iff.mpr hz] at hn⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    refine coord.continuous.prodMk (continuous_pi fun n ↦ ?_)
    exact (continuous_of_discreteTopology (f := fun p : Bool × Bool ↦ p.1 ^^ p.2)).comp
      (((continuous_apply n).comp (continuous_snd.comp continuous_subtypeVal)).prodMk
        ((tag_continuous n).comp coord.continuous))

@[simp] theorem coord_left (t : K) : coord (left t) = t := rfl
@[simp] theorem coord_right (t : K) : coord (right t) = t := rfl
@[simp] theorem coord_swap (z : Double) : coord (swap z) = coord z := rfl

@[simp] theorem swap_left (t : K) : swap (left t) = right t := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext n
  change (false ^^ tag t n) = tag t n
  simp

@[simp] theorem swap_swap (z : Double) : swap (swap z) = z := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext n
  change ((z.val.2 n ^^ tag z.val.1 n) ^^ tag z.val.1 n) = z.val.2 n
  simp

theorem left_eq_right_iff (t : K) : left t = right t ↔ t ∈ piece ∅ := by
  constructor
  · intro h n hn
    have he := congrArg (fun z : Double ↦ z.val.2 n) h
    change false = tag t n at he
    simp [tag, hn] at he
  · intro h
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext n
    change false = tag t n
    simp [tag, show pt n ≠ t from h n]

theorem covering (z : Double) : left (coord z) = z ∨ right (coord z) = z := by
  by_cases h : ∀ n, z.val.2 n = false
  · exact Or.inl (Subtype.ext (Prod.ext rfl (funext fun n ↦ (h n).symm)))
  · push Not at h
    obtain ⟨n, hn⟩ := h
    have ht := z.property n (by simpa using hn)
    right
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext m
    change tag z.val.1 m = z.val.2 m
    by_cases he : pt m = z.val.1
    · obtain rfl := pt_injective (he.trans ht.symm)
      simp [tag, he, show z.val.2 m = true by simpa using hn]
    · simp [tag, he, Bool.eq_false_iff.mpr (mt (z.property m) he)]

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys)

/-- The entire open across which the two affinoids are joined. -/
def overlap : Opens (chart F p Double).obj :=
  ⟨(coord ∘ (points F p Double).symm) ⁻¹' locus I,
    (locus I).isOpen.preimage (coord.continuous.comp (points F p Double).symm.continuous)⟩

@[simp] theorem mem_overlap (z : Double) :
    points F p Double z ∈ overlap F p I ↔ coord z ∈ locus I := by
  change coord ((points F p Double).symm _) ∈ locus I ↔ _
  rw [Homeomorph.symm_apply_apply]

def j := (chart F p Double).ofRestrict (overlap F p I)

def k := j F p I ≫ ProfiniteChart.map F p swap

theorem map_swap :
    ProfiniteChart.map F p swap ≫ ProfiniteChart.map F p swap = 𝟙 _ := by
  have he : swap.comp swap = ContinuousMap.id Double := ContinuousMap.ext swap_swap
  rw [← map_comp, he, map_id]

instance : PreAdicSpace.IsOpenImmersion (j F p I).hom :=
  inferInstanceAs (PreAdicSpace.IsOpenImmersion
    ((chart F p Double).ofRestrict (overlap F p I)).hom)

instance : PreAdicSpace.IsOpenImmersion (k F p I).hom := by
  have hi : IsIso (ProfiniteChart.map F p swap).hom :=
    ⟨⟨(ProfiniteChart.map F p swap).hom, congrArg (fun f ↦ f.hom) (map_swap F p),
      congrArg (fun f ↦ f.hom) (map_swap F p)⟩⟩
  exact PreAdicSpace.IsOpenImmersion.comp (j F p I).hom (ProfiniteChart.map F p swap).hom

/-- The adic space of the action. -/
abbrev actionSpace := space (j F p I) (k F p I)

abbrev sheet := inc (j F p I) (k F p I)

theorem involution :
    ∃ σ : actionSpace F p I ⟶ actionSpace F p I,
    σ ≫ σ = 𝟙 _ ∧ sheet F p I false ≫ σ = sheet F p I true ∧
      sheet F p I true ≫ σ = sheet F p I false := by
  have h : Set.range (k F p I).hom.base ⊆ Set.range (j F p I).hom.base := by
    rw [j, AdicSpace.range_ofRestrict]
    rintro _ ⟨x, rfl⟩
    change (ProfiniteChart.map F p swap).hom.base ((j F p I).hom.base x) ∈ overlap F p I
    have hx : (j F p I).hom.base x ∈ overlap F p I := by
      rw [j, AdicSpace.ofRestrict_base_apply]
      exact x.property
    obtain ⟨z, hz⟩ := (points F p Double).surjective ((j F p I).hom.base x)
    rw [← hz, mem_overlap] at hx
    rw [← hz, map_points, mem_overlap, coord_swap]
    exact hx
  let e := PreAdicSpace.IsOpenImmersion.lift _ _ h
  have he : ObjectProperty.homMk e ≫ j F p I = k F p I :=
    ObjectProperty.hom_ext _ (PreAdicSpace.IsOpenImmersion.lift_fac _ _ h)
  apply interchange _ _ _ he
  rw [k, ← Category.assoc, he, k, Category.assoc, map_swap, Category.comp_id]

theorem action_analytic : (actionSpace F p I).IsAnalytic :=
  OpenGlue.analytic _ _ (ProfiniteChart.analytic F p Double)

theorem action_compact : CompactSpace (actionSpace F p I).obj := by
  have := (points F p Double).compactSpace
  exact OpenGlue.compact _ _

theorem action_not_quasiSeparated (hI : SupportIdeal I) (hp : Set.univ ∉ I) :
    ¬ QuasiSeparatedSpace (actionSpace F p I).obj := by
  intro h
  have := (points F p Double).compactSpace
  have hc := compact_overlap (j F p I) (k F p I)
  rw [j, AdicSpace.range_ofRestrict] at hc
  have he : (coord ∘ (points F p Double).symm) '' (overlap F p I : Set _) = (locus I : Set K) := by
    apply Set.image_preimage_eq
    exact (Function.RightInverse.surjective coord_left).comp (points F p Double).symm.surjective
  apply not_compact hI hp
  rw [← he]
  exact hc.image (coord.continuous.comp (points F p Double).symm.continuous)

theorem action_nontrivial (hp : Set.univ ∉ I) (hI : SupportIdeal I)
    (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true) : σ ≠ 𝟙 _ := by
  rintro rfl
  rw [Category.comp_id] at hl
  have H := pb (j F p I) (k F p I)
  let l := H.lift (𝟙 _) (𝟙 _) (by rw [Category.id_comp, Category.id_comp]; exact hl)
  have he : l ≫ j F p I = 𝟙 _ := H.lift_fst _ _ _
  apply hp
  apply (bar_le_iff hI _).mp
  intro t _
  let x := points F p Double (left t)
  have hx : x ∈ overlap F p I := by
    have hx : x ∈ Set.range (j F p I).hom.base := by
      refine ⟨l.hom.base x, ?_⟩
      change (l ≫ j F p I).hom.base x = _
      rw [he]
      rfl
    rwa [j, AdicSpace.range_ofRestrict] at hx
  exact (mem_overlap F p I (left t)).mp hx

/-- An invariant arrow restricts to a single chart map, and such a map
extends exactly when it is invariant under the twist on the open. -/
theorem invariant_desc (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false)
    {Y : AdicSpace.{0}} (g : chart F p Double ⟶ Y) :
    (∃! f : actionSpace F p I ⟶ Y, σ ≫ f = f ∧ sheet F p I false ≫ f = g) ↔
      j F p I ≫ g = k F p I ≫ g := by
  have Z := po (j F p I) (k F p I)
  constructor
  · rintro ⟨f, ⟨hf, rfl⟩, _⟩
    rw [← Category.assoc, Z.w]
    change (k F p I ≫ sheet F p I true) ≫ f = _
    rw [← hl, Category.assoc, Category.assoc, hf]
  · intro h
    let f := Z.desc g g h
    have hf : sheet F p I false ≫ f = g := Z.inl_desc ..
    have hf' : sheet F p I true ≫ f = g := Z.inr_desc ..
    refine ⟨f, ⟨Z.hom_ext ?_ ?_, hf⟩, fun v hv ↦ Z.hom_ext ?_ ?_⟩
    · rw [← Category.assoc, hl, hf, hf']
    · rw [← Category.assoc, hr, hf, hf']
    · exact hv.2.trans hf.symm
    · change sheet F p I true ≫ v = sheet F p I true ≫ f
      rw [hf', ← hl, Category.assoc]
      obtain ⟨hv, hw⟩ := hv
      rw [hv, hw]

theorem coord_condition :
    j F p I ≫ ProfiniteChart.map F p coord = k F p I ≫ ProfiniteChart.map F p coord := by
  have h : coord.comp swap = coord := ContinuousMap.ext coord_swap
  rw [k, Category.assoc, ← map_comp, h]

/-- Projection to the underlying Stone chart. -/
def project : actionSpace F p I ⟶ chart F p K :=
  (po (j F p I) (k F p I)).desc _ _ (coord_condition F p I)

@[reassoc] theorem sheet_project (b : Bool) :
    sheet F p I b ≫ project F p I = ProfiniteChart.map F p coord := by
  cases b
  · exact (po _ _).inl_desc ..
  · exact (po _ _).inr_desc ..

abbrev probeMap := ProfiniteChart.map F p left ≫ sheet F p I false

theorem probe_project : probeMap F p I ≫ project F p I = 𝟙 _ := by
  have h : coord.comp left = ContinuousMap.id K := ContinuousMap.ext coord_left
  rw [probeMap, Category.assoc, sheet_project, ← map_comp, h, map_id]

variable {Y : AdicSpace.{0}}

/-- Invariant maps agree on both sheets on every compact family whose
image lies inside the selected open. -/
theorem invariant_on (g : chart F p Double ⟶ Y) (h : j F p I ≫ g = k F p I ≫ g)
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    (f : C(T, K)) (hf : ∀ t, f t ∈ locus I) :
    ProfiniteChart.map F p f ≫ ProfiniteChart.map F p left ≫ g =
      ProfiniteChart.map F p f ≫ ProfiniteChart.map F p right ≫ g := by
  let u := ProfiniteChart.map F p (left.comp f)
  have hu : Set.range u.hom.base ⊆ Set.range (j F p I).hom.base := by
    rw [j, AdicSpace.range_ofRestrict]
    rintro _ ⟨x, rfl⟩
    obtain ⟨t, rfl⟩ := (points F p T).surjective x
    dsimp only [u]
    rw [map_points]
    exact (mem_overlap F p I _).mpr (hf t)
  let v := PreAdicSpace.IsOpenImmersion.lift _ _ hu
  have hv : ObjectProperty.homMk v ≫ j F p I = u :=
    ObjectProperty.hom_ext _ (PreAdicSpace.IsOpenImmersion.lift_fac _ _ hu)
  have hs : swap.comp (left.comp f) = right.comp f := ContinuousMap.ext fun _ ↦ swap_left _
  have he := congrArg (fun z ↦ (ObjectProperty.homMk v : chart F p T ⟶ _) ≫ z) h
  rw [k, ← Category.assoc, ← Category.assoc, ← Category.assoc, hv] at he
  change ProfiniteChart.map F p (left.comp f) ≫ g =
    (ProfiniteChart.map F p (left.comp f) ≫ ProfiniteChart.map F p swap) ≫ g at he
  rw [← map_comp, hs, map_comp, map_comp, Category.assoc, Category.assoc] at he
  exact he

open TauCeti.Huber TauCeti.AdicSpace

variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [CompleteSpace R] [T0Space R] [IsHuberRing R]
    {P : TauCeti.Huber.Pair R} {hP : IsSheafyForEveryPresentation P.plus}

/-- On a complete affinoid target, equality on the image of the two
dense discrete families already forces equality on the two full sheets. -/
theorem affinoid_agrees (hI : SupportIdeal I) (g : chart F p Double ⟶ ofPair P hP)
    (h : j F p I ≫ g = k F p I ≫ g) :
    ProfiniteChart.map F p left ≫ g = ProfiniteChart.map F p right ≫ g := by
  apply (ofPairHomEquiv hP (sheafy F p K)).injective
  apply TauCeti.Huber.Pair.Hom.ext
  apply RingHom.ext
  intro a
  apply ContinuousMap.ext
  refine congrFun (denseRange_pure.equalizer (ContinuousMap.continuous _)
    (ContinuousMap.continuous _) ?_)
  funext n
  let f : C(Unit, K) := ContinuousMap.const _ (pt n)
  have hf : ∀ t, f t ∈ locus I :=
    fun _ ↦ (bar_le_iff hI _).mpr (hI.fin (Set.finite_singleton n))
      (show pt n ∈ bar {n} from Ultrafilter.mem_pure.mpr rfl)
  have he := congrArg (ofPairHomEquiv hP (sheafy F p Unit)) (invariant_on F p I g h f hf)
  rw [ofPairHomEquiv_comp hP (sheafy F p K) (sheafy F p Unit),
    ofPairHomEquiv_comp hP (sheafy F p K) (sheafy F p Unit)] at he
  have hc : ofPairHomEquiv (sheafy F p K) (sheafy F p Unit) (ProfiniteChart.map F p f) =
      pull F f := ofPairHomEquiv_comapOfPair _ _ _
  rw [hc] at he
  have ht := congrArg (fun ψ ↦ ψ.toRingHom a ()) he
  rw [TauCeti.Huber.Pair.Hom.toRingHom_comp, TauCeti.Huber.Pair.Hom.toRingHom_comp] at ht
  exact ht

theorem affinoid_factor (hI : SupportIdeal I) (g : chart F p Double ⟶ ofPair P hP)
    (h : j F p I ≫ g = k F p I ≫ g) :
    ProfiniteChart.map F p coord ≫ ProfiniteChart.map F p left ≫ g = g := by
  have he := affinoid_agrees F p I hI g h
  apply (ofPairHomEquiv hP (sheafy F p Double)).injective
  rw [ofPairHomEquiv_comp hP (sheafy F p K) (sheafy F p Double),
    ofPairHomEquiv_comp hP (sheafy F p Double) (sheafy F p K)]
  have h' := congrArg (ofPairHomEquiv hP (sheafy F p K)) he
  rw [ofPairHomEquiv_comp hP (sheafy F p Double) (sheafy F p K),
    ofPairHomEquiv_comp hP (sheafy F p Double) (sheafy F p K),
    ProfiniteChart.map, ProfiniteChart.map, ofPairHomEquiv_comapOfPair,
    ofPairHomEquiv_comapOfPair] at h'
  rw [ProfiniteChart.map, ProfiniteChart.map, ofPairHomEquiv_comapOfPair,
    ofPairHomEquiv_comapOfPair]
  apply TauCeti.Huber.Pair.Hom.ext
  rw [TauCeti.Huber.Pair.Hom.toRingHom_comp, TauCeti.Huber.Pair.Hom.toRingHom_comp]
  ext a z
  let u := (ofPairHomEquiv hP (sheafy F p Double) g).toRingHom a
  change u (left (coord z)) = u z
  rcases covering z with hz | hz
  · exact congrArg u hz
  · have H := congrArg (fun ψ ↦ ψ.toRingHom a (coord z)) h'
    rw [TauCeti.Huber.Pair.Hom.toRingHom_comp, TauCeti.Huber.Pair.Hom.toRingHom_comp] at H
    exact H.trans (congrArg u hz)

/-- All affinoid adic targets, including those originally given with
an incomplete presentation. -/
theorem factor_of_isAffinoid (hI : SupportIdeal I) (hY : Y.obj.isAffinoid)
    (g : chart F p Double ⟶ Y) (h : j F p I ≫ g = k F p I ≫ g) :
    ProfiniteChart.map F p coord ≫ ProfiniteChart.map F p left ≫ g = g := by
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, hs, ⟨e⟩⟩ := hY.exists_complete_isSheaf
    (PreAdicSpace.isAdic_iff.mp Y.property).1
  have hS : IsSheafyForEveryPresentation S.plus :=
    (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mpr
      ⟨S.isRingOfIntegralElements, hs⟩
  let e' : Y ≅ ofPresentation S P hP hs := ObjectProperty.isoMk PreAdicSpace.isAdic e
  let e'' : Y ≅ ofPair S hS := e' ≪≫ (ofPairIsoOfPresentation S hS P hP).symm
  rw [← cancel_mono e''.hom, Category.assoc, Category.assoc]
  exact affinoid_factor F p I hI (g ≫ e''.hom) (by rw [← Category.assoc, h, Category.assoc])

/-- For every support ideal the projection to the perfectoid Stone chart
is universal for invariant maps into affinoid adic spaces. -/
theorem quotient_affinoid (hI : SupportIdeal I) (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    UniversalQuotient (fun Z ↦ Z.obj.isAffinoid) σ (project F p I) := by
  have Z := po (j F p I) (k F p I)
  constructor
  · apply Z.hom_ext
    · change sheet F p I false ≫ _ = sheet F p I false ≫ _
      rw [← Category.assoc, hl, sheet_project, sheet_project]
    · change sheet F p I true ≫ _ = sheet F p I true ≫ _
      rw [← Category.assoc, hr, sheet_project, sheet_project]
  intro W hW f hf
  let g := sheet F p I false ≫ f
  have he : sheet F p I true ≫ f = g := by rw [← hl, Category.assoc, hf]
  have hg : j F p I ≫ g = k F p I ≫ g := by
    change j F p I ≫ sheet F p I false ≫ f = _
    rw [← Category.assoc, Z.w, Category.assoc]
    exact congrArg (fun t ↦ k F p I ≫ t) he
  have hh := factor_of_isAffinoid F p I hI hW g hg
  refine ⟨ProfiniteChart.map F p left ≫ g, Z.hom_ext ?_ ?_, ?_⟩
  · change sheet F p I false ≫ _ = _
    rw [← Category.assoc, sheet_project]
    exact hh
  · change sheet F p I true ≫ _ = _
    rw [← Category.assoc, sheet_project]
    exact hh.trans he.symm
  · intro v hv
    change v = ProfiniteChart.map F p left ≫ sheet F p I false ≫ f
    rw [← Category.assoc]
    change v = probeMap F p I ≫ f
    rw [← hv, ← Category.assoc, probe_project, Category.id_comp]

/-- An actual quasi-compact, non-quasi-separated analytic adic space
covered by two affinoid perfectoids and the involution on it. -/
theorem result (hI : SupportIdeal I) (hp : Set.univ ∉ I) :
    (actionSpace F p I).IsAnalytic ∧ CompactSpace (actionSpace F p I).obj ∧
    ¬ QuasiSeparatedSpace (actionSpace F p I).obj ∧
    ∃ σ : actionSpace F p I ⟶ actionSpace F p I,
      σ ≫ σ = 𝟙 _ ∧ σ ≠ 𝟙 _ ∧ sheet F p I false ≫ σ = sheet F p I true ∧
      sheet F p I true ≫ σ = sheet F p I false ∧
      UniversalQuotient (fun Z ↦ Z.obj.isAffinoid) σ (project F p I) := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p I
  exact ⟨action_analytic F p I, action_compact F p I, action_not_quasiSeparated F p I hI hp,
    σ, hσ, action_nontrivial F p I hp hI σ hl, hl, hr, quotient_affinoid F p I hI σ hl hr⟩

end ScottishSixteen.Twisted
end
