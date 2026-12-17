module
public import LocalPerfectoid.Questions.Q16.Twisted
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
public import TauCeti.RingTheory.Huber.Henselian.Basic

/-! # A quotient for every adic target

Morphisms from a profinite perfectoid chart to an arbitrary adic space
are detected by restrictions to the field-valued points. This also
works for non-quasi-separated targets.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.ProfiniteChart
open TauCeti TauCeti.AdicSpace TauCeti.Huber TauCeti.ValuationSpectrum
  CategoryTheory TopologicalSpace
open scoped Classical

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    {Y : AdicSpace.{0}}

def test (t : T) := ProfiniteChart.map F p (ContinuousMap.const Unit t)

omit [T2Space T] [TotallyDisconnectedSpace T] in
theorem test_comp {V : Type} [TopologicalSpace V] [CompactSpace V]
    (t : T) (f : C(T, V)) : test F p t ≫ ProfiniteChart.map F p f = test F p (f t) := by
  rw [test, ← map_comp]
  rfl

section Affinoid
variable {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [CompleteSpace R] [T0Space R] [IsHuberRing R]
    {P : TauCeti.Huber.Pair R} {hP : IsSheafyForEveryPresentation P.plus}

omit [T2Space T] [TotallyDisconnectedSpace T] in
theorem test_ext_ofPair (f g : chart F p T ⟶ ofPair P hP)
    (h : ∀ t : T, test F p t ≫ f = test F p t ≫ g) : f = g := by
  apply (ofPairHomEquiv hP (sheafy F p T)).injective
  apply TauCeti.Huber.Pair.Hom.ext
  apply RingHom.ext
  intro a
  apply ContinuousMap.ext
  intro t
  have he := congrArg (ofPairHomEquiv hP (sheafy F p Unit)) (h t)
  rw [ofPairHomEquiv_comp hP (sheafy F p T) (sheafy F p Unit),
    ofPairHomEquiv_comp hP (sheafy F p T) (sheafy F p Unit),
    test, ProfiniteChart.map, ofPairHomEquiv_comapOfPair] at he
  have ht := congrArg (fun ψ ↦ ψ.toRingHom a ()) he
  rw [TauCeti.Huber.Pair.Hom.toRingHom_comp, TauCeti.Huber.Pair.Hom.toRingHom_comp] at ht
  exact ht

theorem fix_pair (f : ofPair P hP ⟶ chart F p T)
    {U : Set T} (hu : IsClopen U) (r : C(T, T)) (hr : ∀ x ∈ U, r x = x)
    (hf : ∀ x, (points F p T).symm (f.hom.base x) ∈ U) :
    f ≫ ProfiniteChart.map F p r = f := by
  let φ := ofPairHomEquiv (sheafy F p T) hP f
  have hφ (x : spa P.plus) : φ.spaComap x = point ((points F p T).symm
      (f.hom.base ((ofPairHomeomorph P hP).symm x))) := by
    have h := comapOfPair_base_ofPairHomeomorph_symm (sheafy F p T) hP φ x
    dsimp only [φ] at h
    rw [comapOfPair_ofPairHomEquiv] at h
    apply (ofPairHomeomorph _ (sheafy F p T)).symm.injective
    rw [← h]
    exact ((points F p T).apply_symm_apply _).symm
  have : IsHenselian R := isHenselian_of_completeSpace
  have hc : IsUnit (φ.toRingHom (chi F hu)) := by
    apply (isUnit_iff_forall_mem_spa_notMem_supp _ P.isRingOfIntegralElements _).mpr
    intro v hv
    suffices hh : chi F hu ∉ (φ.spaComap ⟨v, hv⟩).val.supp by
      rw [Pair.Hom.spaComap_val, supp_comap, Ideal.mem_comap] at hh
      exact hh
    rw [hφ, point_mem_supp, chi_apply, ite_eq_left (hf _)]
    exact one_ne_zero
  apply (ofPairHomEquiv (sheafy F p T) hP).injective
  rw [ofPairHomEquiv_comp (sheafy F p T) (sheafy F p T) hP,
      ProfiniteChart.map, ofPairHomEquiv_comapOfPair]
  apply TauCeti.Huber.Pair.Hom.ext
  rw [TauCeti.Huber.Pair.Hom.toRingHom_comp]
  apply RingHom.ext
  intro g
  apply hc.mul_right_cancel
  change φ.toRingHom ((pull F r).toRingHom g) * _ = φ.toRingHom g * _
  rw [← map_mul, ← map_mul]
  apply congrArg φ.toRingHom
  ext t
  simp only [mul_apply, chi_apply]
  split
  · rename_i ht
    change g (r t) * _ = _
    rw [hr _ ht]
  · simp

end Affinoid

private theorem on_affine (Y : AdicSpace.{0}) (hY : Y.obj.isAffinoid)
    (H : AdicSpace.{0} → Prop)
    (h : ∀ {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
      [IsTopologicalRing R] [CompleteSpace R] [T0Space R] [IsHuberRing R]
      (P : TauCeti.Huber.Pair R) (hP : IsSheafyForEveryPresentation P.plus),
      (Y ≅ ofPair P hP) → H Y) : H Y := by
  obtain ⟨A, _, _, _, _, _, _, _, S, P, hP, hs, ⟨e⟩⟩ := hY.exists_complete_isSheaf
    (PreAdicSpace.isAdic_iff.mp Y.property).1
  have hS : IsSheafyForEveryPresentation S.plus :=
    (isSheafyForEveryPresentation_iff_isRingOfIntegralElements_and_isSheaf P).mpr
      ⟨S.isRingOfIntegralElements, hs⟩
  let e' : Y ≅ ofPresentation S P hP hs := ObjectProperty.isoMk PreAdicSpace.isAdic e
  exact h S hS (e' ≪≫ (ofPairIsoOfPresentation S hS P hP).symm)

theorem around (Y : AdicSpace.{0}) (x : Y.obj) (U : Set Y.obj) (h : U ∈ nhds x) :
    ∃ V : Opens Y.obj, x ∈ V ∧ (V : Set Y.obj) ⊆ U ∧ (Y.restrict V).obj.isAffinoid := by
  have hb := PreAdicSpace.isBasis_affinoidOpens (PreAdicSpace.isAdic_iff.mp Y.property).2
  obtain ⟨_, ⟨V, hV, rfl⟩, hx, hu⟩ := IsTopologicalBasis.mem_nhds_iff hb |>.mp h
  exact ⟨V, hx, hu, (PreAdicSpace.mem_propOpens_iff _).mp hV⟩

omit [T2Space T] [TotallyDisconnectedSpace T] in
theorem affinoid_ext (hy : Y.obj.isAffinoid) (f g : chart F p T ⟶ Y)
    (h : ∀ t : T, test F p t ≫ f = test F p t ≫ g) : f = g := by
  apply on_affine Y hy (fun _ ↦ f = g)
  intro R _ _ _ _ _ _ _ S hS e
  rw [← cancel_mono e.hom]
  exact test_ext_ofPair F p _ _ fun t ↦ by rw [← Category.assoc, h, Category.assoc]

theorem fix_affine (hy : Y.obj.isAffinoid) (f : Y ⟶ chart F p T)
    {U : Set T} (hu : IsClopen U) (r : C(T, T)) (hr : ∀ x ∈ U, r x = x)
    (hf : ∀ x, (points F p T).symm (f.hom.base x) ∈ U) :
    f ≫ ProfiniteChart.map F p r = f := by
  apply on_affine Y hy (fun _ ↦ f ≫ ProfiniteChart.map F p r = f)
  intro R _ _ _ _ _ _ _ S hS e
  rw [← cancel_epi e.inv, ← Category.assoc]
  exact fix_pair F p _ hu r hr fun x ↦ hf (e.inv.hom.base x)

omit [T2Space T] [TotallyDisconnectedSpace T] in
theorem common_affine (f g : chart F p T ⟶ Y)
    (h : ∀ t : T, test F p t ≫ f = test F p t ≫ g)
    (V : Opens Y.obj) (hv : (Y.restrict V).obj.isAffinoid)
    (hf : ∀ x, f.hom.base x ∈ V) (hg : ∀ x, g.hom.base x ∈ V) : f = g := by
  have lift (a : chart F p T ⟶ Y) (ha : ∀ x, a.hom.base x ∈ V) :
      ∃ b : chart F p T ⟶ Y.restrict V, b ≫ Y.ofRestrict V = a := by
    have hs : Set.range a.hom.base ⊆ Set.range (Y.ofRestrict V).hom.base := by
      rw [range_ofRestrict]
      rintro _ ⟨x, rfl⟩
      exact ha x
    exact ⟨ObjectProperty.homMk (PreAdicSpace.IsOpenImmersion.lift _ _ hs),
      ObjectProperty.hom_ext _ (PreAdicSpace.IsOpenImmersion.lift_fac _ _ hs)⟩
  obtain ⟨a, ha⟩ := lift f hf
  obtain ⟨b, hb⟩ := lift g hg
  have he : a = b := by
    apply affinoid_ext F p hv
    intro t
    apply ObjectProperty.hom_ext
    rw [← cancel_mono (Y.ofRestrict V).hom]
    exact congrArg (fun z ↦ z.hom) (show (test F p t ≫ a) ≫ Y.ofRestrict V =
      (test F p t ≫ b) ≫ Y.ofRestrict V by rw [Category.assoc, ha, h, Category.assoc, hb])
  rw [← ha, ← hb, he]

/-- The field-valued probes jointly detect morphisms into every adic space. -/
theorem test_ext (f g : chart F p T ⟶ Y)
    (h : ∀ t : T, test F p t ≫ f = test F p t ≫ g) : f = g := by
  let X := chart F p T
  have he (x : X.obj) : f.hom.base x = g.hom.base x := by
    obtain ⟨t, rfl⟩ := (points F p T).surjective x
    have ht := congrArg (fun z ↦ z.hom.base (points F p Unit ())) (h t)
    have hm := map_points F p (ContinuousMap.const Unit t) ()
    change (test F p t).hom.base _ = points F p T t at hm
    change f.hom.base ((test F p t).hom.base _) = g.hom.base ((test F p t).hom.base _) at ht
    rwa [hm] at ht
  apply ObjectProperty.hom_ext
  apply PreAdicSpace.hom_ext_of_forall_exists_isOpenImmersion
    (PreAdicSpace.isAdic_iff.mp X.property).1
  intro x
  obtain ⟨t, rfl⟩ := (points F p T).surjective x
  obtain ⟨V, hx, _, hv⟩ := around Y (f.hom.base (points F p T t)) Set.univ Filter.univ_mem
  obtain ⟨U, hu, ht, hs⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    ((V.isOpen.preimage (f.hom.base.hom.continuous.comp (points F p T).continuous)).mem_nhds
      (x := t) hx)
  change IsClopen U at hu
  let r : C(T, T) := ⟨U.piecewise id (fun _ ↦ t), continuous_piecewise
    (by rw [isClopen_iff_frontier_eq_empty.mp hu]; simp) continuous_id.continuousOn
    continuous_const.continuousOn⟩
  have hr (s : T) (h : s ∈ U) : r s = s := Set.piecewise_eq_of_mem U id (fun _ ↦ t) h
  have hf (x : X.obj) : (ProfiniteChart.map F p r ≫ f).hom.base x ∈ V := by
    obtain ⟨s, rfl⟩ := (points F p T).surjective x
    change f.hom.base ((ProfiniteChart.map F p r).hom.base _) ∈ V
    rw [map_points]
    apply hs
    by_cases hm : s ∈ U
    · rwa [hr s hm]
    · change U.piecewise id (fun _ ↦ t) s ∈ U
      simpa [Set.piecewise, hm] using ht
  have hg (x : X.obj) : (ProfiniteChart.map F p r ≫ g).hom.base x ∈ V := by
    change g.hom.base ((ProfiniteChart.map F p r).hom.base x) ∈ V
    rw [← he]
    exact hf x
  have hh := common_affine F p (ProfiniteChart.map F p r ≫ f)
      (ProfiniteChart.map F p r ≫ g)
      (fun s ↦ by rw [← Category.assoc, test_comp, ← Category.assoc, test_comp, h]) V hv hf hg
  obtain ⟨W, hw, hsub, ha⟩ := around X (points F p T t)
    ((points F p T).symm ⁻¹' U)
    ((hu.isOpen.preimage (points F p T).symm.continuous).mem_nhds (by simpa using ht))
  have hd := fix_affine F p ha (X.ofRestrict W) hu r hr
    (fun x ↦ hsub (by rw [ofRestrict_base_apply]; exact x.property))
  refine ⟨_, (X.ofRestrict W).hom, inferInstance, ?_, ?_⟩
  · rw [range_ofRestrict]
    exact hw
  · exact congrArg (fun z ↦ z.hom) (show X.ofRestrict W ≫ f = X.ofRestrict W ≫ g by
      rw [← hd, Category.assoc, hh, ← Category.assoc, hd])

end ScottishSixteen.ProfiniteChart
end
