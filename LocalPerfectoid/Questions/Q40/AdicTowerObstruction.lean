module
public import LocalPerfectoid.Questions.Q40.AdicTowerAtlas
public import LocalPerfectoid.Questions.Q40.AdicTowerLimit
public import LocalPerfectoid.Questions.Q40.AdicTowerTilde

/-!
# Ruling out a perfectoid tilde-limit

Transport the approximation ring to a chosen presentation of the target.
For a putative perfectoid tilde-limit the chart through any chosen point
would then be perfect, open and satisfy density on that presentation.
The contracted Gauss estimate precludes this at the origin.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Tower
noncomputable section
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.AdicSpace
  LocalPerfectoid.Fibres CategoryTheory TopologicalSpace Opposite

set_option maxHeartbeats 2000000

theorem fromAffinoids_comp {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (S : Pair R) (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
    {X Y : PreAdicSpace.{0}} (f : affine Q S hQ ⟶ X) (e : X ≅ Y) :
    fromAffinoids S Q hQ f ⊆ fromAffinoids S Q hQ (f ≫ e.hom) := by
  rintro r ⟨V,ha,hv,s,rfl⟩
  have hai := PreAdicSpace.isAffinoid.prop_of_iso (PreAdicSpace.restrictIso e V) ha
  let L := (Opens.map e.inv.base).obj V
  have hi (y) : (f ≫ e.hom).base y ∈ L := by
    change e.inv.base ((f ≫ e.hom).base y) ∈ V
    rw [← PreAdicSpace.comp_base_apply,Category.assoc,e.hom_inv_id,Category.comp_id]
    exact hv y
  refine ⟨L,hai,hi,(PreAdicSpace.toRingPresheafedSpaceHom e.inv.toHom).c.app (op V) s,?_⟩
  have hh : ∀ y, ((f ≫ e.hom) ≫ e.inv).base y ∈ V := hi
  have he : localPull ((f ≫ e.hom) ≫ e.inv) V hh s = localPull f V hv s := by
    generalize_proofs
    revert hh
    rw [Category.assoc,e.hom_inv_id,Category.comp_id]
    exact fun _ => rfl
  rw [← he]
  rfl

theorem approximation_subset {Z X : AdicSpace.{0}} (π : ℕ → (Z ⟶ X))
    (hc : ∀ n, π (n+1) ≫ 𝟙 X = π n)
    {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    (T : Pair A) (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ T.plus)
    (u : X.obj ≅ affine P T hP)
    {R : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    (S : Pair R) (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
    (i : affine Q S hQ ⟶ Z.obj) :
    (approximation π S Q hQ i : Set R) ⊆
      fromOpens T.isRingOfIntegralElements.isPowerBounded_of_mem hP
        S.isRingOfIntegralElements.isPowerBounded_of_mem hQ ((i ≫ (π 0).hom) ≫ u.hom) := by
  apply Set.Subset.trans _ (colimit_subset S Q hQ _ _ _)
  apply Subring.closure_mono
  apply Set.iUnion_subset
  intro n
  rw [projection_eq π hc n]
  exact fromAffinoids_comp _ _ _ _ u

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    (T : Pair A) (hs : IsSheafyForEveryPresentation T.plus)

theorem chart_of_limit (p : ℕ) [Fact p.Prime] [CharP A p] (x : spa T.plus)
    (P : PairOfDefinition A) (hP : P.ringOfDefinition ≤ T.plus)
    (h : HasPerfectoidIdentityLimit (ofPair T hs)) :
    ∃ (R : Type) (_ : CommRing R) (_ : UniformSpace R) (_ : IsUniformAddGroup R)
      (_ : IsTopologicalRing R) (_ : IsTateRing R) (_ : CompleteSpace R) (_ : T2Space R)
      (_ : CharP R p) (_ : PerfectRing R p)
      (S : Pair R) (Q : PairOfDefinition R) (hQ : Q.ringOfDefinition ≤ S.plus)
      (f : affine Q S hQ ⟶ affine P T hP),
      IsOpenMap f.base ∧ (∃ y, f.base y = x) ∧
      Dense (fromOpens T.isRingOfIntegralElements.isPowerBounded_of_mem hP
        S.isRingOfIntegralElements.isPowerBounded_of_mem hQ f) := by
  obtain ⟨Z,π,hc,ha,ht,hd⟩ := h
  let u : (ofPair T hs).obj ≅ affine P T hP :=
    PreAdicSpace.isAdic.ι.mapIso (ofPairIsoOfPresentation T hs P hP)
  let φ := (π 0).hom ≫ u.hom
  let k := TopCat.homeoOfIso (PreAdicSpace.forgetToTop.mapIso u)
  have hφ : IsHomeomorph φ.base := k.isHomeomorph.comp (homeo_zero π hc ht)
  obtain ⟨z,hz⟩ := hφ.bijective.2 x
  obtain ⟨R,_,_,_,_,_,_,_,S,Q,hQ,hsh,W,e,hw,hdens⟩ := hd z
  let i := e.hom ≫ Z.obj.ofRestrict W.isOpenEmbedding
  let f := (i ≫ (π 0).hom) ≫ u.hom
  let l := TopCat.homeoOfIso (PreAdicSpace.forgetToTop.mapIso e)
  have ho : IsOpenMap f.base := hφ.isOpenMap.comp (W.isOpenEmbedding.isOpenMap.comp l.isOpenMap)
  let y : spa S.plus := l.symm ⟨z,hw⟩
  have hy : f.base y = x := by
    change φ.base (W.inclusion' (l (l.symm ⟨z,hw⟩))) = x
    exact (congrArg (fun t => φ.base (W.inclusion' t)) (l.apply_symm_apply ⟨z,hw⟩)).trans hz
  let j := φ.appTop.comp (sectionsEquiv T P hP).symm.toRingHom
  let ψ := (sectionsEquiv S Q hQ).toRingHom.comp (i.appTop.comp j)
  have : Nontrivial R := ⟨⟨0,1,fun he => by
    have hv := congrArg y.val.valuation he
    simp at hv⟩⟩
  have hr : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    simpa only [map_natCast,map_zero] using congrArg ψ (CharP.cast_eq_zero A p))
  have hp := perfect_for_chart p j ha S Q hQ hsh W e
  exact ⟨R,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,hr,hp,S,Q,hQ,f,ho,⟨y,hy⟩,hdens.mono (approximation_subset π hc T P hP u S Q hQ i)⟩

end
end LocalPerfectoid.ScottishBook.Tower
