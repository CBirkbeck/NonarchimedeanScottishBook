module
public import LocalPerfectoid.Questions.Q18.Normalizer

/-! # Smallness of the sheaf quotient and epimorphisms of local systems -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

namespace Quot
variable {L K : AbSheaf (S := S)} {M N : Type} [AddCommGroup M] [AddCommGroup N]
    [Finite M] [Finite N] [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    (h : FiniteLocal L M) (h' : FiniteLocal K N) (f : L ⟶ K)

include h h' in
theorem small_at (U : Etale S) (u : (space U).obj) :
    ∃ (T : Etale S) (a : T ⟶ U) (x : (space T).obj),
      base a x = u ∧ _root_.Small.{0} (group f T) := by
  obtain ⟨V, a, v, hv, ⟨e⟩⟩ := trivial_at h U u
  obtain ⟨Y, c, y, hy, ⟨g⟩⟩ := trivial_at h' V v
  obtain ⟨T, i, t, ht, hi⟩ := fibreMap_constant f (e.pull c) g y
  obtain ⟨D⟩ := normalize ((e.pull c).pull i) (g.pull i) _ hi
  exact ⟨T, i ≫ c ≫ a,
    t, by rw [base_apply, ht, base_apply, hy, hv], small_of_surjective D.surjective⟩

include h h' in
theorem small_sections (U : Etale S) : _root_.Small.{0} (group f U) := by
  choose T a t ha ht using small_at h h' f U
  have hc : Sieve.ofArrows T a ∈ etaleSite S U := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    exact fun u ↦ ⟨u, t u, ha u⟩
  let eval : group f U → ∀ u, group f (T u) := fun z u ↦ (big f).obj.map (a u).op z
  have : ∀ u, _root_.Small.{0} (group f (T u)) := ht
  apply small_of_injective (f := eval)
  intro x y he
  apply ((sheaf f).isSheafFor _ hc).isSeparatedFor.ext
  rintro _ _ ⟨u⟩
  exact congrFun he u

abbrev enlarge (S : Pair R) := sheafCompose (etaleSite S) up

include h h' in
theorem descent : (enlarge S).essImage (big f) := by
  have hv (X : (Etale S)ᵒᵖ) : up.essImage ((big f).obj.obj X) := by
    let G := (big f).obj.obj X
    have : _root_.Small.{0} G := small_sections h h' f X.unop
    refine ⟨AddCommGrpCat.of (Shrink.{0} G), ⟨AddEquiv.toAddCommGrpIso ?_⟩⟩
    exact AddEquiv.ulift.trans Shrink.addEquiv
  let P := Functor.essImage.liftFunctor (big f).obj up hv
  let e : P ⋙ up ≅ (big f).obj := Functor.essImage.liftFunctorCompIso _ _ hv
  have hp : Presheaf.IsSheaf (etaleSite S) P :=
    Presheaf.isSheaf_of_isSheaf_comp _ _ up
      ((Presheaf.isSheaf_of_iso_iff e).mpr (big f).property)
  exact ⟨⟨P, hp⟩, ⟨ObjectProperty.isoMk _ e⟩⟩

include h h' in
theorem cancel [Epi f] (u v : (enlarge S).obj K ⟶ big f)
    (e : (enlarge S).map f ≫ u = (enlarge S).map f ≫ v) : u = v := by
  obtain ⟨D, ⟨i⟩⟩ := descent h h' f
  let F := enlarge S
  let a := F.preimage (u ≫ i.inv)
  let b := F.preimage (v ≫ i.inv)
  have ha : (enlarge S).map a = u ≫ i.inv := F.map_preimage _
  have hb : (enlarge S).map b = v ≫ i.inv := F.map_preimage _
  have hab : a = b := by
    apply (cancel_epi f).mp
    apply (enlarge S).map_injective
    rw [Functor.map_comp, Functor.map_comp, ha, hb, ← Category.assoc, ← Category.assoc, e]
  exact (cancel_mono i.inv).mp (ha.symm.trans ((congrArg F.map hab).trans hb))

include h h' in
theorem zero [Epi f] : bigMap f = 0 := by
  apply cancel h h' f
  rw [Limits.comp_zero]
  apply Sheaf.hom_ext
  ext U x
  exact kill f (U := U.unop) x.down

include h h' in
theorem epi_surjective [Epi f] : Sheaf.IsLocallySurjective f := by
  constructor
  intro U z
  apply kernel f z
  change (bigMap f).hom.app (op U) (ULift.up z) = 0
  rw [zero h h' f]
  rfl

end Quot
end ScottishEighteen.Affinoid.Site
end
