module

public import LocalPerfectoid.Questions.Q18.Clopen
public import Mathlib.Topology.LocallyConstant.Basic

/-! # Geometric fibres, joint surjectivity and connectedness of finite étale covers -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory AlgebraicGeometry
open TopologicalSpace

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]

theorem families {I : Type*} {X : Covers S} {Y : I → Covers S} (f : ∀ i, Y i ⟶ X) :
    (∀ t : (geometricFibre S x).obj X, ∃ i, t ∈ Set.range ((geometricFibre S x).map (f i))) ↔
      ∀ y, ∃ i, y ∈ Set.range (f i).hom.left.hom.base := by
  rw [← adic_cover_iff S x f, FibreSite.covers]
  constructor
  · intro h t
    obtain ⟨i, hi⟩ := h t
    exact ⟨_, f i, Sieve.ofArrows_mk _ _ i, hi⟩
  · intro h t
    obtain ⟨V, g, ⟨_, b, _, ⟨i⟩, rfl⟩, v, rfl⟩ := h t
    exact ⟨i, (geometricFibre S x).map b v, by rw [Functor.map_comp, FintypeCat.comp_apply]⟩

theorem inhabited_iff (X : Covers S) :
    Nonempty ((geometricFibre S x).obj X) ↔ Nonempty X.obj.left.obj := by
  have h := families S x (X := X) (Y := fun _ : Empty ↦ X) (fun _ ↦ 𝟙 X)
  constructor
  · rintro ⟨t⟩
    by_contra! hz
    exact (h.mpr (fun y ↦ isEmptyElim y) t).choose.elim
  · rintro ⟨y⟩
    by_contra! hz
    exact (h.mp (fun t ↦ isEmptyElim t) y).choose.elim

theorem transitive_connected (X : Covers S) (t : (geometricFibre S x).obj X)
    (h : ∀ s, ∃ g : Aut (geometricFibre S x), g.asIso.hom.app X t = s) :
    ConnectedSpace X.obj.left.obj := by
  refine { toNonempty := (inhabited_iff S x X).mp ⟨t⟩, toPreconnectedSpace := ?_ }
  refine preconnectedSpace_iff_clopen.mpr fun U hU ↦ ?_
  by_cases hn : U.Nonempty
  · right
    let V : Opens X.obj.left.obj := ⟨U, hU.2⟩
    let i := X.obj.left.ofRestrict V
    have hi : AdicSpace.IsFiniteEtale i :=
      clopen_finite _ (etale_cover S X).isAnalytic_source V hU.1
    let W : Covers S := ⟨Over.mk (i ≫ X.obj.hom),
      (covers_iff S _).mpr (composite S X i hi)⟩
    let a : W ⟶ X := ObjectProperty.homMk (Over.homMk i rfl)
    obtain ⟨v⟩ := (inhabited_iff S x W).mpr ⟨⟨hn.choose, hn.choose_spec⟩⟩
    obtain ⟨g, hg⟩ := h ((geometricFibre S x).map a v)
    have hfull : Function.Surjective ((geometricFibre S x).map a) := by
      intro s
      obtain ⟨k, hk⟩ := h s
      let m := k * g⁻¹
      refine ⟨m.asIso.hom.app W v, ?_⟩
      have e : m.asIso.hom.app X ((geometricFibre S x).map a v) = s := by
        rw [← hg]
        change k.asIso.hom.app X (g.asIso.inv.app X (g.asIso.hom.app X t)) = s
        rw [Iso.hom_inv_id_app_apply, hk]
      exact (ConcreteCategory.congr_hom (m.asIso.hom.naturality a) v).symm.trans e
    have hw := (families S x (X := X) (Y := fun _ : Unit ↦ W) (fun _ ↦ a)).mp
      (fun y ↦ ⟨(), hfull y⟩)
    apply Set.eq_univ_of_forall
    intro y
    obtain ⟨_, hy⟩ := hw y
    exact (show Set.range i.hom.base = U from range_ofRestrict X.obj.left V) ▸
      (show y ∈ Set.range i.hom.base from hy)
  · exact Or.inl (Set.not_nonempty_iff_eq_empty.mp hn)

end ScottishEighteen.Affinoid
end
