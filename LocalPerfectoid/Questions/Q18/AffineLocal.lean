module

public import LocalPerfectoid.Questions.Q18.Effective
public import LocalPerfectoid.Questions.Q18.FullSite

/-! # Effective descent on finite étale algebras over an affinoid open -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open Effective

variable {R A : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R]
    [IsTateRing R] [CompleteSpace R] [T2Space R] [IsStablyUniform R] {S : Pair R}
    [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] {T : Pair A}
    (r : overBase T ⟶ overBase S) [PreAdicSpace.IsOpenImmersion r.hom]

/-- Test the étale sheaf on finite étale covers of an affinoid open. -/
def tests : Covers T ⥤ Etale S where
  obj X := ⟨Over.mk (X.obj.hom ≫ r), (IsEtaleLocalDescription.of_isFiniteEtale
      (etale_cover T X)).comp_isOpenImmersion r (IsAnalytic.ofPair _ _)⟩
  map f := ObjectProperty.homMk (Over.homMk f.hom.left
    (by simp only [Over.mk_hom, ← Category.assoc, Over.w]))
  map_id X := InducedCategory.hom_ext (Over.OverMorphism.ext rfl)
  map_comp f g := InducedCategory.hom_ext (Over.OverMorphism.ext rfl)

def testAlgebras (P : (Etale S)ᵒᵖ ⥤ Type) : CommAlgCat.FiniteEtale.{0} A ⥤ Type :=
  ((equivalence T).functor ⋙ tests r).rightOp ⋙ P

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

theorem test_square {X Y Z : Covers T} (f : X ⟶ Z) (g : Y ⟶ Z)
    {U : Etale S} (a : U ⟶ (tests r).obj X) (b : U ⟶ (tests r).obj Y)
    (e : a ≫ (tests r).map f = b ≫ (tests r).map g) :
    ∃ (W : Covers T) (p : W ⟶ X) (q : W ⟶ Y) (c : U ⟶ (tests r).obj W),
      p ≫ f = q ≫ g ∧ c ≫ (tests r).map p = a ∧ c ≫ (tests r).map q = b := by
  obtain ⟨W, p, q, hw, hp⟩ := ambient_square T f g
  have h : a.hom.left ≫ f.hom.left = b.hom.left ≫ g.hom.left :=
    congrArg (fun k ↦ k.hom.left) e
  let l := hp.lift a.hom.left b.hom.left h
  have h₁ : l ≫ p.hom.left = a.hom.left := hp.lift_fst _ _ _
  have h₂ : l ≫ q.hom.left = b.hom.left := hp.lift_snd _ _ _
  have he : l ≫ W.obj.hom ≫ r = U.obj.hom := by
    rw [← Over.w p.hom, Category.assoc, ← Category.assoc, h₁]
    exact Over.w a.hom
  let c : U ⟶ (tests r).obj W := ObjectProperty.homMk (Over.homMk l he)
  exact ⟨W, p, q, c, hw, InducedCategory.hom_ext (Over.OverMorphism.ext h₁),
    InducedCategory.hom_ext (Over.OverMorphism.ext h₂)⟩

theorem descent_tests {P : (Etale S)ᵒᵖ ⥤ Type} (h : Presieve.IsSheaf (etaleSite S) P)
    {X Y : Covers T} (p : Y ⟶ X) (hp : Function.Surjective p.hom.left.hom.base) :
    Function.Injective (P.map ((tests r).map p).op) ∧
      ∀ x : P.obj (op ((tests r).obj Y)),
      (∀ {Z : Covers T} (f g : Z ⟶ Y), f ≫ p = g ≫ p →
        P.map ((tests r).map f).op x = P.map ((tests r).map g).op x) →
        ∃ y, P.map ((tests r).map p).op y = x := by
  let o := fun _ : Unit ↦ (tests r).obj Y
  let t := fun _ : Unit ↦ (tests r).map p
  have hc : Sieve.ofArrows o t ∈ etaleSite S ((tests r).obj X) := by
    apply Precoverage.generate_mem_toGrothendieck
    rw [Presieve.ofArrows_mem_comap_jointlySurjectivePrecoverage_iff]
    intro z
    exact ⟨(), hp z⟩
  constructor
  · intro a b hab
    exact (h.isSheafFor _ hc).isSeparatedFor.ext fun _ _ ⟨u⟩ ↦ hab
  · intro x hx
    obtain ⟨y, hy, -⟩ := (Presieve.isSheafFor_arrows_iff _ _).mp
      (h.isSheafFor _ hc) (fun _ ↦ x) (by
        intro i j U a b e
        obtain ⟨W, f, g, c, he, h₁, h₂⟩ := test_square r p p a b e
        rw [← h₁, ← h₂, op_comp, op_comp, P.map_comp, P.map_comp, types_comp_apply,
          types_comp_apply, hx f g he])
    exact ⟨y, hy ()⟩

theorem descent_algebras {P : (Etale S)ᵒᵖ ⥤ Type} (h : Presieve.IsSheaf (etaleSite S) P) :
    Descent (testAlgebras r P) := by
  intro B C _ _ _ _ _ _ _ _ i hi
  let X : CommAlgCat.FiniteEtale A := ⟨CommAlgCat.of A B, inferInstance, inferInstance⟩
  let Y : CommAlgCat.FiniteEtale A := ⟨CommAlgCat.of A C, inferInstance, inferInstance⟩
  let j : X ⟶ Y := ObjectProperty.homMk (CommAlgCat.ofHom i)
  let E := (equivalence T).functor
  have hsurj : Function.Surjective (E.map j.op).hom.left.hom.base := by
    have hint : j.hom.hom.toRingHom.IsIntegral := by
      change i.toRingHom.IsIntegral
      apply RingHom.Finite.to_isIntegral
      apply RingHom.Finite.of_comp_finite (f := algebraMap A B)
      rw [show i.toRingHom.comp (algebraMap A B) = algebraMap A C from i.comp_algebraMap]
      exact RingHom.finite_algebraMap.mpr inferInstance
    have hcomap := hint.comap_surjective hi
    intro y
    obtain ⟨_, hy⟩ := (joint_adic T (fun _ : Unit ↦ j)).mpr
      (fun z ↦ ⟨(), hcomap z⟩) y
    exact hy
  obtain ⟨hinj, hs⟩ := descent_tests r h (E.map j.op) hsurj
  refine ⟨hinj, ?_⟩
  intro x hx
  apply hs x
  intro Z f g he
  let e := E.objObjPreimageIso Z
  let u := E.preimage (e.hom ≫ f)
  let v := E.preimage (e.hom ≫ g)
  have huv : u ≫ j.op = v ≫ j.op := by
    apply E.map_injective
    simp only [u, v, Functor.map_comp, Functor.map_preimage, Category.assoc, he]
  have eq : run (testAlgebras r P) u.unop.hom.hom x =
      run (testAlgebras r P) v.unop.hom.hom x :=
    hx u.unop.hom.hom v.unop.hom.hom (congrArg (fun w ↦ w.unop.hom.hom) huv)
  apply (asIso (P.map ((tests r).map e.hom).op)).toEquiv.injective
  let x' : P.obj (op ((tests r).obj (E.obj (op Y)))) := x
  change P.map ((tests r).map (E.map u)).op x' =
    P.map ((tests r).map (E.map v)).op x' at eq
  unfold u v at eq
  rw [E.map_preimage, E.map_preimage, Functor.map_comp, Functor.map_comp, op_comp,
    op_comp, P.map_comp, P.map_comp, types_comp_apply, types_comp_apply] at eq
  exact eq

/-- Effective descent for a sheaf on the actual adic étale site tested on
all finite étale covers of an affinoid open, with no connectedness hypothesis. -/
theorem effective_on_open {P : (Etale S)ᵒᵖ ⥤ Type} (h : Presieve.IsSheaf (etaleSite S) P)
    {B C : Type} [CommRing B] [Algebra A B] [Module.Finite A B] [Algebra.Etale A B]
    [Module.FaithfullyFlat A B] [CommRing C] [Algebra A C] [Module.Finite A C]
    [Algebra.Etale A C] [Algebra B C] [IsScalarTower A B C] [Module.Finite B C]
    [Algebra.Etale B C] {x : Effective.obj (testAlgebras r P) C}
    (hx : Represents (testAlgebras r P) B x) :
    ∃ (U : Type) (_ : CommRing U) (_ : Algebra A U) (_ : Module.Finite A U)
      (_ : Algebra.Etale A U) (z : Effective.obj (testAlgebras r P) U),
      ∀ (D : Type) [CommRing D] [Algebra A D] [Module.Finite A D] [Algebra.Etale A D],
        Function.Bijective (fun f : U →ₐ[A] D ↦ run (testAlgebras r P) f z) := by
  obtain ⟨U, _, _, _, _, z, -, -, -, -, hu⟩ := effective _ hx (descent_algebras r h)
  exact ⟨U, _, _, _, _, z, hu⟩

end ScottishEighteen.Affinoid
end
