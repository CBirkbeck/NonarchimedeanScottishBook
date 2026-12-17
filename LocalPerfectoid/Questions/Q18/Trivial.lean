module

public import LocalPerfectoid.Questions.Q18.Connected
public import Mathlib.Topology.LocallyConstant.Algebra

/-! # Trivializations of abelian sheaves on the étale site -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.AdicSpace CategoryTheory AlgebraicGeometry
open Opposite FibreSite

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A] {S : Pair A}

abbrev AbSheaf := Sheaf (etaleSite S) AddCommGrpCat.{0}

/-- A trivialization of an abelian sheaf over an étale object, evaluated
on all maps from étale spaces into that object. -/
structure Trivialization (L : AbSheaf (S := S)) (T : Etale S) (M : Type) [AddCommGroup M] where
  coordinates {U : Etale S} (f : U ⟶ T) :
    L.obj.obj (op U) ≃+ LocallyConstant U.obj.left.obj M
  natural {U V : Etale S} (f : U ⟶ T) (a : V ⟶ U)
      (z : L.obj.obj (op U)) (v : V.obj.left.obj) :
    coordinates (a ≫ f) (L.obj.map a.op z) v = coordinates f z (a.hom.left.hom.base v)

namespace Trivialization

variable {L : AbSheaf (S := S)} {T U V : Etale S} {M : Type} [AddCommGroup M]
    (e : Trivialization L T M)

def sectionMap (f : U ⟶ T) : M →+ L.obj.obj (op U) :=
  (e.coordinates f).symm.toAddMonoidHom.comp (LocallyConstant.constAddMonoidHom
  (X := U.obj.left.obj) (Y := M))

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A]

@[simp] theorem section_eq (f : U ⟶ T) (m : M) :
    e.coordinates f (e.sectionMap f m) = LocallyConstant.const _ m :=
  (e.coordinates f).apply_symm_apply _

theorem section_inj (f : U ⟶ T) [Nonempty U.obj.left.obj] :
    Function.Injective (e.sectionMap f) := by
  intro a b h
  obtain ⟨u⟩ := ‹Nonempty U.obj.left.obj›
  have he := congrArg (e.coordinates f) h
  rw [section_eq, section_eq] at he
  exact DFunLike.congr_fun he u

theorem section_surj (f : U ⟶ T) [PreconnectedSpace U.obj.left.obj] :
    Function.Surjective (e.sectionMap f) := by
  intro z
  obtain ⟨m, hm⟩ := (e.coordinates f z).exists_eq_const
  exact ⟨m, (e.coordinates f).injective ((e.section_eq f m).trans hm.symm)⟩

theorem section_natural (f : U ⟶ T) (a : V ⟶ U) (m : M) :
    L.obj.map a.op (e.sectionMap f m) = e.sectionMap (a ≫ f) m := by
  apply (e.coordinates (a ≫ f)).injective
  apply LocallyConstant.ext
  intro v
  rw [e.natural, section_eq, section_eq]; rfl

def pull (f : U ⟶ T) : Trivialization L U M where
  coordinates a := e.coordinates (a ≫ f)
  natural a b z v := by rw [Category.assoc]; exact e.natural _ _ _ _

end Trivialization

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]

abbrev onFinite (L : AbSheaf (S := S)) := (restrictSheaves S x).obj L

variable {L : AbSheaf (S := S)} {T : Covers S} {M : Type} [AddCommGroup M]
    (e : Trivialization L ((inclusion S).obj T) M)

def toFibre (u : (geometricFibre S x).obj T) :
    M →+ Fibre (geometricFibre S x) (onFinite x L) :=
  (germ (geometricFibre S x) (onFinite x L).obj T u).hom.comp (e.sectionMap (𝟙 _))

theorem fibre_inj (u : (geometricFibre S x).obj T) : Function.Injective (toFibre x e u) := by
  intro a b h
  obtain ⟨V, f, v, -, he⟩ := ((point (geometricFibre S x)).toPresheafFiber_eq_iff'
    (P := (onFinite x L).obj) T u (e.sectionMap (𝟙 _) a) (e.sectionMap (𝟙 _) b)).mp h
  have : Nonempty ((inclusion S).obj V).obj.left.obj :=
    (inhabited_iff S x V).mp ⟨v⟩
  change L.obj.map ((inclusion S).map f).op (e.sectionMap (𝟙 _) a) =
    L.obj.map ((inclusion S).map f).op (e.sectionMap (𝟙 _) b) at he
  rw [e.section_natural, e.section_natural] at he
  exact e.section_inj _ he

theorem fibre_surj (u : (geometricFibre S x).obj T) : Function.Surjective (toFibre x e u) := by
  intro z
  obtain ⟨V, v, a, rfl⟩ := (point (geometricFibre S x)).toPresheafFiber_jointly_surjective
    (P := (onFinite x L).obj) z
  obtain ⟨W, p, q, t, hp, hq, ht⟩ := lifts S x T V u v
  have : ConnectedSpace ((inclusion S).obj W).obj.left.obj := transitive_connected S x W t ht
  obtain ⟨m, hm⟩ := e.section_surj ((inclusion S).map p ≫ 𝟙 _)
    (L.obj.map ((inclusion S).map q).op a)
  rw [← e.section_natural] at hm
  let b : (onFinite x L).obj.obj (op T) := e.sectionMap (𝟙 _) m
  have h : (onFinite x L).obj.map p.op b =
      (onFinite x L).obj.map q.op a := hm
  refine ⟨m, ?_⟩
  have he := congrArg (fun w ↦ germ (geometricFibre S x) (onFinite x L).obj W t w) h
  dsimp only at he
  rw [restrict_germ, restrict_germ, hp, hq] at he
  exact he

def fibreEquiv (u : (geometricFibre S x).obj T) :
    M ≃+ Fibre (geometricFibre S x) (onFinite x L) :=
  AddEquiv.ofBijective (toFibre x e u) ⟨fibre_inj x e u, fibre_surj x e u⟩

end ScottishEighteen.Affinoid
end
