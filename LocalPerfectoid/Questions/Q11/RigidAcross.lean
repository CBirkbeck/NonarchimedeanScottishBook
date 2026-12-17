module

public import LocalPerfectoid.Questions.Q11.RigidSpace

/-! # Affinoid tests over an extension field

A map over the ground-field inclusion between affinoids is a continuous
semilinear homomorphism. Extension of scalars represents this functor
of tests. All topologies used here are canonical affinoid topologies.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {A D : Aff K} {B E : Aff L}

namespace Aff

scoped instance normed (A : Aff K) : NormedCommRing A := A.aff.residueNormedCommRing
scoped instance normedAlg (A : Aff K) : NormedAlgebra K A := A.aff.residueNormedAlgebra
scoped instance complete (A : Aff K) : CompleteSpace A := A.aff.completeSpace_residueNormedCommRing
scoped instance ultra (A : Aff K) : IsUltrametricDist A :=
  A.aff.isUltrametricDist_residueNormedCommRing
scoped instance noeth (A : Aff K) : IsNoetherianRing A := A.aff.isNoetherianRing

theorem continuous (f : A →ₐ[K] D) : Continuous f := D.aff.continuous_algHom f

end Aff

structure Across (A : Aff K) (B : Aff L) where
  hom : A →+* B
  cont : Continuous hom
  scalar : ∀ c : K, hom (algebraMap K A c) = algebraMap L B (algebraMap K L c)

namespace Across

@[ext]
theorem ext {f g : Across A B} (h : ∀ a, f.hom a = g.hom a) : f = g := by
  cases f; cases g
  congr 1
  exact RingHom.ext h

def pre (f : Across A B) (α : D →ₐ[K] A) : Across D B where
  hom := f.hom.comp α.toRingHom
  cont := f.cont.comp (Aff.continuous α)
  scalar c := by simp [f.scalar]

def post (f : Across A B) (β : B →ₐ[L] E) : Across A E where
  hom := β.toRingHom.comp f.hom
  cont := (Aff.continuous β).comp f.cont
  scalar c := by simp [f.scalar]

def Represents (e : Across A B) : Prop :=
  ∀ (E : Aff L) (φ : Across A E), ∃! f : B →ₐ[L] E, e.post f = φ

theorem of_isBaseChange {e : Across A B} (h : IsBaseChange K L e.hom) : e.Represents := by
  intro E φ
  obtain ⟨f, ⟨_, hf, he⟩, hu⟩ := h.universal E φ.hom φ.cont φ.scalar
  let g : B →ₐ[L] E := { f with commutes' := hf }
  refine ⟨g, ext fun x ↦ DFunLike.congr_fun he x, fun g' e' ↦ ?_⟩
  have h' := hu g'.toRingHom ⟨Aff.continuous g', g'.commutes, congrArg Across.hom e'⟩
  exact AlgHom.ext fun x ↦ DFunLike.congr_fun h' x

end Across

/-- The analogue of a natural transformation over a change of fields.
The target may be any presheaf. -/
structure Relative (F : Aff K ⥤ Type) (G : Aff L ⥤ Type) where
  app : ∀ {A : Aff K} {B : Aff L}, Across A B → F.obj A → G.obj B
  pre : ∀ {A D : Aff K} {B : Aff L} (f : Across A B) (α : D →ₐ[K] A) (x : F.obj D),
    app (f.pre (D := D) α) x = app f (F.map (X := D) (Y := A) α x)
  post : ∀ {A : Aff K} {B E : Aff L} (f : Across A B) (β : B →ₐ[L] E) (x : F.obj A),
    app (f.post (E := E) β) x = G.map (X := B) (Y := E) β (app f x)

namespace Relative
variable {F F' : Aff K ⥤ Type} {G G' : Aff L ⥤ Type}

@[ext]
theorem ext {α β : Relative F G}
    (h : ∀ {A : Aff K} {B : Aff L} (f : Across A B) (x : F.obj A), α.app f x = β.app f x) :
    α = β := by
  cases α; cases β
  congr 1
  funext A B f x
  exact h f x

def before (τ : F' ⟶ F) (η : Relative F G) : Relative F' G where
  app f x := η.app f (τ.app _ x)
  pre f a x := (η.pre f a _).trans (congrArg (η.app f) (natural τ a x).symm)
  post f b x := η.post f b (τ.app _ x)

def after (η : Relative F G) (τ : G ⟶ G') : Relative F G' where
  app f x := τ.app _ (η.app f x)
  pre f a x := congrArg (τ.app _) (η.pre f a x)
  post f b x := (congrArg (τ.app _) (η.post f b x)).trans (natural τ b _)

end Relative

/-- The universal property of scalar extension to the large rigid site.
A map over the field inclusion to any rigid space over L factors uniquely. -/
def ExtendsScalars {X : Space K} {Y : Space L}
    (η : Relative X.presheaf Y.presheaf) : Prop :=
  ∀ (Z : Space L) (φ : Relative X.presheaf Z.presheaf),
    ∃! τ : Y.presheaf ⟶ Z.presheaf, η.after τ = φ

end ScottishEleven.Rigid
end
