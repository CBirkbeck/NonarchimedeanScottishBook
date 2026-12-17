module

public import LocalPerfectoid.Questions.Q11.RigidUnit

/-! # The affinoid extension functor

Each affine test has an extension obtained by extending the defining
ideal in a Tate presentation. The universal property makes this
construction functorial for arbitrary algebra homomorphisms.
-/

@[expose] public section
noncomputable section
namespace ScottishEleven.Rigid

open TauCeti CategoryTheory Aff

variable {K L : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
    {A D : Aff K} {B : Aff L}

theorem Across.Represents.pre_equiv {e : Across A B} (h : e.Represents)
    (u : D ≃ₐ[K] A) : (e.pre (D := D) u.toAlgHom).Represents := by
  intro E φ
  obtain ⟨f, hf, hu⟩ := h E (φ.pre (D := A) u.symm.toAlgHom)
  refine ⟨f, Across.ext fun a ↦ ?_, fun f' hf' ↦ hu f' (Across.ext fun a ↦ ?_)⟩
  · have he := congrArg (fun g ↦ g.hom (u a)) hf
    change f (e.hom (u a)) = φ.hom (u.symm (u a)) at he
    rwa [u.symm_apply_apply] at he
  · have he := congrArg (fun g ↦ g.hom (u.symm a)) hf'
    change f' (e.hom (u (u.symm a))) = φ.hom (u.symm a) at he
    rwa [u.apply_symm_apply] at he

variable (L) in
/-- Existence for every strict affinoid, including singular and nonreduced algebras. -/
theorem affinoid_extension (A : Aff K) : ∃ (B : Aff L) (e : Across A B), e.Represents := by
  obtain ⟨n, f, hf⟩ := (isAffinoidAlgebra_iff K A).mp A.aff
  let I := RingHom.ker f.toRingHom
  let J := I.map (Chart.coeffMap (K := K) (d := n) L)
  let u := (Ideal.quotientKerAlgEquivOfSurjective hf).symm
  let h := (Chart.baseChange_disc (K := K) (d := n) L).quotient (I := I) (J := J) rfl
  have he := represents_changeQuot (K := K) (L := L) (I := I) (J := J)
    (A := Disc K n) (B := Disc L n) isAffinoidAlgebra_tate isAffinoidAlgebra_tate h
  exact ⟨_, _, he.pre_equiv (D := A) u⟩

/-- A choice of extended affinoids, with their universal maps. -/
structure AffineBase (K L : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra K L] where
  obj : Aff K → Aff L
  unit : ∀ A, Across A (obj A)
  represents : ∀ A, (unit A).Represents

namespace AffineBase

instance : Nonempty (AffineBase K L) := by
  choose B e he using affinoid_extension (K := K) L
  exact ⟨⟨B, e, he⟩⟩

variable (Q : AffineBase K L)

def lift {A : Aff K} {B : Aff L} (φ : Across A B) : Q.obj A ⟶ B :=
  (Q.represents A B φ).choose

theorem unit_lift {A : Aff K} {B : Aff L} (φ : Across A B) :
    (Q.unit A).post (E := B) (Q.lift φ) = φ :=
  (Q.represents A B φ).choose_spec.1

theorem lift_unique {A : Aff K} {B : Aff L} {φ : Across A B} (f : Q.obj A ⟶ B)
    (h : (Q.unit A).post (E := B) f = φ) : Q.lift φ = f :=
  ((Q.represents A B φ).choose_spec.2 f h).symm

theorem lift_unit (A : Aff K) : Q.lift (Q.unit A) = 𝟙 _ := Q.lift_unique _ rfl

def map (f : A ⟶ D) : Q.obj A ⟶ Q.obj D :=
  Q.lift ((Q.unit D).pre (D := A) f)

theorem commutes (f : A ⟶ D) :
    (Q.unit A).post (E := Q.obj D) (Q.map f) = (Q.unit D).pre (D := A) f := Q.unit_lift _

theorem lift_pre (f : D ⟶ A) (φ : Across A B) :
    Q.lift (φ.pre (D := D) f) = Q.map f ≫ Q.lift φ := by
  refine Q.lift_unique _ (Across.ext fun a ↦ ?_)
  have h₁ := congrArg (fun g ↦ g.hom a) (Q.commutes f)
  have h₂ := congrArg (fun g ↦ g.hom ((show D →ₐ[K] A from f) a)) (Q.unit_lift φ)
  exact (congrArg (fun b ↦ (show Q.obj A →ₐ[L] B from Q.lift φ) b) h₁).trans h₂

theorem lift_post {E : Aff L} (φ : Across A B) (g : B ⟶ E) :
    Q.lift (φ.post (E := E) g) = Q.lift φ ≫ g :=
  Q.lift_unique _ (congrArg (fun β ↦ Across.post (E := E) β g) (Q.unit_lift φ))

def functor : Aff K ⥤ Aff L where
  obj := Q.obj
  map f := Q.map f
  map_id A := Q.lift_unit A
  map_comp {_A D E} f g := Q.lift_pre f ((Q.unit E).pre (D := D) g)

variable {F : Aff K ⥤ Type} {G : Aff L ⥤ Type}

/-- Restrict a relative map to the universal semilinear maps. -/
def evaluate (η : Relative F G) : F ⟶ Q.functor ⋙ G where
  app A := TypeCat.ofHom (η.app (Q.unit A))
  naturality A D f := by
    ext x
    exact (η.pre (Q.unit D) (D := A) f x).symm.trans
      ((congrArg (fun α ↦ η.app α x) (Q.commutes f).symm).trans
        (η.post (Q.unit A) (E := Q.obj D) (Q.map f) x))

/-- Recover the action on arbitrary semilinear maps by factorization. -/
def recover (τ : F ⟶ Q.functor ⋙ G) : Relative F G where
  app {A B} α x := G.map (Q.lift α) (τ.app A x)
  pre {A D B} α a x := by
    let f : D ⟶ A := a
    have h : τ.app A (F.map f x) = G.map (Q.map f) (τ.app D x) := natural τ f x
    exact (congrArg (fun k ↦ G.map k (τ.app D x)) (Q.lift_pre f α)).trans
      ((Rigid.map_comp (F := G) (Q.map f) (Q.lift α) _).symm.trans
        (congrArg (G.map (Q.lift α)) h.symm))
  post {A B E} α b x := by
    let g : B ⟶ E := b
    exact (congrArg (fun k ↦ G.map k (τ.app A x)) (Q.lift_post α g)).trans
      (Rigid.map_comp (F := G) (Q.lift α) g _).symm

/-- The semilinear test description is canonically the usual
natural transformation into restriction along affine scalar extension. -/
def comparison : Relative F G ≃ (F ⟶ Q.functor ⋙ G) where
  toFun := Q.evaluate
  invFun := Q.recover
  left_inv η := by
    refine Relative.ext fun {A B} α x ↦ ?_
    exact (η.post (Q.unit A) (E := B) (Q.lift α) x).symm.trans
      (congrArg (fun a ↦ η.app a x) (Q.unit_lift α))
  right_inv τ := by
    ext A x
    change G.map (Q.lift (Q.unit A)) (τ.app A x) = τ.app A x
    rw [Q.lift_unit]
    exact Rigid.map_id (F := G) (A := Q.obj A) _

/-- Scalar extension on this class of spaces satisfies the universal
property for restriction along the affinoid extension functor, for *any*
choice of the extended affinoids. -/
theorem universal (X : Extended K L) (Z : Space L)
    (φ : X.source.presheaf ⟶ Q.functor ⋙ Z.presheaf) :
    ∃! τ : X.target.presheaf ⟶ Z.presheaf,
      Q.evaluate X.unit ≫ Functor.whiskerLeft Q.functor τ = φ := by
  obtain ⟨τ, hτ, hu⟩ := X.universal Z (Q.comparison.symm φ)
  refine ⟨τ, ?_, fun σ hσ ↦ hu σ ?_⟩
  · exact (congrArg Q.comparison hτ).trans (Q.comparison.apply_symm_apply φ)
  · exact Q.comparison.injective (hσ.trans (Q.comparison.apply_symm_apply φ).symm)

theorem naturality {X Y : Extended K L} (f : X ⟶ Y) :
    Q.evaluate X.unit ≫ Functor.whiskerLeft Q.functor (Extended.extend f) =
      Extended.hom f ≫ Q.evaluate Y.unit :=
  congrArg Q.evaluate (Extended.extend_commutes f)

end AffineBase
end ScottishEleven.Rigid
end
