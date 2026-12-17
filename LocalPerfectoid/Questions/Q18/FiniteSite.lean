module

public import LocalPerfectoid.Questions.Q18.Sections
public import LocalPerfectoid.Questions.Q18.Global
public import TauCeti.RingTheory.Etale.Small
public import Mathlib.CategoryTheory.Limits.Preserves.Creates.Finite

/-! # The finite étale site of a Huber pair -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid

open TauCeti TauCeti.Huber TauCeti.FiniteEtaleScheme CategoryTheory Limits
open AlgebraicGeometry PreGaloisCategory FibreSite

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsStablyUniform A]
    (S : Pair A) {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of A))

instance small_covers : EssentiallySmall.{0} (Covers S) :=
  (essentiallySmall_congr (equivalence S)).mp inferInstance

instance limits_covers : HasFiniteLimits (Covers S) :=
  hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits (toScheme S).functor

/-- The finite étale site on the category of finite étale adic maps,
using the geometric fibre for the covering condition. -/
abbrev finiteSite : GrothendieckTopology (Covers S) :=
  FibreSite.topology (geometricFibre S x)

variable [ConnectedSpace (Spec (.of A))]

theorem lifts : TransitiveLifts (geometricFibre S x) := by
  let E := toScheme S
  let F := fiber x
  intro U V u v
  obtain ⟨B, r, b, hB, hr⟩ := exists_hom_from_galois_of_fiber F
    (E.functor.obj U ⨯ E.functor.obj V)
    ((fiberBinaryProductEquiv F _ _).symm (u, v))
  let T := E.inverse.obj B
  let e : E.functor.obj T ≅ B := E.counitIso.app B
  let t := F.map e.inv b
  have he : F.map e.hom t = b := (ConcreteCategory.congr_hom (F.mapIso e).inv_hom_id b)
  let p := E.functor.preimage (e.hom ≫ r ≫ prod.fst)
  let q := E.functor.preimage (e.hom ≫ r ≫ prod.snd)
  refine ⟨T, p, q, t, ?_, ?_, ?_⟩
  · change F.map (E.functor.map p) t = u
    rw [Functor.map_preimage, F.map_comp, F.map_comp]
    change F.map prod.fst (F.map r (F.map e.hom t)) = _
    rw [he, hr, fiberBinaryProductEquiv_symm_fst_apply]
  · change F.map (E.functor.map q) t = v
    rw [Functor.map_preimage, F.map_comp, F.map_comp]
    change F.map prod.snd (F.map r (F.map e.hom t)) = _
    rw [he, hr, fiberBinaryProductEquiv_symm_snd_apply]
  · intro y
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Aut F) b (F.map e.hom y)
    refine ⟨monodromy S x g, ?_⟩
    change g.asIso.hom.app (E.functor.obj T) t = y
    apply (ConcreteCategory.bijective_of_isIso (F.map e.hom)).injective
    exact ((ConcreteCategory.congr_hom (g.asIso.hom.naturality e.hom) t).symm).trans
      ((congrArg (fun z ↦ g.asIso.hom.app B z) he).trans hg)

end ScottishEighteen.Affinoid
end
