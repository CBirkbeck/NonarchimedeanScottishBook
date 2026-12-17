module

public import LocalPerfectoid.Questions.Q18.Joint
public import LocalPerfectoid.Questions.Q18.OriginalTrace
public import LocalPerfectoid.Questions.Q18.FrameSheaf
public import Mathlib.CategoryTheory.HomCongr

/-! # The site of finite étale pairs, allowing nonuniform bases

Every finite étale algebra has its canonical module topology and integral
subring. The underlying adic spectra detect covers even if one does not yet
know that the rational-section presheaves of these pairs are sheaves.
-/

@[expose] public section
noncomputable section

namespace ScottishEighteen.PairSite

open TauCeti TauCeti.Huber TauCeti.FiniteEtaleScheme CategoryTheory Limits
open AlgebraicGeometry PreGaloisCategory FibreSite Opposite

variable {A : Type} [CommRing A] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))

abbrev Objects (A : Type) [CommRing A] := (CommAlgCat.FiniteEtale.{0} A)ᵒᵖ

abbrev geometricFibre : Objects A ⥤ FintypeCat :=
  (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of A)).functor ⋙ fiber x

abbrev site : GrothendieckTopology (Objects A) :=
  FibreSite.topology (geometricFibre x)

def monodromy : Aut (fiber x) ≃ₜ* Aut (geometricFibre x) :=
  Affinoid.autEquiv (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of A)).functor (fiber x)

variable [ConnectedSpace (Spec (.of A))]

instance finiteLimits (A : Type) [CommRing A] : HasFiniteLimits (Objects A) :=
  hasFiniteLimits_of_hasLimitsLimits_of_createsFiniteLimits
    (finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of A)).functor

theorem lifts : TransitiveLifts (geometricFibre x) := by
  let E := finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme (.of A)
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
    refine ⟨monodromy x g, ?_⟩
    change g.asIso.hom.app (E.functor.obj T) t = y
    apply (ConcreteCategory.bijective_of_isIso (F.map e.hom)).injective
    exact ((ConcreteCategory.congr_hom (g.asIso.hom.naturality e.hom) t).symm).trans
      ((congrArg (fun z ↦ g.asIso.hom.app B z) he).trans hg)

section Analytic

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] (S : Pair A)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2

/-- The topology is exactly joint surjectivity on adic spectra, for
every choice of the integral subring. -/
theorem cover_iff {I : Type*} {X : Objects A} {Y : I → Objects A} (f : ∀ i, Y i ⟶ X) :
    Sieve.ofArrows Y f ∈ site x X ↔
      ∀ y, ∃ i, y ∈ Set.range (Affinoid.lift S (f i).unop).spaComap := by
  rw [Affinoid.joint_support, ← Affinoid.joint_scheme]
  have hs := iUnion_range_eq_univ_iff x (fun i ↦ (spec (.of A)).map (f i))
  rw [Set.eq_univ_iff_forall] at hs
  simp only [Set.mem_iUnion] at hs
  rw [← finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor] at hs
  rw [← finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]
  refine Iff.trans ?_ hs.symm
  rw [FibreSite.covers]
  constructor
  · intro h u
    obtain ⟨V, g, ⟨_, b, _, ⟨i⟩, rfl⟩, v, rfl⟩ := h u
    exact ⟨i, (geometricFibre x).map b v, by
      rw [Functor.map_comp, FintypeCat.comp_apply]; rfl⟩
  · intro h u
    obtain ⟨i, v, hv⟩ := h u
    exact ⟨_, f i, Sieve.ofArrows_mk _ _ i, v, hv⟩

end Analytic

open Matrix
open scoped FintypeCatDiscrete

def classification : Objects A ≌ ContAction FintypeCat.{0} (Aut (geometricFibre x)) :=
  (Frames.equiv x).trans (ContAction.resEquiv FintypeCat (monodromy x)).symm

theorem classification_action (Y : Objects A) (g : Aut (geometricFibre x)) :
    (((classification x).functor.obj Y).obj.ρ g).asHom = g.asIso.hom.app Y := by
  obtain ⟨h, rfl⟩ := (monodromy x).surjective g
  change (((Frames.equiv x).functor.obj Y).obj.ρ
      ((monodromy x).symm (monodromy x h))).asHom = _
  rw [ContinuousMulEquiv.symm_apply_apply]
  rfl

variable {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (geometricFibre x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

abbrev algebraic := ρ.comp (monodromy x).toMonoidHom

omit [ConnectedSpace (Spec (.of A))] in
include hc in
theorem entries (i j : Fin d) :
    Continuous (fun g ↦ algebraic x ρ g i j) :=
  (hc i j).comp (monodromy x).continuous

abbrev stage (n : ℕ) : Objects A := op (Frames.cover x (algebraic x ρ) (entries x ρ hc) n)

abbrev project (i j : ℕ) (h : i ≤ j) : stage x ρ hc j ⟶ stage x ρ hc i :=
  (Frames.restriction x (algebraic x ρ) (entries x ρ hc) i j h).op

def frame (n : ℕ) : (classification x).functor.obj (stage x ρ hc n) ≅
    Frames.action ρ hc n :=
  (classification x).counitIso.app (Frames.action ρ hc n)

theorem frame_natural (i j : ℕ) (h : i ≤ j) :
    (classification x).functor.map (project x ρ hc i j h) ≫ (frame x ρ hc i).hom =
      (frame x ρ hc j).hom ≫ Frames.transition ρ hc i j h :=
  (classification x).counitIso.hom.naturality (Frames.transition ρ hc i j h)

end ScottishEighteen.PairSite
end
