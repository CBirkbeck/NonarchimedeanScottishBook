module

public import LocalPerfectoid.Questions.Q21.TwentyOneOrigin

/-! # The branch parameter has no p-th root even as a germ -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne
open TauCeti TauCeti.ValuationSpectrum TauCeti.Huber TauCeti.Huber.PairOfDefinition
  ScottishThirty Filter Topology CategoryTheory TopologicalSpace Opposite

attribute [local instance] naDual

variable {R : Type} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Ap : Subring R} (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
    (ρ : R →+* K) (hρ : Continuous ρ)

/-- A single global section whose germ has no p-th root. -/
def MissingRoot {X : TopCat.{0}} (F : X.Presheaf CommRingCat.{0}) (x : X) (p : ℕ) : Prop :=
  ∃ t : F.obj (op ⊤), ∀ b : F.stalk x, b ^ p ≠ F.germ ⊤ x (Opens.mem_top x) t

theorem MissingRoot.stalk {X : TopCat.{0}} {F : X.Presheaf CommRingCat.{0}} {x : X} {p : ℕ}
    (h : MissingRoot F x p) : ¬ Function.Surjective (fun a : F.stalk x ↦ a ^ p) := by
  obtain ⟨t, ht⟩ := h
  intro hs
  obtain ⟨b, hb⟩ := hs (F.germ ⊤ x (Opens.mem_top x) t)
  exact ht b hb

theorem MissingRoot.on_open {X : TopCat.{0}} {F : X.Presheaf CommRingCat.{0}} {x : X} {p : ℕ}
    (h : MissingRoot F x p) (U : Opens X) (hx : x ∈ U) :
    ¬ Function.Surjective (fun a : F.obj (op U) ↦ a ^ p) := by
  obtain ⟨t, ht⟩ := h
  intro hs
  let i : U ⟶ ⊤ := homOfLE le_top
  obtain ⟨b, hb⟩ := hs (F.map i.op t)
  apply ht ((F.germ U x hx).hom b)
  rw [← map_pow, show b ^ p = _ from hb]
  exact F.germ_res_apply i x hx t

/-- The nonzero tangent survives on the stalk. This tests the power map
on elements of the actual stalk, with no assumption of sheafiness. -/
theorem global_obstruction (p : ℕ) [CharP K p] (P : PairOfDefinition R)
    (f : R →+* TrivSqZeroExt K K) (hc : Continuous f) (hf : ∀ a, (f a).fst = ρ a)
    (t : R) (ht : (f t).snd ≠ 0) :
    MissingRoot (presentationLimitPresheafInCommRingCat P Ap) (point hAp ρ hρ) p := by
  let x := point hAp ρ hρ
  let v := dualEval hAp ρ hρ f hc hf
  obtain ⟨F, hF⟩ := v.exists_stalk P hAp
  let q := Presentation.trivial P
  have ho : IsOpen (Ideal.span (q.num : Set R) : Set R) := by simp [q]
  have hx : x ∈ spaBasicOpen Ap q.num q.den := mem_spaBasicOpen.mpr (by simp [q])
  let i : Chart P x := ⟨⟨q, ho, le_top⟩, hx⟩
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  have _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  let a := q.completionLocObjCommRingCatIso.inv.hom
    (toCompletionLoc P q.num q.den _ q.hasDenominatorPower t)
  have he : F (germ hAp i a) = f t := by
    rw [hF]
    change v.onChart q hx (q.completionLocObjCommRingCatIso.hom
      (q.completionLocObjCommRingCatIso.inv _)) = _
    rw [Iso.inv_hom_id_apply]
    exact DFunLike.congr_fun (v.extend_unique q hx).choose_spec.1.2 t
  let G := presentationLimitPresheafInCommRingCat P Ap
  have hsec (U : Opens ↥(spa Ap)) (hm : x ∈ U) (hu : U = ⊤)
      (s : G.obj (op U)) (hs : F (G.germ U x hm s) = f t) : MissingRoot G x p := by
    subst U
    refine ⟨s, fun b hb ↦ ht ?_⟩
    rw [← hs, ← hb, map_pow, TrivSqZeroExt.snd_pow, nsmul_eq_mul, CharP.cast_eq_zero K p, zero_mul]
  rw [germ, presentationLimitRationalGerm_def] at he
  exact hsec _ hx (by simp [q]) ((presentationLimitRationalIsoInCommRingCat hAp q ho).inv a) he

namespace Gauss
variable (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)] [CharP K p]

/-- One point works for all pairs of definition. -/
theorem missing_root :
    ∃ x : spa (powerBoundedSubring (A p c)), ∀ P : PairOfDefinition (A p c),
      MissingRoot (presentationLimitPresheafInCommRingCat P (powerBoundedSubring (A p c))) x p := by
  let f := branchTangent p _ (origin p c) (origin_Z p c 0) hp.out.pos
  have hf : Continuous f := continuous_branchTangent p _ (origin p c) (origin_Z p c 0)
    hp.out.pos (continuous_origin p c)
  let e := (TrivSqZeroExt.fstHom K K K).toRingHom.comp f
  have he : Continuous e := TrivSqZeroExt.continuous_fst.comp hf
  have hb : ∀ ⦃a⦄, a ∈ powerBoundedSubring (A p c) → IsPowerBounded a :=
    fun _ ha ↦ mem_powerBoundedSubring.mp ha
  refine ⟨point hb e he, fun P ↦ global_obstruction hb e he p P f hf (fun _ ↦ rfl)
    (parameter p (Z p c 0)) ?_⟩
  unfold f
  rw [branchTangent_parameter, TrivSqZeroExt.snd_inr]
  exact one_ne_zero

theorem imperfect_stalk :
    ∃ x : spa (powerBoundedSubring (A p c)), ∀ P : PairOfDefinition (A p c),
      ¬ Function.Surjective (fun a : Stalk P x ↦ a ^ p) := by
  obtain ⟨x, hx⟩ := missing_root p c
  exact ⟨x, fun P ↦ (hx P).stalk⟩

end Gauss
end ScottishTwentyOne
end
