module
public import LocalPerfectoid.Questions.Q20.UniversalSwan
public import LocalPerfectoid.Questions.Q20.CycloGenerator

/-! # Base change of the seminormalization map along the cyclotomic algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (p : ℕ)
local notation "E" => Ext p A
local notation "D" => Ext p B
attribute [local instance] baseAlgebra

private lemma extend {P : Type} [CommRing P] (f : B →+* P) (e : E →+* P)
    (he : ∀ a, f (algebraMap A B a) = e (algebraMap A (E) a)) :
    ∃ u : D →+* P, (∀ b, u (algebraMap B (D) b) = f b) ∧
      (∀ c, u (algebraMap (E) (D) c) = e c) := by
  have h : (cyclotomic p B).eval₂ f (e (root p A)) = 0 := by
    have h₀ : (cyclotomic p A).eval₂ (algebraMap A (E)) (root p A) = 0 :=
      AdjoinRoot.eval₂_root _
    have h₁ := congrArg e h₀
    rw [hom_eval₂, map_zero, show e.comp (algebraMap A (E)) =
      f.comp (algebraMap A B) from (RingHom.ext he).symm, ← eval₂_map, map_cyclotomic] at h₁
    exact h₁
  let u := AdjoinRoot.lift f (e (root p A)) h
  have hu (b : B) : u (algebraMap B (D) b) = f b := AdjoinRoot.lift_of h
  refine ⟨u, hu, fun c ↦ DFunLike.congr_fun (show u.comp (algebraMap (E) (D)) = e from ?_) c⟩
  apply AdjoinRoot.ringHom_ext
  · refine RingHom.ext fun a ↦ ?_
    change u (changeBase p (algebraMap A B) (algebraMap A (E) a)) = e (algebraMap A (E) a)
    rw [change_coeff, hu, he]
  · change u (changeBase p (algebraMap A B) (root p A)) = e (root p A)
    rw [changeBase, AdjoinRoot.map_root]
    exact AdjoinRoot.lift_root h

private theorem ext {P : Type} [CommRing P] {f g : D →+* P}
    (h : ∀ b, f (algebraMap B (D) b) = g (algebraMap B (D) b))
    (e : ∀ c, f (algebraMap (E) (D) c) = g (algebraMap (E) (D) c)) : f = g := by
  apply AdjoinRoot.ringHom_ext (RingHom.ext h)
  have he := e (root p A)
  change f (changeBase p (algebraMap A B) _) = g (changeBase p (algebraMap A B) _) at he
  rwa [changeBase, AdjoinRoot.map_root] at he

variable [Algebra.IsIntegral A B]

theorem base_swanMap {F : A[X]} {j : AdjoinRoot F →ₐ[A] B} (h : SwanMap j.toRingHom) :
    ∃ t : AdjoinRoot (F.map (algebraMap A (E))) →ₐ[E] (D), SwanMap t.toRingHom := by
  let F' := F.map (algebraMap A (E))
  let m := AdjoinRoot.map (algebraMap A (E)) F F' (dvd_refl _)
  let k := algebraMap B (D)
  let z := j (AdjoinRoot.root F)
  let b := k z
  have h₀ : aeval z F = 0 := by
    rw [show z = j (AdjoinRoot.root F) from rfl, aeval_algHom_apply, AdjoinRoot.aeval_eq,
      AdjoinRoot.mk_self, map_zero]
  let := baseTower (A := A) (B := B) p
  have h₁ : aeval b F' = 0 := by
    have hh := congrArg k h₀
    rw [aeval_def, hom_eval₂, map_zero] at hh
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq A (E),
      IsScalarTower.algebraMap_eq A B]
    exact hh
  let t := AdjoinRoot.liftAlgHom F' (Algebra.ofId (E) (D)) b h₁
  have ht : t (AdjoinRoot.root F') = k z := AdjoinRoot.liftAlgHom_root _ _ _ _
  have he : t.toRingHom.comp m = k.comp j.toRingHom := by
    apply AdjoinRoot.ringHom_ext
    · refine RingHom.ext fun a ↦ ?_
      change t (m (AdjoinRoot.of F a)) = k (j (algebraMap A (AdjoinRoot F) a))
      rw [show m (AdjoinRoot.of F a) = algebraMap (E) (AdjoinRoot F') (algebraMap A (E) a)
        from AdjoinRoot.map_of .., t.commutes, j.commutes, ← IsScalarTower.algebraMap_apply A (E),
        IsScalarTower.algebraMap_apply A B]
    · change t (m (AdjoinRoot.root F)) = _
      rw [show m (AdjoinRoot.root F) = AdjoinRoot.root F' from AdjoinRoot.map_root ..]
      exact ht
  refine ⟨t, ?_, ?_, ?_⟩
  · have := finite p B
    have : Algebra.IsIntegral A (D) := Algebra.IsIntegral.trans B
    have : Algebra.IsIntegral (E) (D) := Algebra.IsIntegral.tower_top A
    intro x
    have hx : (algebraMap (E) (D)).IsIntegralElem x := Algebra.IsIntegral.isIntegral x
    rw [show algebraMap (E) (D) = t.toRingHom.comp (algebraMap (E) (AdjoinRoot F'))
      from (RingHom.ext t.commutes).symm] at hx
    exact hx.of_comp
  · intro P _ hs f
    obtain ⟨g, hg⟩ := h.lift hs (f.comp m)
    let e := f.comp (algebraMap (E) (AdjoinRoot F'))
    have hg' (a : A) : g (algebraMap A B a) = e (algebraMap A (E) a) := by
      rw [← j.commutes]
      have hv : g (j (AdjoinRoot.of F a)) = f (m (AdjoinRoot.of F a)) :=
        DFunLike.congr_fun hg _
      rw [show m (AdjoinRoot.of F a) = algebraMap (E) (AdjoinRoot F') (algebraMap A (E) a)
        from AdjoinRoot.map_of ..] at hv
      exact hv
    obtain ⟨u, hu, hu'⟩ := extend p g e hg'
    refine ⟨u, AdjoinRoot.ringHom_ext (RingHom.ext fun c ↦ ?_) ?_⟩
    · change u (t (algebraMap (E) (AdjoinRoot F') c)) = _
      rw [t.commutes, hu']
      rfl
    · change u (t (AdjoinRoot.root F')) = _
      rw [ht, show u (k z) = g z from hu z]
      have hz : g z = f (m (AdjoinRoot.root F)) := DFunLike.congr_fun hg _
      rw [show m (AdjoinRoot.root F) = AdjoinRoot.root F' from AdjoinRoot.map_root ..] at hz
      exact hz
  · intro P _ _ f g hv
    apply ext (A := A) p
    · have hc (c : AdjoinRoot F) : f (k (j c)) = g (k (j c)) := by
        have he' : t (m c) = k (j c) := DFunLike.congr_fun he c
        rw [← he']
        exact hv _
      exact fun b ↦ DFunLike.congr_fun (h.unique (f.comp k) (g.comp k) hc) b
    · intro c
      rw [← t.commutes]
      exact hv _

end ScottishTwenty.Cyclo
end
