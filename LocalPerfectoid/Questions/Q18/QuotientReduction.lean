module
public import LocalPerfectoid.Questions.Q18.LocalKernel

/-! # A finite free transition is coefficient reduction exactly when it
is the sheaf cokernel of scalar multiplication. -/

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

open CategoryTheory.Limits

variable {L K G : AbSheaf (S := S)}

section
variable (f : L ⟶ K) [Sheaf.IsLocallySurjective f] (h : L ⟶ G)
    (hk : ∀ (U : Etale S) (z : Sections L U), f.hom.app (op U) z = 0 → h.hom.app (op U) z = 0)

include hk in
omit [Sheaf.IsLocallySurjective f] in
private lemma eq_of_eq {U : (Etale S)ᵒᵖ} {x y : L.obj.obj U}
    (he : f.hom.app U x = f.hom.app U y) : h.hom.app U x = h.hom.app U y := by
  rw [← sub_eq_zero, ← map_sub]
  exact hk U.unop _ (by rw [map_sub, he, sub_self])

-- The descent argument follows Tau Ceti's ShortExact. Here the map h
-- annihilates the kernel, which is only locally the image of multiplication.
include hk in
private theorem glue_lifts (U : (Etale S)ᵒᵖ) (s : K.obj.obj U) :
    ∃ d : G.obj.obj U, ∀ ⦃V : Etale S⦄ (a : V ⟶ U.unop) (t : Sections L V),
      f.hom.app (op V) t = K.obj.map a.op s → G.obj.map a.op d = h.hom.app (op V) t := by
  let x : Presieve.FamilyOfElements (G.obj ⋙ forget _) (Presheaf.imageSieve f.hom s) :=
    fun _ a ha ↦ h.hom.app _ (Presheaf.localPreimage f.hom s a ha)
  have hx : x.Compatible := by
    intro V W Z a b i j hi hj he
    simp only [x, Functor.comp_map, TypeCat.ofHom_apply]
    rw [← NatTrans.naturality_apply h.hom, ← NatTrans.naturality_apply h.hom]
    apply eq_of_eq f h hk
    simpa [NatTrans.naturality_apply, Presheaf.app_localPreimage] using
      congr(K.obj.map (Quiver.Hom.op $he) s)
  obtain ⟨d, hd, -⟩ := forget_sheaf G _ (Presheaf.imageSieve_mem (etaleSite S) f.hom s) x hx
  exact ⟨d, fun _ a t ht ↦ (hd a ⟨t, ht⟩).trans
    (eq_of_eq f h hk ((Presheaf.app_localPreimage _ _ _ _).trans ht.symm))⟩

private def glueValue (U : (Etale S)ᵒᵖ) (s : K.obj.obj U) : G.obj.obj U :=
  (glue_lifts f h hk U s).choose

private theorem glue_apply {U : (Etale S)ᵒᵖ} (s : K.obj.obj U) {V : Etale S}
    (a : V ⟶ U.unop) (t : Sections L V) (ht : f.hom.app (op V) t = K.obj.map a.op s) :
    G.obj.map a.op (glueValue f h hk U s) = h.hom.app (op V) t :=
  (glue_lifts f h hk U s).choose_spec a t ht

private def descendKernel : K ⟶ G where
  hom :=
    { app U := AddCommGrpCat.ofHom
        { toFun := glueValue f h hk U
          map_zero' := by
            refine G.isSeparated _ _
              (Presheaf.imageSieve_mem (etaleSite S) f.hom (0 : K.obj.obj U)) _ _ ?_
            rintro V a ⟨t, ht⟩
            rw [glue_apply f h hk _ a t ht, map_zero]
            exact hk V _ (by rw [ht, map_zero])
          map_add' s r := by
            refine G.isSeparated _ _ ((etaleSite S).intersection_covering
              (Presheaf.imageSieve_mem _ f.hom s) (Presheaf.imageSieve_mem _ f.hom r)) _ _ ?_
            rintro V a ⟨⟨t, ht⟩, ⟨w, hw⟩⟩
            rw [map_add, glue_apply f h hk _ a t ht, glue_apply f h hk _ a w hw,
              glue_apply f h hk _ a (t + w) (by rw [map_add, map_add, ht, hw]), map_add] }
      naturality U V b := by
        ext s
        refine G.isSeparated _ _
          (Presheaf.imageSieve_mem (etaleSite S) f.hom (K.obj.map b s)) _ _ ?_
        rintro W a ⟨t, ht⟩
        have hd := glue_apply f h hk s (a ≫ b.unop) t (by simp [ht])
        simpa [glue_apply f h hk _ a t ht] using hd.symm }

private lemma descendKernel_app (U : (Etale S)ᵒᵖ) (s : K.obj.obj U) :
    (descendKernel f h hk).hom.app U s = glueValue f h hk U s := rfl

private lemma descendKernel_eq : f ≫ descendKernel f h hk = h := by
  ext U a
  simpa [descendKernel_app] using
    glue_apply f h hk (f.hom.app U a) (𝟙 U.unop) a (by simp)

end

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] {p d n : ℕ} [Fact p.Prime]
    (h : FiniteLocal L (Vectors p d (n + 1))) (h' : FiniteLocal K (Vectors p d n))
    (f : L ⟶ K)

/-- The sheaf cokernel condition on a transition of finite free levels. -/
def IsReductionQuotient (f : L ⟶ K) (p n : ℕ) : Prop :=
  ∃ h : (p ^ (n + 1) • 𝟙 L) ≫ f = 0, Nonempty (IsColimit (CokernelCofork.ofπ f h))

include h h' in
theorem epi_iff_quotient : Epi f ↔ IsReductionQuotient f p n := by
  constructor
  · intro he
    have : Sheaf.IsLocallySurjective f := (finite_epi_iff h h' f).mp he
    refine ⟨annihilate h' f, ⟨CokernelCofork.IsColimit.ofπ _ _
      (fun g hg ↦ descendKernel f g (fun U ↦ kill_kernel h h' f g hg)) ?_ ?_⟩⟩
    · exact fun g hg ↦ descendKernel_eq f g (fun U ↦ kill_kernel h h' f g hg)
    · exact fun g hg _ hm ↦ (cancel_epi f).mp
        (hm.trans (descendKernel_eq f g (fun U ↦ kill_kernel h h' f g hg)).symm)
  · rintro ⟨_, ⟨hc⟩⟩
    exact Cofork.IsColimit.epi hc

theorem reductions_iff_quotients (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n) :
    (∀ n, LocalReduction (f n) p d n) ↔
      (∀ n, FiniteLocal (L n) (Vectors p d n)) ∧
      (∀ n, IsReductionQuotient (f n) p n) := by
  rw [reductions_iff]
  exact and_congr_right fun he ↦ forall_congr' fun n ↦ epi_iff_quotient (he (n + 1)) (he n) (f n)

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

open Successive

variable (S)

/-- The full analytic frame tower and trace test from the sheaf quotient convention. -/
theorem quotient_frame_tower (L : ℕ → AbSheaf (S := S)) (f : ∀ n, L (n + 1) ⟶ L n)
    (h : ∀ n, FiniteLocal (L n) (Vectors p d n))
    (hq : ∀ n, IsReductionQuotient (f n) p n) :
    ∃ (B : ℕ → CommAlgCat.FiniteEtale.{0} R) (t : ∀ n, B n ⟶ B (n + 1))
      (hs : ∀ n, Function.Surjective (adicMap S (t n)).left.hom.base)
      (φ : ∀ n U, (U ⟶ obj (standard S (B n))) ≃ FullFrame (L n) p d n U),
      (∀ n (U V : Etale S) (u : V ⟶ U) (a : U ⟶ obj (standard S (B n))),
        φ n V (u ≫ a) = pullFrame u (φ n U a)) ∧
      (∀ n U (a : U ⟶ obj (standard S (B (n + 1)))) j,
        (φ n U (a ≫ transition t S n (n + 1) (Nat.le_succ _))).val j =
          (f n).hom.app (op U) ((φ (n + 1) U a).val j)) ∧
      (∀ n, AdicSpace.IsFiniteEtale (Affinoid.adic S (B n)).hom ∧
        Function.Surjective (Affinoid.adic S (B n)).hom.hom.base) ∧
      (∀ i j (hij : i ≤ j), AdicSpace.IsFiniteEtale (Site.adic (transition t S i j hij)) ∧
        Function.Surjective (base (transition t S i j hij))) ∧
      (∀ {π : R} (hπ : IsPseudoUniformizer π),
        Perfectoid.IsPerfectoidTateRing p (Total t S hs hπ) ↔
          TraceCriterion p (fun i ↦ ↥(B i).obj) (ringMap t)) := by

  exact reduction_frame_tower S L f ((reductions_iff_quotients L f).mpr ⟨h, hq⟩)

end ScottishEighteen.Affinoid.Site
end
