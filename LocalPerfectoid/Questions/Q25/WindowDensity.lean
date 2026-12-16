module
public import LocalPerfectoid.Questions.Q25.WindowSections
public import LocalPerfectoid.Questions.Q25.AffineCofinal

/-! # Density on an affinoid inverse-image tower -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace Opposite
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1500000

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ}
  (c : PerfectPathChart F p)

variable (V : Opens X) (a : ℕ → AffineOpen X)
  (ha : ∀ i, Set.range (a i).j.base = {x | (F.base)^[i] x ∈ V})
  (hc : Set.range c.u = {t | t.val 0 ∈ V})

namespace PerfectPathChart

include ha hc in
theorem window_dense (w : ∀ i, c.A ⟶ (a i).A)
    (hw : ∀ i, w i ≫ (a i).j = c.L i) :
    Dense (⋃ i, Set.range (w i).appTop) := by
  apply c.dense_of_cofinal (fun i ↦ (a i).A) (fun i ↦ (a i).j) w hw
  intro i U hU
  have h (x : Paths F.base) (hx : x.val 0 ∈ V) : x.val i ∈ U := by
    obtain ⟨b,rfl⟩ := show x ∈ Set.range c.u by rw [hc]; exact hx
    exact hU ⟨b,(c.hl b i).symm⟩
  obtain ⟨k,hk⟩ := affine_cofinal F V a ha i U h
  refine ⟨k,fun y ↦ hk _ ?_⟩
  have hy : (a (i+k)).j.base y ∈ Set.range (a (i+k)).j.base := Set.mem_range_self y
  rw [ha] at hy
  exact hy

include ha hc in
theorem window_lifts :
    ∃ w : ∀ i, c.A ⟶ (a i).A, (∀ i, w i ≫ (a i).j = c.L i) ∧
      Dense (⋃ i, Set.range (w i).appTop) := by
  have h (i : ℕ) : Set.range (c.L i).base ⊆ Set.range (a i).j.base := by
    rintro _ ⟨x,rfl⟩
    rw [ha]
    change (F.base)^[i] ((c.L i).base x) ∈ V
    rw [←c.hl,path_at_zero (F := F)]
    exact show c.u x ∈ {t | t.val 0 ∈ V} by rw [←hc]; exact Set.mem_range_self x
  let w (i : ℕ) := IsOpenImmersion.lift (a i).j (c.L i) (h i)
  have hw (i : ℕ) : w i ≫ (a i).j = c.L i := IsOpenImmersion.lift_fac _ _ _
  exact ⟨w,hw,c.window_dense V a ha hc w hw⟩

theorem window_ring_dense (w : ∀ i, c.A ⟶ (a i).A)
    (hd : Dense (⋃ i, Set.range (w i).appTop)) :
    Dense (⋃ i, Set.range (presentationLimitHomPairHom (a i).Q c.Q
      (a i).S c.S (a i).hQ c.hQ (w i)).toRingHom) := by
  let I := presentationLimitPreAdicSpaceTopIso c.Q c.S.plus
    c.S.isRingOfIntegralElements.isPowerBounded_of_mem c.hQ
  intro x
  have hx : I.hom.val (I.inv.val x) = x :=
    congrArg (fun f ↦ f.val x) I.inv_hom_id
  rw [←hx]
  apply closure_minimal _ (isClosed_closure.preimage I.hom.property) (hd (I.inv.val x))
  intro y hy
  obtain ⟨i,b,rfl⟩ := Set.mem_iUnion.mp hy
  apply subset_closure
  let J := presentationLimitPreAdicSpaceTopIso (a i).Q (a i).S.plus
    (a i).S.isRingOfIntegralElements.isPowerBounded_of_mem (a i).hQ
  refine Set.mem_iUnion.mpr ⟨i,J.hom.val b,?_⟩
  rw [presentationLimitHomPairHom_toRingHom,
    presentationLimitHomRingHom_eq_comp_presentationLimitAppTop,
    presentationLimitAppTop_eq_appTop_comp,RingHom.comp_apply,RingHom.comp_apply]
  have he : J.inv.val (J.hom.val b) = b :=
    presentationLimitPreAdicSpaceTopIso_hom_inv_id_apply _ _ _ _ _
  exact congrArg (fun t ↦ I.hom.val ((w i).appTop t)) he

end PerfectPathChart
end ScottishTwentyFive.Eventual.Rigid
end
