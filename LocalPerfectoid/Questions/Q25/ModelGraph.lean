module
public import LocalPerfectoid.Questions.Q25.LocalPower

/-! # A continuous comparison map from a globally dense affinoid model -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

open scoped Pointwise

/-- A continuous map from a complete ring is a closed embedding if, in
an inducing representation of the source, the preimage of a zero
neighbourhood stays bounded. -/
theorem closed_of_bounded {E D L : Type} [CommRing E] [UniformSpace E]
    [IsUniformAddGroup E] [IsTopologicalRing E] [CompleteSpace E] [T2Space E]
    [CommRing D] [TopologicalSpace D] [CommRing L] [UniformSpace L] [IsUniformAddGroup L]
    [IsTopologicalRing L] [T2Space L]
    (f : E →+* L) (hc : Continuous f) (g : E →+* D) (hg : IsInducing g)
    (π : E) (hπ : IsUnit π) (ht : IsTopologicallyNilpotent (g π))
    {K : Set D} (hk : Huber.IsBounded K) {V : Set L} (hv : V ∈ 𝓝 0)
    (hi : ∀ x, f x ∈ V → g x ∈ K) : IsClosedEmbedding f := by
  apply IsUniformEmbedding.isClosedEmbedding
  apply AddMonoidHom.isUniformEmbedding_of_isEmbedding
  apply IsInducing.isEmbedding
  rw [IsTopologicalAddGroup.isInducing_iff_nhds_zero]
  refine le_antisymm (Filter.map_le_iff_le_comap.mp ?_) ?_
  · simpa only [Filter.Tendsto, map_zero] using hc.continuousAt (x := 0) |>.tendsto
  intro U hU
  rw [hg.nhds_eq_comap, map_zero] at hU
  obtain ⟨W, hW, hWU⟩ := Filter.mem_comap.mp hU
  obtain ⟨n, hn⟩ := hk.exists_pow_mul_subset ht hW
  obtain ⟨t, he⟩ := (hπ.pow n).exists_right_inv
  refine Filter.mem_comap.mpr ⟨(fun x ↦ f t * x) ⁻¹' V, ?_, ?_⟩
  · exact (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds
      (by change V ∈ 𝓝 (f t * 0); simpa only [mul_zero] using hv)
  intro x hx
  apply hWU
  have h : g (t * x) ∈ K := hi _ (by rw [map_mul]; exact hx)
  change g x ∈ W
  have he' : g π ^ n * g (t * x) = g x := by
    rw [← map_pow, ← map_mul, ← mul_assoc, he, one_mul]
  exact hn ⟨_, Set.mem_singleton _, _, h, he'⟩

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] (f : A →+* A) (u : ℕ → A →+* C) (v : ℕ → A →+* B)
    (hu : ∀ i x, u (i + 1) (f x) = u i x)
    (hv : ∀ i x, v (i + 1) (f x) = v i x)

private def raw : Subring (C × B) := ⨆ i, ((u i).prod (v i)).range

set_option linter.unusedSectionVars false in
omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [IsTateRing B] [IsUniformAddGroup C]
  [CompleteSpace C] [T2Space C] [IsTateRing C] [IsTateRing A] in
include hu hv in
private theorem raw_mem (x : C × B) : x ∈ raw u v ↔ ∃ n a, (u n a, v n a) = x := by
  have m : Monotone fun i ↦ ((u i).prod (v i)).range := by
    apply monotone_nat_of_le_succ
    rintro i _ ⟨a, rfl⟩
    exact ⟨f a, Prod.ext (hu i a) (hv i a)⟩
  rw [raw, Subring.mem_iSup_of_directed m.directed_le]
  rfl

variable [IsUniform C] [IsUniform B]

include hu hv in
/-- Two compatible cones over a tower, with the first jointly dense and
integrality preserved between the finite-stage images. Closing their joint
graph gives a continuous map respecting both plus rings. -/
theorem extend (huc : Continuous (u 0)) (hvc : Continuous (v 0))
    (hplus : ∀ i a, u i a ∈ R.plus → v i a ∈ S.plus)
    (hd : Dense (⋃ i, Set.range (u i))) :
    ∃ θ : C →+* B, Continuous θ ∧ (∀ a ∈ R.plus, θ a ∈ S.plus) ∧
      ∀ i, θ.comp (u i) = v i := by
  let G := (raw u v).topologicalClosure
  have hc : IsClosed (G : Set (C × B)) := (raw u v).isClosed_topologicalClosure
  have : CompleteSpace G := hc.completeSpace_coe
  let g := G.subtype
  let j : G →+* C := (RingHom.fst C B).comp g
  let k : G →+* B := (RingHom.snd C B).comp g
  have hj : Continuous j := continuous_fst.comp continuous_subtypeVal
  have hk : Continuous k := continuous_snd.comp continuous_subtypeVal
  have lo (x : G) (hx : j x ∈ R.plus) : k x ∈ S.plus := by
    have hsc : IsClosed (S.plus : Set B) :=
      S.plus.toAddSubgroup.isClosed_of_isOpen S.isRingOfIntegralElements.isOpen
    by_contra h
    obtain ⟨_, ⟨ha, hb⟩, hz⟩ := mem_closure_iff.mp
      (show x.val ∈ closure (raw u v : Set (C × B)) from x.property) _
      (R.isRingOfIntegralElements.isOpen.prod hsc.isOpen_compl)
      ⟨hx, h⟩
    obtain ⟨n, a, rfl⟩ := (raw_mem f u v hu hv _).mp hz
    exact hb (hplus n a ha)
  let w (i : ℕ) : A →+* G := ((u i).prod (v i)).codRestrict G fun a ↦
    (raw u v).le_topologicalClosure ((raw_mem f u v hu hv _).mpr ⟨i, a, rfl⟩)
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hi : IsClosedEmbedding j := by
    apply closed_of_bounded j hj g IsInducing.subtypeVal (w 0 π) (hπ.isUnit.map _)
      (hπ.map (show Continuous (g.comp (w 0)) from huc.prodMk hvc)).isTopologicallyNilpotent
      (IsUniform.isBounded_powerBoundedSubring.prod IsUniform.isBounded_powerBoundedSubring)
      (R.isRingOfIntegralElements.isOpen.mem_nhds (zero_mem _))
    intro x hx
    exact ⟨mem_powerBoundedSubring.mpr (R.isRingOfIntegralElements.isPowerBounded_of_mem hx),
      mem_powerBoundedSubring.mpr (S.isRingOfIntegralElements.isPowerBounded_of_mem (lo x hx))⟩
  have hj' : Surjective j := by
    intro c
    apply closure_minimal _ hi.isClosed_range (hd c)
    intro x hx
    obtain ⟨i, a, rfl⟩ := Set.mem_iUnion.mp hx
    exact ⟨w i a, rfl⟩
  let e := RingEquiv.ofBijective j ⟨hi.injective, hj'⟩
  have he : Continuous e.symm := hi.isInducing.continuous_iff.mpr
    (show Continuous (e ∘ e.symm) by
      simp only [Function.comp_def, RingEquiv.apply_symm_apply]; exact continuous_id)
  refine ⟨k.comp e.symm.toRingHom, hk.comp he, fun x hx ↦ lo _ ?_, fun i ↦ ?_⟩
  · change e (e.symm x) ∈ R.plus
    rwa [e.apply_symm_apply]
  · ext a
    change k (e.symm (e (w i a))) = v i a
    rw [e.symm_apply_apply]
    rfl

end ScottishTwentyFive.Eventual.Model
end
