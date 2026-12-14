module

public import LocalPerfectoid.Questions.Q30.ThirtyFlat
public import TauCeti.RingTheory.Huber.ClosedSubmodule
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Gluing at an endpoint by shifting errors

We patch noetherianity modulo a fixed element across a cut before passing
to any quotient. The restrictions to the overlap need only admit units
which make an error small on the whole side whenever it is already small
on the overlap. The inverse units have norm at most one on the overlap.

This removes the need to show flatness or identify a singleton Laurent
presentation and works even when the fixed element is a zero divisor.
-/

@[expose] public section
namespace ScottishThirty.Patching
open TauCeti.Huber Filter Topology

section Ideal
variable {A B : Type} [CommRing A] [CommRing B]

theorem noetherian_quotient_iff (g : A) :
    IsNoetherianRing (A ⧸ Ideal.span {g}) ↔ ∀ I : Ideal A, g ∈ I → I.FG := by
  let f := Ideal.Quotient.mk (Ideal.span {g})
  constructor
  · intro h I hg
    apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := f)
    · exact IsNoetherian.noetherian _
    · rw [show RingHom.ker f = Ideal.span {g} from Ideal.mk_ker,
        inf_eq_right.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hg)]
      exact Submodule.fg_span_singleton _
    · exact Ideal.Quotient.mk_surjective
  · intro h
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    have hg : g ∈ Ideal.comap f I := by
      rw [Ideal.mem_comap, show f g = 0 from
        Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _))]
      exact I.zero_mem
    exact (Ideal.map_comap_of_surjective f Ideal.Quotient.mk_surjective I) ▸
      Ideal.FG.map (h _ hg) f

/-- Generators on each side may be selected from the ideal on the union. -/
theorem finite_family_mod (l : A →+* B) (I : Ideal A) (g : A) (hg : g ∈ I)
    (hn : IsNoetherianRing (B ⧸ Ideal.span {l g})) :
    ∃ S : Set A, S.Finite ∧ S ⊆ I ∧ Ideal.map l I ≤ Ideal.span (l '' S) := by
  classical
  have hf : (Submodule.span B (l '' (I : Set A))).FG :=
    (noetherian_quotient_iff _).mp hn (Ideal.map l I) (Ideal.mem_map_of_mem l hg)
  obtain ⟨T, hT, heq⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).mp hf
  choose f hf hf' using fun t : T => hT t.property
  refine ⟨Set.range f, Set.finite_range f, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact hf i
  change Submodule.span B (l '' (I : Set A)) ≤ _
  rw [heq]
  apply Submodule.span_mono
  intro t ht
  exact ⟨f ⟨t, ht⟩, Set.mem_range_self _, hf' ⟨t, ht⟩⟩

end Ideal

section Endpoint
variable {B D : Type} [NormedCommRing B] [NormedCommRing D]

/-- The restriction to an endpoint. A small trace can be made small
on the whole side at no cost to the inverse on the overlap. -/
structure Endpoint (p : B →+* D) : Prop where
  dense : DenseRange p
  norm_le : ∀ x, ‖p x‖ ≤ ‖x‖
  shift : ∀ x ε, ‖p x‖ < ε → ∃ u v : B, v * u = 1 ∧ ‖p v‖ ≤ 1 ∧ ‖u * x‖ < ε

/-- For the annulus the two endpoint norms give the last estimate,
with c the norm of u at the other endpoint. -/
theorem endpoint_of_decay (p : B →+* D) (hd : DenseRange p)
    (hp : ∀ x, ‖p x‖ ≤ ‖x‖) (u v : B) (hu : v * u = 1) (hv : ‖p v‖ ≤ 1)
    (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (decay : ∀ (x : B) (n : ℕ), ‖u ^ n * x‖ ≤ max ‖p x‖ (c ^ n * ‖x‖)) :
    Endpoint p where
  dense := hd
  norm_le := hp
  shift := by
    intro x ε hε
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc hc').mul_const ‖x‖
    rw [zero_mul] at ht
    obtain ⟨n, hn, hn'⟩ := ((ht.eventually (gt_mem_nhds ((norm_nonneg _).trans_lt hε))).and
      (eventually_gt_atTop 0)).exists
    refine ⟨u ^ n, v ^ n, by rw [← mul_pow, hu, one_pow], ?_,
      (decay x n).trans_lt (max_lt hε hn)⟩
    rw [map_pow]
    exact (norm_pow_le' _ hn').trans (pow_le_one₀ (norm_nonneg _) hv)

end Endpoint

section Lifting
variable {𝕜 B D ι : Type} [NontriviallyNormedField 𝕜] [Fintype ι]
    [NormedCommRing B] [NormedCommRing D] [NormedAlgebra 𝕜 B]
    [CompleteSpace B] [IsTateRing B]

/-- Every ideal containing g is closed, even without prior closedness
of the principal ideal. Apply finite generation to its closure. -/
theorem closed_above (g : B) (h : IsNoetherianRing (B ⧸ Ideal.span {g}))
    (I : Ideal B) (hg : g ∈ I) : IsClosed (I : Set B) :=
  isClosed_of_module_finite_topologicalClosure I
    (Module.Finite.iff_fg.mpr ((noetherian_quotient_iff g).mp h _ (I.le_topologicalClosure hg)))

include 𝕜 in
/-- A uniform coefficient bound for an ideal that contains g. -/
theorem bounded_coefficients (a : ι → B) (g : B) (hg : g ∈ Ideal.span (Set.range a))
    (h : IsNoetherianRing (B ⧸ Ideal.span {g})) :
    ∃ C > 0, ∀ y ∈ Ideal.span (Set.range a), ∃ v : ι → B,
      ∑ i, v i * a i = y ∧ ‖v‖ ≤ C * ‖y‖ := by
  let I := Ideal.span (Set.range a)
  have : CompleteSpace I := (closed_above g h I hg).completeSpace_coe
  let L := Fintype.linearCombination B a
  have hL (v : ι → B) : L v = ∑ i, v i * a i := Fintype.linearCombination_apply B a v
  let T : (ι → B) →ₗ[B] I := L.codRestrict I (fun v =>
    Ideal.mem_span_range_iff_exists_fun.mpr ⟨v, (hL v).symm⟩)
  let U : (ι → B) →L[𝕜] I := ⟨T.restrictScalars 𝕜, by
    apply Continuous.subtype_mk
    rw [show ⇑L = fun v => ∑ i, v i * a i from funext hL]
    exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const⟩
  have hu : Function.Surjective U := by
    intro y
    obtain ⟨v, hv⟩ := Ideal.mem_span_range_iff_exists_fun.mp y.property
    exact ⟨v, Subtype.ext ((hL v).trans hv)⟩
  obtain ⟨C, hc, hC⟩ := U.exists_preimage_norm_le hu
  refine ⟨C, hc, fun y hy => ?_⟩
  obtain ⟨v, hv, hv'⟩ := hC ⟨y, hy⟩
  exact ⟨v, (hL v).symm.trans (congrArg Subtype.val hv), hv'⟩


include 𝕜 in
/-- Approximate a relation on the overlap, shift its error until small,
lift the small error, then undo the shift on the correction. -/
theorem Endpoint.dense_liftable {p : B →+* D} (H : Endpoint p)
    (a : ι → B) (w : ι → D) (hw : ∀ i, p (a i) = w i)
    (g : B) (hg : g ∈ Ideal.span (Set.range a))
    (h : IsNoetherianRing (B ⧸ Ideal.span {g})) :
    Dense (liftable p a w) := by
  obtain ⟨C, hc, hC⟩ := bounded_coefficients (𝕜 := 𝕜) a g hg h
  intro z
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hε' := half_pos hε
  let F (y : ι → D) := ∑ i, y i * w i
  have hz : F z.val = 0 := mem_relations.mp z.property
  have hf : Continuous F :=
    continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
  have hopen : IsOpen {y : ι → D | dist z.val y < ε / 2 ∧ ‖F y‖ < (ε / 2) / C} :=
    (isOpen_lt (continuous_const.dist continuous_id) continuous_const).inter
      (isOpen_lt hf.norm continuous_const)
  have hd : Dense (Set.univ.pi fun _ : ι => Set.range p) :=
    dense_pi _ (fun _ _ => H.dense)
  obtain ⟨y, hy, hy₁, hy₂⟩ := hd.exists_mem_open hopen
    ⟨z.val, by rw [dist_self]; exact hε', by rw [hz, norm_zero]; exact div_pos hε' hc⟩
  choose v hv using fun i => hy i trivial
  let e := ∑ i, v i * a i
  have he : e ∈ Ideal.span (Set.range a) := Ideal.mem_span_range_iff_exists_fun.mpr ⟨v, rfl⟩
  have hp : p e = F y := by simp only [e, map_sum, map_mul, hv, hw, F]
  obtain ⟨u, r, hru, hr, hu⟩ := H.shift e ((ε / 2) / C) (hp.symm ▸ hy₂)
  obtain ⟨d, hd₁, hd₂⟩ := hC (u * e) (Ideal.mul_mem_left _ _ he)
  have hd' : ‖d‖ < ε / 2 := hd₂.trans_lt ((lt_div_iff₀' hc).mp hu)
  let v' (i : ι) := v i - r * d i
  have hv' : Relation a v' := by
    unfold Relation v'
    simp_rw [sub_mul, mul_assoc r, Finset.sum_sub_distrib, ← Finset.mul_sum, hd₁,
      ← mul_assoc, hru, one_mul]
    exact sub_self e
  let z' : relations w := ⟨p ∘ v', by
    rw [mem_relations, Relation]
    simp only [Function.comp_apply, ← hw, ← map_mul, ← map_sum]
    exact (congrArg p (show ∑ i, v' i * a i = 0 from hv')).trans (map_zero p)⟩
  refine ⟨z', ⟨v', hv', fun i => rfl⟩, ?_⟩
  change dist z.val z'.val < ε
  have hdist : dist y z'.val < ε / 2 := by
    rw [dist_eq_norm, pi_norm_lt_iff hε']
    intro i
    change ‖y i - p (v i - r * d i)‖ < ε / 2
    rw [map_sub, hv, sub_sub_cancel, map_mul]
    have hbound := norm_mul_le_of_le hr ((H.norm_le (d i)).trans (norm_le_pi_norm d i))
    rw [one_mul] at hbound
    exact hbound.trans_lt hd'
  exact (dist_triangle _ y _).trans_lt ((add_lt_add hy₁ hdist).trans_eq (add_halves ε))

end Lifting
section Decay
variable {B D : Type} [NormedCommRing B] [NormedCommRing D]

theorem Endpoint.continuous {p : B →+* D} (h : Endpoint p) : Continuous p := by
  suffices LipschitzWith 1 p from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, NNReal.coe_one, one_mul]
  exact h.norm_le _

end Decay

section Descent
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- For a single ideal, only relations on the chosen list of generators
need to split. This lets us enforce the inclusion of a fixed element. -/
theorem Cut.descend_tuple
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    (H : Cut l r p q)
    {ι : Type} [Fintype ι] (g : ι → A)
    (splitRel : ∀ z : ι → D, Relation (p ∘ l ∘ g) z →
      ∃ (u : ι → B) (v : ι → C), Relation (l ∘ g) u ∧ Relation (r ∘ g) v ∧
        ∀ i, p (u i) - q (v i) = z i)
    (x : A) (hl : l x ∈ Ideal.span (Set.range (l ∘ g)))
    (hr : r x ∈ Ideal.span (Set.range (r ∘ g))) :
    x ∈ Ideal.span (Set.range g) := by
  obtain ⟨a, ha⟩ := Ideal.mem_span_range_iff_exists_fun.mp hl
  obtain ⟨b, hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hr
  have rel : Relation (p ∘ l ∘ g) (fun i => p (a i) - q (b i)) := by
    have ea := congrArg p ha
    have eb := congrArg q hb
    simp only [map_sum, map_mul, Function.comp_apply, H.comm] at ea eb
    unfold Relation
    simp only [Function.comp_apply, sub_mul, Finset.sum_sub_distrib, H.comm, ea, eb, sub_self]
  obtain ⟨u, v, hu, hv, huv⟩ := splitRel _ rel
  have match' (i : ι) : p (a i - u i) = q (b i - v i) := by
    rw [map_sub, map_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr (huv i).symm
  choose c hc hc' using fun i => H.glue _ _ (match' i)
  refine Ideal.mem_span_range_iff_exists_fun.mpr ⟨c, H.sep _ _ ?_ ?_⟩
  · unfold Relation at hu
    simp only [Function.comp_apply] at ha hu
    simp only [map_sum, map_mul, hc, sub_mul, Finset.sum_sub_distrib, ha, hu, sub_zero]
  · unfold Relation at hv
    simp only [Function.comp_apply] at hb hv
    simp only [map_sum, map_mul, hc', sub_mul, Finset.sum_sub_distrib, hb, hv, sub_zero]

end Descent

section Banach
variable {𝕜 A B C D : Type} [NontriviallyNormedField 𝕜] [CommRing A]
    [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
    [NormedAlgebra 𝕜 B] [NormedAlgebra 𝕜 C] [NormedAlgebra 𝕜 D]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsTateRing B] [IsTateRing C] [IsNoetherianRing D]

/-- The finite Banach relation module on the overlap suffices to
upgrade dense approximation on each side to exact decomposition. -/
theorem split_tuple {l : A →+* B} {r : A →+* C}
    (p : B →ₐ[𝕜] D) (q : C →ₐ[𝕜] D) (H : Cut l r p.toRingHom q.toRingHom)
    (hp : Endpoint p.toRingHom) (hq : Endpoint q.toRingHom)
    (e : A) (hB : IsNoetherianRing (B ⧸ Ideal.span {l e}))
    (hC : IsNoetherianRing (C ⧸ Ideal.span {r e}))
    {ι : Type} [Fintype ι] (g : ι → A) (he : e ∈ Set.range g)
    (z : ι → D) (hz : Relation (p.toRingHom ∘ l ∘ g) z) :
    ∃ (u : ι → B) (v : ι → C), Relation (l ∘ g) u ∧ Relation (r ∘ g) v ∧
      ∀ i, p (u i) - q (v i) = z i := by
  let w := p.toRingHom ∘ l ∘ g
  have hc : IsClosed (relations w : Set (ι → D)) := by
    have he : (relations w : Set (ι → D)) = {x | ∑ i, x i * w i = 0} := by
      ext v
      exact mem_relations
    rw [he]
    exact isClosed_eq (continuous_finsetSum _ (fun i _ =>
      (continuous_apply i).mul continuous_const)) continuous_const
  have : CompleteSpace (relations w) := hc.completeSpace_coe
  have : IsBoundedSMul D (relations w) := by
    apply IsBoundedSMul.of_norm_smul_le
    intro a x
    change ‖a • x.val‖ ≤ ‖a‖ * ‖x.val‖
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mpr
    intro i
    exact norm_mul_le_of_le le_rfl (norm_le_pi_norm x.val i)
  obtain ⟨i, rfl⟩ := he
  have hX := hp.dense_liftable (𝕜 := 𝕜) (l ∘ g) w (fun _ => rfl) (l (g i))
    (Ideal.subset_span (Set.mem_range_self (f := l ∘ g) i)) hB
  have hY := hq.dense_liftable (𝕜 := 𝕜) (r ∘ g) w (fun j => (H.comm (g j)).symm) (r (g i))
    (Ideal.subset_span (Set.mem_range_self (f := r ∘ g) i)) hC
  let P : B →L[𝕜] D := ⟨p.toLinearMap, hp.continuous⟩
  let Q : C →L[𝕜] D := ⟨q.toLinearMap, hq.continuous⟩
  let t : relations w := ⟨z, mem_relations.mpr hz⟩
  obtain ⟨n, x, y, b, c, hx, hy, he⟩ := dense_generators P Q H.diff _ _ hX hY t
  obtain ⟨u, hu, hu'⟩ := liftable_sum p.toRingHom (l ∘ g) w x hx b
  obtain ⟨v, hv, hv'⟩ := liftable_sum q.toRingHom (r ∘ g) w y hy c
  refine ⟨u, v, hu, hv, fun i => ?_⟩
  change p.toRingHom (u i) - q.toRingHom (v i) = z i
  rw [hu', hv']
  rw [Finset.sum_sub_distrib] at he
  exact congrArg (fun a : relations w => a.val i) he

/-- Noetherianity modulo one element glues by the endpoint estimate.
There are no flatness, regularity or closed ideal assumptions. -/
theorem noetherian_modulo_cut {l : A →+* B} {r : A →+* C}
    (p : B →ₐ[𝕜] D) (q : C →ₐ[𝕜] D) (H : Cut l r p.toRingHom q.toRingHom)
    (hp : Endpoint p.toRingHom) (hq : Endpoint q.toRingHom)
    (e : A) (hB : IsNoetherianRing (B ⧸ Ideal.span {l e}))
    (hC : IsNoetherianRing (C ⧸ Ideal.span {r e})) :
    IsNoetherianRing (A ⧸ Ideal.span {e}) := by
  classical
  rw [noetherian_quotient_iff]
  intro I he
  obtain ⟨S, hs, hsI, hS⟩ := finite_family_mod l I e he hB
  obtain ⟨T, ht, htI, hT⟩ := finite_family_mod r I e he hC
  let E := insert e (S ∪ T)
  have hE : E.Finite := (hs.union ht).insert _
  let : Fintype E := hE.fintype
  have heq : Set.range (Subtype.val : E → A) = E := Subtype.range_coe
  have hE' : E ⊆ I := Set.insert_subset he (Set.union_subset hsI htI)
  have hS' : S ⊆ E := Set.Subset.trans Set.subset_union_left (Set.subset_insert _ _)
  have hT' : T ⊆ E := Set.Subset.trans Set.subset_union_right (Set.subset_insert _ _)
  refine Submodule.fg_def.mpr ⟨E, hE, le_antisymm (Ideal.span_le.mpr hE') ?_⟩
  intro x hx
  rw [← heq]
  apply H.descend_tuple _ (split_tuple p q H hp hq e hB hC _ (by rw [heq]; exact Set.mem_insert _ _))
  · rw [Set.range_comp, heq]
    exact Ideal.span_mono (Set.image_mono hS') (hS (Ideal.mem_map_of_mem l hx))
  · rw [Set.range_comp, heq]
    exact Ideal.span_mono (Set.image_mono hT') (hT (Ideal.mem_map_of_mem r hx))

end Banach
end ScottishThirty.Patching
