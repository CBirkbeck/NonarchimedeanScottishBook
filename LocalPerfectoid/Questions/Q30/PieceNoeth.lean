module

public import LocalPerfectoid.Questions.Q30.OrdNoeth
public import LocalPerfectoid.Questions.Q30.Density
public import LocalPerfectoid.Questions.Q30.Overlap
public import LocalPerfectoid.Questions.Q30.Scalar

/-!
# Strong noetherianity on rational intervals crossing no threshold

On these intervals every active derivative is contractive throughout.
The graph with the free coordinates removed is isometric to the ordinary
annulus. The square-free decomposition with respect to the free variables
also decomposes the closed unit ball. This ball, though generally smaller
than the ring of power-bounded elements, is a noetherian ring of definition.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty
open TauCeti TauCeti.Huber

namespace Graph.Interval

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B] [NormOneClass B]
  (G : Tests B) (E : Finset ℕ)

/-- Constraining each coefficient to be integral gives a subring. -/
def integral : Subring ↥(ring G E) where
  carrier := {x | ‖x‖ ≤ 1}
  one_mem' := by
    apply Ambient.norm_le (1 : Ambient B)
    intro s
    rw [Ambient.coeff_one]
    split <;> simp
  zero_mem' := by simp
  add_mem' := fun {x y} hx hy ↦
    (IsUltrametricDist.norm_add_le_max x.val y.val).trans (max_le hx hy)
  neg_mem' := by
    intro x hx
    change ‖ - x‖ ≤ 1
    rwa [norm_neg]
  mul_mem' := fun {_ _} hx hy ↦ (norm_mul_le_of_le hx hy).trans (one_mul _).le

/-- Restoring the free variables is a finite extension at the level of
closed unit balls, with the same generators as after inverting π. -/
theorem integral_finite (e : RingOf (mute G E) ≃+* B)
    (hn : ∀ x, ‖x‖ = ‖e x‖) (U : Subring B) (hu : ∀ a, a ∈ U ↔ ‖a‖ ≤ 1) :
    ∃ f : U →+* integral G E, f.Finite := by
  let g := (embed G E).comp (e.symm.toRingHom.comp U.subtype)
  let f : U →+* integral G E := g.codRestrict _ fun a ↦ by
    change ‖e.symm a.val‖ ≤ 1
    rw [hn, e.apply_symm_apply]
    exact (hu _).mp a.property
  refine ⟨f, ?_⟩
  let := f.toAlgebra
  let v (J : E.powerset) : integral G E := ⟨epsilon G E J, epsilon_le_one G E J⟩
  apply Module.Finite.of_fg_top
  refine Submodule.fg_def.mpr ⟨Set.range v, Set.finite_range _, ?_⟩
  apply top_unique
  intro x _
  let p (J : E.powerset) := part x.val J.val (Finset.mem_powerset.mp J.property)
  have hp (J : E.powerset) : e (p J) ∈ U := by
    rw [hu, ← hn]
    refine le_trans ?_ (show ‖x.val‖ ≤ 1 from x.property)
    apply bound (vec (p J))
    intro s
    change ‖if Disjoint s E then Ambient.coeff x.val.val (s ∪ J.val) else 0‖ ≤ _
    split
    · exact Ambient.coeff_le _ _
    · rw [norm_zero]; exact norm_nonneg _
  let c (J : E.powerset) : U := ⟨e (p J), hp J⟩
  have he : x = ∑ J, c J • v J := by
    apply Subtype.ext
    change x.val = (integral G E).subtype _
    rw [map_sum, ← expansion x.val]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    change epsilon G E J * embed G E (p J) = embed G E (e.symm (e (p J))) * epsilon G E J
    rw [e.symm_apply_apply, mul_comm]
  rw [he]
  exact Submodule.sum_mem _ fun J _ ↦ Submodule.smul_mem _ (c J)
    (Submodule.subset_span (Set.mem_range_self J))

/-- A noetherian integral model of the scalar algebra gives strong
noetherianity on the graph as soon as the muted graph is isometric to it. -/
theorem strongly_noetherian (e : RingOf (mute G E) ≃+* B)
    (hn : ∀ x, ‖x‖ = ‖e x‖) (U : Subring B) [IsNoetherianRing U]
    (hu : ∀ a, a ∈ U ↔ ‖a‖ ≤ 1) {π : B} (hπ : IsUnit π) (hs : ‖π‖ < 1) :
    IsStronglyNoetherian ↥(ring G E) := by
  obtain ⟨f, hf⟩ := integral_finite G E e hn U hu
  let := f.toAlgebra
  have : Module.Finite U ↥(integral G E) := hf
  have : IsNoetherianRing ↥(integral G E) := IsNoetherianRing.of_finite U _
  let z := embed G E (e.symm π)
  have hz : IsUnit z := (hπ.map e.symm).map (embed G E)
  have hz' : ‖z‖ < 1 := by
    change ‖e.symm π‖ < 1
    rwa [hn, e.apply_symm_apply]
  have := IsTateRing.of_isUnit_norm_lt_one hz hz'
  have ho : IsOpen (integral G E : Set ↥(ring G E)) :=
    (integral G E).toAddSubgroup.isOpen_of_mem_nhds
      (Filter.mem_of_superset (Metric.ball_mem_nhds 0 zero_lt_one)
        (fun _ ha ↦ (mem_ball_zero_iff.mp ha).le))
  have hb : IsBounded (integral G E : Set ↥(ring G E)) :=
    (isBounded_closedBall_zero 1).subset fun _ ha ↦ mem_closedBall_zero_iff.mpr ha
  exact Annulus.strongly_noetherian_of_ball _ ho hb
    (IsPseudoUniformizer.of_norm_lt_one hz hz') hz'.le

end Graph.Interval

namespace Annulus
open Graph Correction Radii
variable {F : Type} [Field F] (p : ℕ) [CharP F p] [NeZero p] [PerfectRing F p]
  (l r : ℚ) (ha : a ≤ (l : ℝ)) (h : (l : ℝ) ≤ r) (hb : (r : ℝ) < b)
  (hs : ∀ i, (l : ℝ) ≤ s i → (r : ℝ) ≤ s i)

include p ha hs in
/-- The actual graph ring on a rational piece not crossing a threshold
is strongly noetherian, even when the set of free indices is nonempty. -/
theorem strongly_noetherian_piece :
    IsStronglyNoetherian ↥(piece F h (h.trans_lt hb)) := by
  let G := inner F h
  let E := free (h.trans_lt hb)
  let e := RingEquiv.ofBijective (scalar (Interval.mute G E))
    (muted_ordinary (scalar_dense p) ha h hb.le (h.trans_lt hb) hs).2
  have hn : ∀ x, ‖x‖ = ‖e x‖ := Interval.mute_norm (interval_contraction h (h.trans_lt hb) hs)
  have := noetherian_integral_ordinary (Residue F) l r (Rat.cast_le.mp h)
  refine Interval.strongly_noetherian G E e hn (powerBoundedSubring _) ?_
    (pi_unit _ _ _) (pi_small _ _ _)
  intro x
  exact mem_powerBoundedSubring.trans
    ((pseudo_pi _ _ _).isPowerBounded_iff_norm_le_one (norm_pow_mul _ h))

include p ha hs in
/-- The corresponding ring theorem, suitable for principal quotient patching. -/
theorem noetherian_rational_piece : IsNoetherianRing ↥(piece F h (h.trans_lt hb)) := by
  have := noetherian_ordinary (Residue F) l r (Rat.cast_le.mp h)
  exact noetherian_piece (scalar_dense p) ha h hb.le (h.trans_lt hb) hs

include p ha in
/-- Every rational overlap below the limiting radius is strongly noetherian. -/
theorem strongly_noetherian_overlap (hl : (l : ℝ) < b) :
    IsStronglyNoetherian ↥(piece F (le_refl (l : ℝ)) hl) :=
  strongly_noetherian_piece p l l ha le_rfl hl fun _ hi ↦ hi

end Annulus
end ScottishThirty
end
