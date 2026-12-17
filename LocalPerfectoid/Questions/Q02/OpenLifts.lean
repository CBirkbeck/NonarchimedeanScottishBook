module

public import LocalPerfectoid.Questions.Q02.UniformSquare
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Strictness from exactness over a complete Tate ring

Open mapping for the difference, using the global ring as the scalar
ring, allows us to lift null coefficient families after each graph step.
No common normalisation of the four spectral norms is required.
-/

@[expose] public section
namespace ScottishBook.Question02.Graph
open TauCeti.Huber Filter Topology Metric

/-- Choose a preimage within the norm of the target of the infimum.
This avoids requiring a nearest point in the fibre. -/
theorem lift_null {X Y ι : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (f : X → Y) (h : IsOpenMap f) (hs : Function.Surjective f) (hz : f 0 = 0)
    {l : Filter ι} (d : ι → Y) (hd : Tendsto d l (𝓝 0)) :
    ∃ y, (∀ i, f (y i) = d i) ∧ Tendsto y l (𝓝 0) := by
  let F (a : Y) := {x | f x = a}
  have lift (a : Y) : ∃ x, f x = a ∧ ‖x‖ ≤ infDist 0 (F a) + ‖a‖ := by
    by_cases ha : a = 0
    · exact ⟨0, hz.trans ha.symm, by
        rw [norm_zero]; exact add_nonneg infDist_nonneg (norm_nonneg _)⟩
    have hn : (F a).Nonempty := hs a
    obtain ⟨x, hx, hx'⟩ := (infDist_lt_iff (x := (0 : X)) hn).mp
      (lt_add_of_pos_right _ (norm_pos_iff.mpr ha))
    exact ⟨x, hx, by simpa using hx'.le⟩
  choose y hy hn using fun i ↦ lift (d i)
  refine ⟨y, hy, Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hi := (h _ (isOpen_ball (x := (0 : X)) (ε := ε / 2))).mem_nhds
    (show (0 : Y) ∈ f '' ball 0 (ε / 2) from ⟨0, mem_ball_self (half_pos hε), hz⟩)
  filter_upwards [hd.eventually hi, Metric.tendsto_nhds.mp hd _ (half_pos hε)] with i h1 h2
  obtain ⟨x, hx, he⟩ := h1
  have hb : infDist 0 (F (d i)) ≤ dist 0 x := infDist_le_dist_of_mem he
  rw [dist_zero_right]
  rw [dist_zero_right] at h2
  rw [mem_ball, dist_zero_right] at hx
  rw [dist_zero_left] at hb
  exact (hn i).trans_lt ((add_lt_add (hb.trans_lt hx) h2).trans_eq (add_halves ε))

namespace Square

variable {A B C D : Type*} [NormedCommRing A] [NormedCommRing B]
  [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [IsTateRing A] {S : Square A B C D}

theorem Exact.strict (H : S.Exact) (hl : Continuous S.l) (hr : Continuous S.r)
    (hf : Continuous S.f) (hg : Continuous S.g) : S.Strict := by
  refine ⟨hl, hr, hf, hg, (H.embedding hl hr hf hg).isInducing, H, ?_⟩
  let j := S.l.prod S.r
  let k := S.f.comp S.l
  have hj : Continuous j := hl.prodMk hr
  let := j.toAlgebra
  let := k.toAlgebra
  let : ContinuousSMul A (B × C) :=
    ⟨(hj.comp continuous_fst).mul continuous_snd⟩
  let : ContinuousConstSMul A D :=
    ⟨fun a ↦ (continuous_const (y := k a)).mul continuous_id⟩
  let L : (B × C) →ₗ[A] D :=
    { toFun := fun x ↦ S.f x.1 - S.g x.2
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, map_add]
        abel
      map_smul' := by
        intro a x
        change S.f (S.l a * x.1) - S.g (S.r a * x.2) =
          S.f (S.l a) * (S.f x.1 - S.g x.2)
        rw [map_mul, map_mul, S.comm, mul_sub] }
  have hs : Function.Surjective L := by
    intro d
    obtain ⟨b, c, he⟩ := H.split d
    exact ⟨(b, c), he⟩
  have hc : Continuous L := (hf.comp continuous_fst).sub (hg.comp continuous_snd)
  exact fun d hd ↦ lift_null L (L.isOpenMap_of_isTateRing hs hc.continuousAt) hs
    (map_zero L) d hd

end Square
end ScottishBook.Question02.Graph
end
