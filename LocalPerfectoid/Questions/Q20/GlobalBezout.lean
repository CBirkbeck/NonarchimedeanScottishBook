module
public import LocalPerfectoid.Questions.Q20.PairDecay
public import LocalPerfectoid.Questions.Q20.RegionCorrection
public import LocalPerfectoid.Questions.Q20.ShellBounds
public import LocalPerfectoid.Questions.Q20.ShellBezout

/-! # Global two-square division from pointwise two-sided power estimates -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree TauCeti.Perfectoid ScottishNine.Laurent
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 5600000
set_option synthInstance.maxHeartbeats 480000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] {P : PairOfDefinition A}

set_option maxRecDepth 8000 in
/-- Simultaneous vanishing is permitted. All the division and all the
matching corrections take place away from the zero locus of d. -/
theorem global_bezout (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1) (π : Aˣ)
    (d y t : A) (hπ : IsTopologicallyNilpotent (π:A)) {C : ℕ}
    (hC : 32 ≤ C) (hd : IsPowerBounded d)
    (h : ∀ v : MulRingSeminorm A, IsNonarchimedean v → Continuous v →
      (∀ b : powerBoundedSubring A, v (b:A) ≤ 1) → v (π:A) = c →
      c^C * v d^2 ≤ max (v y) (v t)^C ∧ max (v y) (v t)^C ≤ v d) :
    ∃ b e : A, y ^ 2 * b + t ^ 2 * e = d := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  let n := fun j : ℕ ↦ C*(j+1)
  have hns : StrictMono n := fun i j hij ↦ Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hn := hns.monotone
  let := normA p π hπ hc hc'
  let := normZ p π hπ hc hc' (d:A)
  have := z_ultra p π hπ hc hc' (d:A)
  let := normU p hc hc' P π d n hπ
  let := normV p hc hc' P π d n hπ
  let := normE p hc hc' P π d n hπ
  let := normF p hc hc' P π d n hπ
  have : ∀ i, IsPerfectoidTateRing p (E P π d n i) :=
    fun i ↦ sections_perfectoid p _ (annulus_open P π d n i)
  have : ∀ i, IsPerfectoidTateRing p (F P π d n i) :=
    fun i ↦ sections_perfectoid p _ (edge_open P π d (n i))
  have : ∀ i, IsUltrametricDist (E P π d n i) :=
    fun i ↦ gauge_ultra p π hπ hc hc' _ (annulus_open P π d n i)
  have : ∀ i, IsUltrametricDist (F P π d n i) :=
    fun i ↦ gauge_ultra p π hπ hc hc' _ (edge_open P π d (n i))
  have hb := shell_bounds p hc hc' P π d y t hπ hC hd h
  let vE := fun i ↦ gauge_scale p π hπ hc hc' _ (annulus_open P π d n i)
  let vF := fun i ↦ gauge_scale p π hπ hc hc' _ (edge_open P π d (n i))
  have hl (i) := res_apply (left P π d n hπ hn i)
  have hr (i) := res_apply (right P π d n hπ hn i)
  refine BaseCuts.bezout_of_estimates hc hc' (cuts p hc hc' P π d n hπ hn) (sq_nonneg _)
    (detect_norm p hc hc' P π d n hπ hns.tendsto_atTop)
    (fun i x ↦ (hl i x).trans (hr i x).symm)
    (fun i ↦ res_le p π hπ hc hc' (annulus_open ..) (edge_open ..) (right P π d n hπ hn i))
    d y t (z_zero d) hC (fun i ↦ (hb i).1) (fun i ↦ (hb i).2.1) ?_ ?_
    (bounded_correction p hc hc' P π d n hπ hn)
  · intro i
    have hu := (hb i).2.1.trans (pow_le_one₀ hc.le hc'.le)
    exact shell_bezout p hc hc' (vE i) (gauge_pow p π hπ hc hc' _ (annulus_open P π d n i))
      (2*i+4) _ _ ((le_max_left ..).trans hu) ((le_max_right ..).trans hu) (hb i).2.2 _
  · intro i
    refine shell_syzygy p hc hc' (vF i) (gauge_pow p π hπ hc hc' _ (edge_open P π d (n i)))
      (2*i+4) _ _ ?_
    intro v hv ht hpb he
    obtain ⟨hv',ht',hpb',he'⟩ := (vE i).pull (vF i) (L P π d n hπ hn i)
      (hl i (π:A)) (res_cont _) hv ht hpb he
    simpa only [MulRingSeminorm.comp_apply] using (hb i).2.2 _ hv' ht' hpb' he'

end ScottishTwenty.Shell.Regions
end
