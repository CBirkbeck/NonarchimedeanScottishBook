module
public import LocalPerfectoid.Questions.Q20.BoundedCorrection

/-! # Summing arbitrary boundary corrections on Laurent shells -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree TauCeti.Perfectoid ScottishNine.Laurent
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] {P : PairOfDefinition A}
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)

open Filter Topology

theorem bounded_correction (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
    (hπ : IsTopologicallyNilpotent (π:A)) (hn : Monotone n) :
    letI := normE p hc hc' P π d n hπ
    letI := normF p hc hc' P π d n hπ
    ∀ μ : ∀ i, F P π d n i, Tendsto (fun i ↦ ‖μ i‖) atTop (𝓝 0) →
    ∃ (s : ∀ i, E P π d n i) (B : ℝ), (∀ i, ‖s i‖ ≤ B) ∧
      ∀ i, L P π d n hπ hn i (s i) - R P π d n hπ hn i (s (i+1)) = μ i := by
  let := normA p π hπ hc hc'
  let := normZ p π hπ hc hc' d
  let := normU p hc hc' P π d n hπ
  let := normV p hc hc' P π d n hπ
  let := normE p hc hc' P π d n hπ
  let := normF p hc hc' P π d n hπ
  have : ∀ i, IsUltrametricDist (E P π d n i) :=
    fun i ↦ gauge_ultra p π hπ hc hc' _ (annulus_open P π d n i)
  refine (cuts p hc hc' P π d n hπ hn).bounded_correction
    (fun _ ↦ res_cont _) (fun _ ↦ res_cont _) ?_ ?_ ?_
  · intro i j h u
    change L P π d n hπ hn j (fromPrefix P π d n hπ hn i j h.le u) =
      R P π d n hπ hn j (fromPrefix P π d n hπ hn i (j+1) h u)
    unfold L R fromPrefix
    rw [← RingHom.comp_apply,← RingHom.comp_apply,res_comp,res_comp]
  · intro i j h v
    change L P π d n hπ hn j (fromTail P π d n hπ hn i j h v) =
      R P π d n hπ hn j (fromTail P π d n hπ hn i (j+1) (by omega) v)
    unfold L R fromTail
    rw [← RingHom.comp_apply,← RingHom.comp_apply,res_comp,res_comp]
  · intro i v
    change R P π d n hπ hn i (fromTail P π d n hπ hn i (i+1) (by omega) v) =
      res (edge_inner P π d (n i)) v
    unfold R fromTail
    rw [← RingHom.comp_apply,res_comp]

end ScottishTwenty.Shell.Regions
end
