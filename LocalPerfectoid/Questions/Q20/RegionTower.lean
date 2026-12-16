module
public import LocalPerfectoid.Questions.Q20.RegionBase

/-! # Functorial inclusions for a monotone sequence of cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree ScottishNine.Branch CategoryTheory Filter Topology
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 260000

variable {A : Type} [CommRing A] [UniformSpace A] [IsTopologicalRing A]
    [IsTateRing A]

variable (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
  (hπ : IsTopologicallyNilpotent (π:A)) (hn : Monotone n)

include hπ hn in
lemma bound_mono (v : spa (powerBoundedSubring A)) {i j : ℕ} (hij : i ≤ j) :
    v.val.valuation ((π:A)^n j) ≤ v.val.valuation ((π:A)^n i) := by
  rw [map_pow,map_pow]
  have h := ((isContinuous_def _).mp ((mem_spa_iff _ _).mp v.property).1)
    |>.lt_one_of_isTopologicallyNilpotent hπ
  exact pow_le_pow_of_le_one zero_le h.le (hn hij)

include hπ hn in
lemma outer_mono {i j : ℕ} (hij : i ≤ j) :
    region (outer P π d (n i)) ⊆ region (outer P π d (n j)) := by
  intro v hv
  exact (mem_outer ..).mpr ((bound_mono π n hπ hn v hij).trans ((mem_outer ..).mp hv))

include hπ hn in
lemma inner_anti {i j : ℕ} (hij : i ≤ j) :
    region (inner P π d (n j)) ⊆ region (inner P π d (n i)) := by
  intro v hv
  exact (mem_inner ..).mpr (((mem_inner ..).mp hv).trans (bound_mono π n hπ hn v hij))

lemma annulus_outer (i : ℕ) :
    region (annulus P π d n i) ⊆ region (outer P π d (n i)) := by
  cases i with
  | zero => exact Set.Subset.rfl
  | succ i => exact fun _ hv ↦ (mem_outer ..).mpr ((mem_annulus ..).mp hv).1

lemma annulus_inner (i : ℕ) :
    region (annulus P π d n (i+1)) ⊆ region (inner P π d (n i)) :=
  fun _ hv ↦ (mem_inner ..).mpr ((mem_annulus ..).mp hv).2

include hπ hn in
lemma part {i j : ℕ} (h : j ≤ i) :
    region (annulus P π d n j) ⊆ region (outer P π d (n i)) :=
  (annulus_outer ..).trans (outer_mono P π d n hπ hn h)

include hπ hn in
lemma tail {i j : ℕ} (h : i < j) :
    region (annulus P π d n j) ⊆ region (inner P π d (n i)) := by
  cases j with
  | zero => omega
  | succ j => exact (annulus_inner ..).trans (inner_anti P π d n hπ hn (Nat.le_of_lt_succ h))

include hπ hn in
lemma left (i : ℕ) :
    region (edge P π d (n i)) ⊆ region (annulus P π d n i) := by
  cases i with
  | zero => exact edge_outer ..
  | succ i =>
    intro v hv
    have he := (mem_edge ..).mp hv
    exact (mem_annulus ..).mpr ⟨he.le,he.ge.trans (bound_mono π n hπ hn v (Nat.le_succ i))⟩

include hπ hn in
lemma right (i : ℕ) :
    region (edge P π d (n i)) ⊆ region (annulus P π d n (i+1)) := by
  intro v hv
  have he := (mem_edge ..).mp hv
  exact (mem_annulus ..).mpr ⟨(bound_mono π n hπ hn v (Nat.le_succ i)).trans he.le,he.ge⟩

end ScottishTwenty.Shell.Regions
end
