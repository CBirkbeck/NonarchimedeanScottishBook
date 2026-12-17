module
public import LocalPerfectoid.Questions.Q09.LaurentTree
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral

/-! # Rational shell presentations and their covering property at arbitrary rank -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree Filter Topology
open scoped Classical

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    (P : PairOfDefinition A) (π : Aˣ) (d : A)

/-- |π|^m ≤ |d|. -/
def outer (m : ℕ) : P.Presentation :=
  branch (Presentation.trivial P) (π ^ m) ((π : A) ^ m) d

/-- |d| ≤ |π|^m. -/
def inner (m : ℕ) : P.Presentation :=
  branch (Presentation.trivial P) (π ^ m) d ((π : A) ^ m)

/-- The common boundary of the two sides. -/
def edge (m : ℕ) : P.Presentation :=
  (outer P π d m).commonRefinement (inner P π d m)

/-- The initial shell is the whole first outer region. -/
def annulus (n : ℕ → ℕ) : ℕ → P.Presentation
  | 0 => outer P π d (n 0)
  | i + 1 => (outer P π d (n (i + 1))).commonRefinement (inner P π d (n i))

lemma outer_open (m : ℕ) : Admissible (outer P π d m) :=
  admissible_branch (admissible_trivial P) _ _ _

lemma inner_open (m : ℕ) : Admissible (inner P π d m) :=
  admissible_branch (admissible_trivial P) _ _ _

lemma edge_open (m : ℕ) : Admissible (edge P π d m) :=
  admissible_common (outer_open ..) (inner_open ..)

lemma annulus_open (n : ℕ → ℕ) (i : ℕ) : Admissible (annulus P π d n i) := by
  cases i with
  | zero => exact outer_open ..
  | succ i => exact admissible_common (outer_open ..) (inner_open ..)

variable {Aplus : Subring A} (v : spa Aplus)

lemma mem_outer (m : ℕ) : v ∈ domain Aplus (outer P π d m) ↔
    v.val.valuation ((π : A) ^ m) ≤ v.val.valuation d := by
  rw [outer, mem_branch, domain_trivial, Units.val_pow_eq_pow_val]
  simp only [Set.mem_univ, true_and, and_self]

lemma mem_inner (m : ℕ) : v ∈ domain Aplus (inner P π d m) ↔
    v.val.valuation d ≤ v.val.valuation ((π : A) ^ m) := by
  rw [inner, mem_branch, domain_trivial, Units.val_pow_eq_pow_val]
  simp only [Set.mem_univ, true_and, le_refl, and_true]

lemma mem_edge (m : ℕ) : v ∈ domain Aplus (edge P π d m) ↔
    v.val.valuation ((π : A) ^ m) = v.val.valuation d := by
  rw [edge, domain_common, Set.mem_inter_iff, mem_outer, mem_inner, le_antisymm_iff]

lemma mem_annulus (n : ℕ → ℕ) (i : ℕ) : v ∈ domain Aplus (annulus P π d n (i + 1)) ↔
    v.val.valuation ((π : A) ^ n (i + 1)) ≤ v.val.valuation d ∧
    v.val.valuation d ≤ v.val.valuation ((π : A) ^ n i) := by
  rw [annulus, domain_common, Set.mem_inter_iff, mem_outer, mem_inner]

/-- Continuity gives the first threshold below a nonzero value of d.
There is no rank-one restriction or monotonicity assumption. -/
theorem cover (hπ : IsTopologicallyNilpotent (π : A)) {n : ℕ → ℕ}
    (hn : Tendsto n atTop atTop) (hd : v.val.valuation d ≠ 0) :
    ∃ i, v ∈ domain Aplus (annulus P π d n i) := by
  have hc := (isContinuous_def _).mp ((mem_spa_iff _ _).mp v.property).1
  have hit : ∃ i, v.val.valuation ((π : A) ^ n i) ≤ v.val.valuation d := by
    have h : Tendsto (fun i ↦ (π : A) ^ n i) atTop (𝓝 0) := hπ.comp hn
    obtain ⟨i, hi⟩ := (h.eventually_mem ((Valuation.isContinuous_def.mp hc d).mem_nhds
      (show v.val.valuation 0 < v.val.valuation d by
        rw [map_zero]; exact pos_iff_ne_zero.mpr hd))).exists
    exact ⟨i, le_of_lt hi⟩
  have hs := Nat.find_spec hit
  have hl (i : ℕ) (hi : i < Nat.find hit) := Nat.find_min hit hi
  refine ⟨Nat.find hit, ?_⟩
  cases e : Nat.find hit with
  | zero =>
    rw [annulus, mem_outer]
    rwa [e] at hs
  | succ i =>
    rw [mem_annulus]
    exact ⟨by rwa [e] at hs, le_of_not_ge (hl i (by omega))⟩

/-- In particular one can use the powers p^(e i), as in Laurent gluing. -/
theorem cover_pow (hπ : IsTopologicallyNilpotent (π : A)) {p : ℕ} (hp : p.Prime)
    {e : ℕ → ℕ} (he : Tendsto e atTop atTop) (hd : v.val.valuation d ≠ 0) :
    ∃ i, v ∈ domain Aplus (annulus P π d (fun i ↦ p ^ (e i)) i) :=
  cover P π d v hπ (tendsto_atTop_mono (fun i ↦ (Nat.lt_pow_self hp.one_lt (n := e i)).le) he) hd

end ScottishTwenty.Shell.Regions
end
