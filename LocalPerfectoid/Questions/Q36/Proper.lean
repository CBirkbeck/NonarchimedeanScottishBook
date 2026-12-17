module

public import LocalPerfectoid.Questions.Q36.Stage
public import LocalPerfectoid.Questions.Q36.Enumeration
public import LocalPerfectoid.Questions.Q36.Limit

/-! # A proper isometric endomorphism at every prime -/

@[expose] public section
noncomputable section
namespace ScottishBookTame
open Filter Topology Polynomial Escape

variable {K : Type} [NormedField K] (p : ℕ) [hp : Fact p.Prime] [CharP K p]
    [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K]
    (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})

omit [CompleteSpace K] in
include ht ht' in
lemma approximants (a : ℕ → K) :
    ∃ s : ∀ n, Stage p t a n, ∀ n, ‖(s n).x - (s (n + 1)).x‖ < ‖t‖ ^ (n + 2) := by
  let s₀ : Stage p t a 0 := {
    b := 0
    P := X
    x := t
    bound := by simp
    deriv := by simp
    definedOver := ⟨X, map_X _⟩
    natural := by simp
    size := rfl
    root := by simp
    avoids := fun _ h ↦ (Nat.not_lt_zero _ h).elim }
  let s : ∀ n, Stage p t a n := Nat.rec s₀
    (fun _ z ↦ (Stage.successor ht ht' z).choose)
  exact ⟨s, fun n ↦ (Stage.successor ht ht' (s n)).choose_spec⟩

include ht ht' hd in
/-- The image misses an explicit open ball around the parameter. -/
theorem proper_isometry :
    ∃ g : K →+* K, Isometry g ∧ ¬ Function.Surjective g ∧
      ‖t‖ ^ (p ^ 2 * 4 + 1) ≤ Metric.infDist t (g.fieldRange : Set K) := by
  obtain ⟨a, ha⟩ := enumerate_algebraic t
  obtain ⟨s, hs⟩ := approximants p t ht ht' a
  let x : ℕ → K := fun n ↦ (s n).x
  have hC : CauchySeq x := by
    apply cauchySeq_of_le_geometric ‖t‖ (‖t‖ ^ 2) ht'
    intro n
    rw [dist_eq_norm, mul_comm, ← pow_add]
    exact (hs n).le
  obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hC
  choose e he hex using fun n ↦ algebraic_isometry p t ht ht' hd (s n).algebraic (s n).size
  let y := fun n ↦ (e n).symm t
  have hy (z : K) (hz : IsAlgebraic (Subfield.closure ({t} : Set K)) z) :
      ∀ᶠ n in atTop, ‖t‖ ^ (p ^ 2 * 4 + 1) ≤ ‖y n - z‖ := by
    obtain ⟨i, rfl⟩ := (show z ∈ Set.range a by rw [ha]; exact hz)
    exact (eventually_gt_atTop i).mono fun n hn ↦
      Stage.separate ht ht' (s n) (e n) (hex n) i hn
  obtain ⟨g, hg, hn, _, hr⟩ := isometry_of_limit p t ht ht' hd hu e he hex
    (fun n ↦ (e n).apply_symm_apply t) (pow_pos ht _) hy
  exact ⟨g, hg, hn, hr⟩

include ht ht' hd in
theorem proper_dense {D : Set K} (ho : IsOpen D) (hD : D ⊆ punctured K) :
    Dense {x : D | x.val ∉ goodParameters p t} := by
  obtain ⟨g, hg, hn, _⟩ := proper_isometry p t ht ht' hd
  exact bad_dense p t ht ht' hd g hg.continuous hn ho hD

end ScottishBookTame

namespace LocalPerfectoid.ScottishBook
open ScottishBookTame ScottishBookTame.Model

theorem problem36_proper (p : ℕ) [Fact p.Prime] :
    ∃ g : K p →+* K p, Isometry g ∧ ¬ Function.Surjective g ∧
      ‖t p‖ ^ (p ^ 2 * 4 + 1) ≤ Metric.infDist (t p) (g.fieldRange : Set (K p)) :=
  proper_isometry p (t p) (t_pos p) (t_lt p) (Model.dense p)

theorem problem36_bad_dense (p : ℕ) [Fact p.Prime] {D : Set (K p)}
    (ho : IsOpen D) (hD : D ⊆ punctured (K p)) :
    Dense {x : D | x.val ∉ goodParameters p (t p)} :=
  proper_dense p (t p) (t_pos p) (t_lt p) (Model.dense p) ho hD

end LocalPerfectoid.ScottishBook
end
