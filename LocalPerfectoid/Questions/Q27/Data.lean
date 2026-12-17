module

public import LocalPerfectoid.Questions.Q27.SingleObstruction
public import LocalPerfectoid.Questions.Q27.PairStable
public import LocalPerfectoid.Questions.Q27.Stable
public import LocalPerfectoid.Questions.Q27.Noetherian

/-!
# An unbounded family of integral splitting obstructions

The two marked points on the `i`th pair of discs are separated by
`π^(i+1)`. A single coordinate with separation smaller than the scalar
being tested suffices.
-/

public section
namespace ScottishTwentySeven
open TauCeti.Huber ScottishTwenty

set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 240000

private theorem one_pair (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K]
    (d : K) [Fact (0 < ‖d‖ ∧ ‖d‖ < 1)] :
    ∃ (B : Type) (_ : NormedCommRing B) (_ : NormOneClass B) (_ : IsUltrametricDist B)
      (_ : CompleteSpace B) (_ : NormedAlgebra K B) (_ : IsTateRing B) (_ : IsStablyUniform B),
      SwanSeminormal B ∧ IsPowMul (‖·‖ : B → ℝ) ∧
      ∃ y z : B, ‖y‖ ≤ 1 ∧ z^2 = y * (y - algebraMap K B d) * z ∧
        ∀ t : K, ‖d‖ < ‖t‖ → ∀ w : B, ¬ ‖y*w - t • z‖ ≤ ‖d‖ :=
  ⟨Pair.A d, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Pair.stable d, Pair.swan d, Pair.pow_mul d, Pair.Y d, Pair.Z d,
    Pair.norm_Y d, Pair.relation d, Pair.obstruction d⟩

/-- A single complete, stably uniform, Swan-seminormal algebra with
congruence obstructions at arbitrarily small scales. -/
theorem example_data (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : NormOneClass A) (_ : IsUltrametricDist A)
      (_ : CompleteSpace A) (_ : NormedAlgebra K A) (_ : IsTateRing A),
      ¬ IsNoetherianRing A ∧ SwanSeminormal A ∧ IsPowMul (‖·‖ : A → ℝ) ∧ IsStablyUniform A ∧
      ∀ t : K, t ≠ 0 → ∃ (d : Aˣ) (y z : A), ‖(d:A)‖ ≤ 1 ∧ ‖y‖ ≤ 1 ∧
        z^2 = y * (y-d) * z ∧
        ∀ w : A, ¬ ‖(↑d⁻¹:A) * (y*w - algebraMap K A t * z)‖ ≤ 1 := by
  obtain ⟨π,hπ,hπ'⟩ := NormedField.exists_norm_lt_one K
  let d := fun i : ℕ ↦ π^(i+1)
  have hd (i : ℕ) : Fact (0 < ‖d i‖ ∧ ‖d i‖ < 1) :=
    ⟨by
      dsimp only [d]
      rw [norm_pow]
      exact ⟨pow_pos hπ _, pow_lt_one₀ hπ.le hπ' (Nat.succ_ne_zero i)⟩⟩
  choose E hE hOne hUl hCo hAlg hTate hSt hu using fun i ↦ one_pair K (d i)
  have hm : ∀ i, IsPowMul (‖·‖ : E i → ℝ) := fun i ↦ (hu i).2.1
  refine ⟨Seq K E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, not_noetherian K E, swan K E hm (fun i ↦ (hu i).1), powMul K E hm, stable K E hm, ?_⟩
  intro t ht
  obtain ⟨i,hi⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr ht) hπ'
  have hit : ‖d i‖ < ‖t‖ := by
    dsimp only [d]
    rw [norm_pow]
    exact (pow_le_pow_of_le_one hπ.le hπ'.le (Nat.le_succ i)).trans_lt hi
  obtain ⟨y,z,hy,hz,hw⟩ := (hu i).2.2
  exact single_obstruction K E i (d i) (norm_pos_iff.mp (hd i).out.1) (hd i).out.2.le
    y z hy hz t (hw t hit)

end ScottishTwentySeven
