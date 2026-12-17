module

public import LocalPerfectoid.Questions.Q20.ArcDVR
public import TauCeti.RingTheory.Affinoid.TopologicallyFiniteType
public import TauCeti.RingTheory.Affinoid.Integral.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.IntegrallyClosed
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval

/-! # Two copies of a disc meeting at two points -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven.Pair
open TauCeti TauCeti.Huber MvPowerSeries ScottishTwenty ScottishTwenty.Ordinary
open IsUltrametricDist

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 240000

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]

abbrev D := MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 ↦ 1)

def T : D K := ⟨X 0,isRestricted_monomial _ (Finsupp.single 0 1) 1⟩

theorem norm_T : ‖T K‖ = 1 := norm_X _

variable {K} [CompleteSpace K]

def ev (d : K) (hd : ‖d‖ ≤ 1) : D K →+* K :=
  restrictedEval₂ (RingHom.id K) (fun _ ↦ d) (fun _ ↦ le_rfl) (fun _ ↦ hd)

theorem continuous_ev (d : K) (hd : ‖d‖ ≤ 1) : Continuous (ev d hd) :=
  continuous_restrictedEval₂ _ _ _ _

theorem ev_T (d : K) (hd : ‖d‖ ≤ 1) : ev d hd (T K) = d :=
  restrictedEval₂_X _ _ _ _ _

theorem ev_C (d : K) (hd : ‖d‖ ≤ 1) (t : K) : ev d hd (algebraMap K (D K) t) = t :=
  restrictedEval₂_algebraMap _ _ _ _ _

variable (d : K) [hd : Fact (0 < ‖d‖ ∧ ‖d‖ < 1)]

/-- Vanishing at the two marked points. -/
def J : Ideal (D K) :=
  RingHom.ker (ev 0 (by simp)) ⊓ RingHom.ker (ev d hd.out.2.le)

/-- The pair algebra. -/
abbrev A := Double.ring K (J d)

theorem mem (f : D K × D K) : f ∈ A d ↔
    ev 0 (by simp) f.1 = ev 0 (by simp) f.2 ∧ ev d hd.out.2.le f.1 = ev d hd.out.2.le f.2 := by
  rw [A,Double.mem,J,Ideal.mem_inf,RingHom.mem_ker,RingHom.mem_ker,map_sub,map_sub,
    sub_eq_zero,sub_eq_zero]

instance complete : CompleteSpace (A d) := by
  refine (IsClosed.isComplete ?_).completeSpace_coe
  let h : ‖(0:K)‖ ≤ 1 := by simp
  have he : (A d : Set (D K × D K)) =
      {f | ev 0 h f.1 = ev 0 h f.2} ∩ {f | ev d hd.out.2.le f.1 = ev d hd.out.2.le f.2} :=
    Set.ext (mem d)
  rw [he]
  exact (isClosed_eq ((continuous_ev _ h).comp continuous_fst)
    ((continuous_ev _ h).comp continuous_snd)).inter (isClosed_eq
    ((continuous_ev _ hd.out.2.le).comp continuous_fst)
    ((continuous_ev _ hd.out.2.le).comp continuous_snd))

theorem norm_def (w : A d) : ‖w‖ = max ‖w.val.1‖ ‖w.val.2‖ := rfl

instance ultra : IsUltrametricDist (A d) := by
  apply isUltrametricDist_of_isNonarchimedean_norm
  intro f g
  rw [norm_def,norm_def,norm_def,max_max_max_comm]
  exact max_le_max (norm_add_le_max f.val.1 g.val.1) (norm_add_le_max f.val.2 g.val.2)

instance tate : IsTateRing (A d) := IsTateRing.of_normedAlgebra K _

theorem pow_mul : IsPowMul (‖·‖ : A d → ℝ) := by
  intro f n _
  change max ‖f.val.1^n‖ ‖f.val.2^n‖ = max ‖f.val.1‖ ‖f.val.2‖ ^ n
  rw [norm_pow,norm_pow]
  rcases le_total ‖f.val.1‖ ‖f.val.2‖ with h|h
  · rw [max_eq_right h,max_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)]
  · rw [max_eq_left h,max_eq_left (pow_le_pow_left₀ (norm_nonneg _) h _)]

theorem swan : SwanSeminormal (A d) :=
  Double.swan _ _ (normal_swan _) ((RingHom.ker_isPrime _).isRadical.inf
    (RingHom.ker_isPrime _).isRadical)

end ScottishTwentySeven.Pair
end
