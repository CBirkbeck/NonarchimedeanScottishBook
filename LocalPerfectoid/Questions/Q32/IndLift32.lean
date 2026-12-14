module

public import LocalPerfectoid.Questions.Q32.IndEnv32
public import LocalPerfectoid.Questions.Q32.Desc32Affinoid
public import LocalPerfectoid.Questions.Q32.Gen32Tensor
public import TauCeti.RingTheory.Huber.TateGauge.Normed

/-!
# Lifting deformations to a relative polydisc

Contractive endomorphisms moving each vector by at most its norm times
the parameter norm act tamely on the completed tensor product. The lifting
property is preserved by isometric changes of coordinates.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Ind32
open TauCeti.Huber TauCeti.Huber.CompletedTensor TauCeti.Perfectoid Taylor32 Topology Filter

variable {K : Type} [NontriviallyNormedField K]
set_option maxHeartbeats 1000000

theorem Lift.pre_equiv {S T U : Type} [NormedCommRing S] [NormedCommRing T]
    [Algebra K S] [Algebra K T] [CommRing U] [TopologicalSpace U] [IsTopologicalRing U]
    [IsTateRing U] {b : T →+* U} (h : Lift K b) (e : S ≃ₐ[K] T)
    (he : Isometry e) (hi : Isometry e.symm) :
    Lift K (b.comp e.toRingEquiv.toRingHom) := by
  refine ⟨h.1.comp he.continuous, ?_⟩
  intro φ hφ hm
  let g (d : K) := e.toAlgHom.comp ((φ d).comp e.symm.toAlgHom)
  have hn := he.norm_map_of_map_zero (map_zero e)
  have hn' := hi.norm_map_of_map_zero (map_zero e.symm)
  have hg (d : K) (x : T) : ‖g d x‖ ≤ ‖x‖ := by
    change ‖e (φ d (e.symm x))‖ ≤ _
    rw [hn]
    exact (hφ d _).trans (hn' x).le
  have hm' (d : K) (x : T) : ‖x - g d x‖ ≤ ‖d‖ * ‖x‖ := by
    have H := hm d (e.symm x)
    rw [← hn (_ - _), map_sub, e.apply_symm_apply, hn'] at H
    exact H
  obtain ⟨π,ψ,hψ,heψ⟩ := h.2 g hg hm'
  refine ⟨π,ψ,?_,?_⟩
  · change Tame _ _ (b (e _))
    rwa [e.commutes]
  · filter_upwards [heψ] with d hd
    intro z
    change ψ d (b (e z)) = b (e (φ d z))
    rw [hd]
    change b (e (φ d (e.symm (e z)))) = _
    rw [e.symm_apply_apply]

variable [IsUltrametricDist K] [CompleteSpace K]

variable (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [Algebra K A] [IsAdicHom (algebraMap K A)]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
include p

/-- No norm on the perfectoid algebra is part of the input. The Tate
gauge used for the disc comparison retains the given uniform structure. -/
theorem stable_tensor (n : ℕ) :
    letI := gaussDiscAdic K n
    IsStablyUniform (CompletedTensor K A (Disc K (Fin n))) := by
  let _ := gaussDiscAdic K n
  obtain ⟨d⟩ := (inferInstance : Nonempty (TateNormDatum A))
  let _ := tateNormedCommRing d
  have _ := isUltrametricDist_tateNormedCommRing d
  exact gauss_tensor_stable K n (problem32_disc_all (A := A) (Fin n) p).1

theorem lift_tensor (n : ℕ) :
    letI := gaussDiscAdic K n
    Lift K (inr K A (Disc K (Fin n))) := by
  let _ := gaussDiscAdic K n
  let T := Disc K (Fin n)
  have _ := stable_tensor (K := K) A p n
  have _ := IsStablyUniform.isUniform (A := CompletedTensor K A T)
  refine ⟨continuous_inr K A T, ?_⟩
  intro φ hn hm
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  have hp := IsPseudoUniformizer.map (continuous_algebraMap K T) hπ
  have hc (d : K) : Continuous (φ d).toRingHom := by
    apply LipschitzWith.continuous (K := 1)
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← map_sub, dist_eq_norm, NNReal.coe_one, one_mul]
    exact hn _ _
  have h : Tame (𝓝 (0 : K)) (fun d => (φ d).toRingHom) (algebraMap K T π) := by
    refine ⟨hp, Eventually.of_forall (fun d => ⟨hc d,(φ d).commutes π⟩), ?_⟩
    intro w
    let ε := (‖w‖ + 1)⁻¹
    have hε : 0 < ε := by unfold ε; positivity
    filter_upwards [Metric.ball_mem_nhds (0 : K) hε] with d hd
    rw [Metric.mem_ball, dist_zero_right] at hd
    intro z hz
    have hb := mem_powerBoundedSubring.mp hz
    have hzn : ‖z‖ ≤ 1 :=
      (hp.isPowerBounded_iff_norm_le_one (fun x {_} _ => norm_pow x _)).mp hb
    refine ⟨hb, pb_map (hc d) hb, IsPowerBounded.of_norm_le_one ?_⟩
    calc
      ‖w * (z - φ d z)‖ ≤ ‖w‖ * ‖z - φ d z‖ := norm_mul_le _ _
      _ ≤ ‖w‖ * (‖d‖ * ‖z‖) := mul_le_mul_of_nonneg_left (hm d z) (norm_nonneg _)
      _ ≤ ‖w‖ * ε := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_right (norm_nonneg _) hzn).trans hd.le) (norm_nonneg _)
      _ ≤ 1 := mul_inv_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)
  exact ⟨π, h.tensor K A (Eventually.of_forall fun d k => (φ d).commutes k)⟩

end LocalPerfectoid.ScottishBook.Ind32
