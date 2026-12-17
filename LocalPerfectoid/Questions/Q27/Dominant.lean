module

public import LocalPerfectoid.Questions.Q27.Tail
public import Mathlib.Analysis.Normed.Ring.Units

/-! # Eventual comparison with the limiting rational inequalities -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open Filter Topology IsUltrametricDist TauCeti TauCeti.Huber

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 240000

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (E : ℕ → Type) [∀ i, NormedCommRing (E i)] [∀ i, NormOneClass (E i)]
  [∀ i, NormedAlgebra K (E i)] [∀ i, IsUltrametricDist (E i)] [∀ i, CompleteSpace (E i)]

/-- On the late tail, an element with nonzero limit is invertible with controlled inverse. -/
theorem cut_inverse (x : Seq K E) (hx : 0 < ‖lim K E x‖) :
    ∀ᶠ n in atTop, ∃ v : Seq K E, cut K E n x * v = 1 ∧ ‖lim K E x‖ * ‖v‖ ≤ 1 := by
  let c := lim K E x
  let u := Units.map (constants K E).toMonoidHom (Units.mk0 c (norm_pos_iff.mp hx))
  have hu : ‖(↑u⁻¹ : Seq K E)‖⁻¹ = ‖c‖ := by
    change ‖constants K E c⁻¹‖⁻¹ = ‖c‖
    rw [norm_constants,norm_inv,inv_inv]
  filter_upwards [cut_close K E x hx] with n hn
  let w := u.ofNearby (cut K E n x) (hu.symm ▸ hn)
  let v : Seq K E := ↑w⁻¹
  have he : cut K E n x * v = 1 := w.mul_inv
  refine ⟨v,he,?_⟩
  have hs : ‖constants K E c * v‖ = ‖c‖ * ‖v‖ := by
    rw [←algebraMap_eq,←Algebra.smul_def,norm_smul]
  have hb := norm_add_le_max (1 : Seq K E) (-((cut K E n x - constants K E c) * v))
  rw [norm_neg,← sub_eq_add_neg] at hb
  rw [sub_mul,he,sub_sub_cancel,norm_one,hs] at hb
  by_contra! h
  have hv : 0 < ‖v‖ := pos_of_mul_pos_right (zero_lt_one.trans h) (norm_nonneg _)
  refine (lt_irrefl (‖c‖ * ‖v‖)) (hb.trans_lt (max_lt h ?_))
  rw [show (1 : Seq K E) - constants K E c * v = (cut K E n x - constants K E c) * v by rw [sub_mul,he]]
  exact (norm_mul_le _ _).trans_lt (mul_lt_mul_of_pos_right hn hv)

omit [CompleteSpace K] [∀ i, CompleteSpace (E i)] in
private theorem tail_bound (x : Seq K E) (n : ℕ) :
    ‖cut K E n x‖ ≤ max ‖cut K E n x - constants K E (lim K E x)‖ ‖lim K E x‖ := by
  simpa only [sub_add_cancel,norm_constants] using
    norm_add_le_max (cut K E n x - constants K E (lim K E x)) (constants K E (lim K E x))

/-- Either all fractions on the late tail are already power bounded,
or one inverse fraction is topologically nilpotent there. -/
theorem dominant (T : Finset (Seq K E)) (g : Seq K E)
    (hT : IsOpen (Ideal.span (T : Set (Seq K E)) : Set (Seq K E))) :
    ∃ n : ℕ, (∃ v, cut K E n g * v = 1 ∧ ∀ f ∈ T, IsPowerBounded (cut K E n f * v)) ∨
    (∃ f ∈ T, ∃ y, cut K E n g = cut K E n f * y ∧ IsTopologicallyNilpotent y) := by
  by_cases h : ∀ f ∈ T, ‖lim K E f‖ ≤ ‖lim K E g‖
  · have hg : 0 < ‖lim K E g‖ := by
      by_contra! hg
      have hle : Ideal.span (T : Set (Seq K E)) ≤ RingHom.ker (lim K E) :=
        Ideal.span_le.mpr fun x hx ↦ RingHom.mem_ker.mpr
          (norm_le_zero_iff.mp ((h x hx).trans hg))
      rw [IsTateRing.eq_top_of_isOpen hT] at hle
      have hh := RingHom.mem_ker.mp (hle (show (1 : Seq K E) ∈ ⊤ from trivial))
      exact one_ne_zero ((map_one _).symm.trans hh)
    have hf : ∀ᶠ n in atTop, ∀ f ∈ T,
        ‖cut K E n f - constants K E (lim K E f)‖ < ‖lim K E g‖ :=
      (eventually_all_finset _).mpr fun f _ ↦ cut_close K E f hg
    obtain ⟨n,⟨v,hv,hb⟩,hn⟩ := ((cut_inverse K E g hg).and hf).exists
    refine ⟨n,Or.inl ⟨v,hv,fun f hft ↦ IsPowerBounded.of_norm_le_one ?_⟩⟩
    have he := (tail_bound K E f n).trans (max_le (hn f hft).le (h f hft))
    exact (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans hb)
  · push Not at h
    obtain ⟨f,hf,h⟩ := h
    have hp := (norm_nonneg _).trans_lt h
    obtain ⟨n,⟨v,hv,hb⟩,hn⟩ := ((cut_inverse K E f hp).and (cut_close K E g hp)).exists
    have he := (tail_bound K E g n).trans_lt (max_lt hn h)
    refine ⟨n,Or.inr ⟨f,hf,cut K E n g * v,by rw [mul_left_comm,hv,mul_one],?_⟩⟩
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    by_cases hz : v = 0
    · simp [hz]
    exact (norm_mul_le _ _).trans_lt ((mul_lt_mul_of_pos_right he (norm_pos_iff.mpr hz)).trans_le hb)

end ScottishTwentySeven
