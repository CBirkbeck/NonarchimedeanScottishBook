module

public import LocalPerfectoid.Questions.Q35.RankTransfer
public import TauCeti.RingTheory.Huber.Completion.Uniform

/-!
# Descent of the real-valued tests from a completion

Integral seminorms with a contracting unit are uniformly continuous.
Consequently their extensions to the completion are unique, remain
integral, and strict inequalities in two elements can be tested on
the original ring by density.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction
open TauCeti.Huber Topology Filter UniformSpace

namespace IntegralVal

variable {A : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {v : A → ℝ} (hv : IntegralVal v) {u : Aˣ} (hu : v u < 1)

include hv hu in
theorem small {ε : ℝ} (hε : 0 < ε) : ∀ᶠ x in 𝓝 (0:A), v x < ε := by
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε hu
  let d := u ^ n
  have h : IsOpen ((fun z : A => ↑d⁻¹ * z) ⁻¹' (powerBoundedSubring A : Set A)) :=
    (isOpen_powerBoundedSubring _).preimage (by fun_prop)
  filter_upwards [h.mem_nhds (show (0:A) ∈ _ from by
    simp only [Set.mem_preimage,mul_zero]; exact zero_mem _)] with x hx
  have he := hv.2 _ (mem_powerBoundedSubring.mp hx)
  rw [← Units.mul_inv_cancel_left d x, hv.1.mul]
  apply (mul_le_of_le_one_right (hv.1.nonneg _) he).trans_lt
  rw [show (d:A) = (u:A)^n by simp [d],RealLift.pow hv.1]
  exact hn

omit [IsTopologicalRing A] [IsTateRing A] in
include hv in
theorem dist_le (a b : A) : dist (v a) (v b) ≤ v (a-b) := by
  have ht (x y : A) : v x - v y ≤ v (x-y) := by
    apply sub_le_iff_le_add.mpr
    have h : v x ≤ max (v (x-y)) (v y) := by
      have h' : RealLift.val hv.1 x ≤ max (RealLift.val hv.1 (x-y)) (RealLift.val hv.1 y) :=
        by simpa using (RealLift.val hv.1).map_add (x-y) y
      exact h'
    exact h.trans (max_le (le_add_of_nonneg_right (hv.1.nonneg _))
      (le_add_of_nonneg_left (hv.1.nonneg _)))
  rw [Real.dist_eq, abs_sub_le_iff]
  refine ⟨ht a b, (ht b a).trans ?_⟩
  simpa only [zero_sub, neg_sub, hv.1.zero, max_eq_right (hv.1.nonneg _)]
    using hv.1.sub 0 (a-b)

include hv hu in
theorem continuous : Continuous v := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply Metric.nhds_basis_ball.tendsto_right_iff.mpr
  intro ε hε
  have hs : Tendsto (fun b => b - a) (𝓝 a) (𝓝 (0:A)) := by
    simpa using (tendsto_id (x := 𝓝 a)).sub (tendsto_const_nhds (x := a))
  filter_upwards [hs.eventually (hv.small hu hε)] with b hb
  exact (hv.dist_le b a).trans_lt hb

end IntegralVal

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] {v : A → ℝ} {u : Aˣ}

theorem IntegralVal.uniformContinuous (hv : IntegralVal v) (hu : v u < 1) :
    UniformContinuous v := by
  apply Metric.uniformity_basis_dist.tendsto_right_iff.mpr
  intro ε hε
  rw [uniformity_eq_comap_nhds_zero_swapped, eventually_comap]
  filter_upwards [hv.small hu hε] with x hx
  rintro ⟨a,b⟩ rfl
  exact (hv.dist_le a b).trans_lt hx

theorem IntegralVal.extension (hv : IntegralVal v) (hu : v u < 1) :
    IntegralVal (Completion.extension v) := by
  have hc : Continuous (Completion.extension v) := Completion.continuous_extension
  have he := Completion.extension_coe (hv.uniformContinuous hu)
  constructor
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [← Completion.coe_zero, he, hv.1.zero]
    · rw [← Completion.coe_one, he, hv.1.one]
    · intro a
      refine Completion.induction_on a (isClosed_le continuous_const hc) (fun x => ?_)
      rw [he]; exact hv.1.nonneg _
    · intro a b
      refine Completion.induction_on₂ a b (isClosed_eq (by fun_prop) (by fun_prop)) (fun x y => ?_)
      rw [← Completion.coe_mul,he,he,he,hv.1.mul]
    · intro a b
      refine Completion.induction_on₂ a b (isClosed_le (by fun_prop) (by fun_prop)) (fun x y => ?_)
      rw [← Completion.coe_sub,he,he,he]
      exact hv.1.sub _ _
  · intro x hx
    rw [← mem_powerBoundedSubring, ← topologicalClosure_map_coeRingHom_powerBoundedSubring] at hx
    refine closure_minimal ?_ (isClosed_le hc (continuous_const (y := 1))) hx
    rintro _ ⟨a,ha,rfl⟩
    exact (he a).le.trans (hv.2 _ (mem_powerBoundedSubring.mp ha))

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

theorem RankPreserving.of_completion {f : Completion A →+* B} (hf : Continuous f)
    (h : RankPreserving f (Units.map Completion.coeRingHom.toMonoidHom u)) :
    RankPreserving (f.comp Completion.coeRingHom) u := by
  let U := Units.map Completion.coeRingHom.toMonoidHom u
  constructor
  · intro v hv hp hl
    have he := Completion.extension_coe (hv.uniformContinuous hl)
    have hu : Completion.extension v U = v u := he _
    obtain ⟨w,⟨hw,hwe⟩,uniq⟩ := h.unique _ (hv.extension hl)
      (hp.trans_eq hu.symm) (hu.trans_lt hl)
    refine ⟨w,⟨hw,fun a => (hwe _).trans (he a)⟩,?_⟩
    rintro w' ⟨hw',hwe'⟩
    apply uniq _
    have hc : Continuous w' :=
      hw'.continuous (u := Units.map f.toMonoidHom U) ((hwe' _).trans_lt hl)
    have hcomp : w' ∘ f = Completion.extension v :=
      Completion.denseRange_coe.equalizer (hc.comp hf) Completion.continuous_extension
        (funext fun a => (hwe' a).trans (he a).symm)
    exact ⟨hw',congrFun hcomp⟩
  · intro w hw hp hl b ε hε
    have hc : Continuous w := hw.continuous (u := Units.map f.toMonoidHom U) hl
    obtain ⟨a,c,hac⟩ := h.approx _ hw hp hl b ε hε
    have ho : IsOpen {p : Completion A × Completion A |
        w (b * f p.2 - f p.1) < ε * w (f p.2)} :=
      isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨⟨a',c'⟩,h'⟩ :=
      (Completion.denseRange_coe.prodMap Completion.denseRange_coe).exists_mem_open ho
        ⟨(a,c),hac⟩
    exact ⟨a',c',h'⟩

end LocalPerfectoid.ScottishBook.Obstruction
