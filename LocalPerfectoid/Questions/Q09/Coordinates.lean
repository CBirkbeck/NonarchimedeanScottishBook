module

public import TauCeti.Topology.Algebra.Nonarchimedean.GeometricSeries
public import TauCeti.RingTheory.Huber.OpenIdeal
public import LocalPerfectoid.Questions.Q09.BranchQuotient
public import TauCeti.RingTheory.Huber.WeightedEval.UniversalProperty
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded

/-! # Changes of variable in the restricted disc for finite étale ascent

The graph equations admit two useful changes of coordinates. Translation
and rescaling turn later fractions into separating elements. For the first
equation a fractional linear change allows a small perturbation of the
denominator, which need not be invertible before imposing that equation.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch
open Polynomial TauCeti TauCeti.Huber Topology

variable {A : Type*} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T0Space A]

abbrev c {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] : A →+* Disc A :=
    weightedC _ isWeightFamily_one_weight
abbrev t {A : Type*} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] : Disc A :=
    weightedX _ isWeightFamily_one_weight 0

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem pt : IsPowerBounded (t : Disc A) := isPowerBounded_weightedX_one_weight 0

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
theorem pc {a : A} (ha : IsPowerBounded a) : IsPowerBounded (c a) :=
  ha.map_of_isTateRing (continuous_weightedC _).continuousAt

/-- A perturbation of one by a topologically nilpotent has power-bounded inverse. -/
theorem small_unit {d : A} (hd : IsTopologicallyNilpotent d) :
    ∃ u : Aˣ, ↑u = 1 + d ∧ IsPowerBounded (↑u⁻¹ : A) := by
  let H := hd.neg.summable_pow
  have he : 1 - -d = 1 + d := sub_neg_eq_add _ _
  refine ⟨⟨1 - -d, ∑' n : ℕ, (-d) ^ n, H.one_sub_mul_tsum_pow,
    H.tsum_pow_mul_one_sub⟩, he, ?_⟩
  apply mem_powerBoundedSubring.mp
  refine (show IsClosed (powerBoundedSubring A : Set A) from
    (powerBoundedSubring A).toAddSubgroup.isClosed_of_isOpen (isOpen_powerBoundedSubring _))
      |>.mem_of_tendsto H.hasSum ?_
  exact Filter.Eventually.of_forall fun s ↦ (powerBoundedSubring A).sum_mem fun n _ ↦
    (powerBoundedSubring A).pow_mem (mem_powerBoundedSubring.mpr
      (IsPowerBounded.of_isTopologicallyNilpotent hd.neg)) _

def substDisc {x : Disc A} (hx : IsPowerBounded x) : Disc A →+* Disc A :=
  weightedEvalHom isWeightFamily_one_weight (continuous_weightedC _).continuousAt
    ((isWeightBounded_one_weight_iff_forall_isPowerBounded c (fun _ : Fin 1 ↦ x)).mpr
      fun _ ↦ hx)

variable {x y : Disc A} (hx : IsPowerBounded x) (hy : IsPowerBounded y)

theorem substDisc_cont : Continuous (substDisc hx) :=
  continuous_weightedEvalHom _ _ _

theorem substDisc_c (a : A) : substDisc hx (c a) = c a :=
  weightedEvalHom_weightedC _ _ _ _

theorem substDisc_t : substDisc hx t = x :=
  weightedEvalHom_weightedX _ _ _ _

theorem substDisc_inv (h : substDisc hx y = t) : Function.LeftInverse (substDisc hx)
    (substDisc hy) := by
  have he : (substDisc hx).comp (substDisc hy) = RingHom.id _ := by
    apply weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
      (f := (substDisc hx).comp (substDisc hy)) (g := RingHom.id _)
      ((substDisc_cont hx).comp (substDisc_cont hy)) continuous_id
    · intro a
      change substDisc hx (substDisc hy (c a)) = c a
      rw [substDisc_c, substDisc_c]
    · intro i
      rw [Subsingleton.elim i 0]
      change substDisc hx (substDisc hy t) = t
      rw [substDisc_t, h]
  exact fun z ↦ DFunLike.congr_fun he z

theorem change_of_variable (hxy : substDisc hx y = t) (hyx : substDisc hy x = t) :
    ∃ e : Disc A ≃+* Disc A, Continuous e ∧ Continuous e.symm ∧
      (∀ a, e (c a) = c a) ∧ e t = x :=
  ⟨RingEquiv.ofRingHom (substDisc hx) (substDisc hy)
    (RingHom.ext (substDisc_inv hx hy hxy)) (RingHom.ext (substDisc_inv hy hx hyx)),
    substDisc_cont hx, substDisc_cont hy, substDisc_c hx, substDisc_t hx⟩

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
/-- Transport strictness and uniformity under a continuous change of coordinates
and multiplication by a unit. -/
theorem transport (f g : Disc A) (e : Disc A ≃+* Disc A)
    (he : Continuous e) (hi : Continuous e.symm) (u : Disc A)
    (hu : IsUnit u) (hg : e f * u = g)
    (hf : IsClosedEmbedding (fun z ↦ f * z))
    (hU : IsUniform (Disc A ⧸ Ideal.span {f})) :
    IsClosedEmbedding (fun z ↦ g * z) ∧ IsUniform (Disc A ⧸ Ideal.span {g}) := by
  let E : Disc A ≃ₜ Disc A := ⟨e.toEquiv, he, hi⟩
  let M : Disc A ≃ₜ Disc A := ⟨hu.unit.mulLeft, continuous_const.mul continuous_id,
    continuous_const.mul continuous_id⟩
  constructor
  · have h := M.isClosedEmbedding.comp (E.isClosedEmbedding.comp
      (hf.comp E.symm.isClosedEmbedding))
    have eq : M ∘ E ∘ (fun z ↦ f * z) ∘ E.symm = fun z ↦ g * z := by
      funext z
      change u * e (f * e.symm z) = g * z
      rw [map_mul, RingEquiv.apply_symm_apply, ← mul_assoc, mul_comm u, hg]
    rwa [eq] at h
  let I : Ideal (Disc A) := Ideal.span {f}
  let J : Ideal (Disc A) := Ideal.span {g}
  have hIJ : J = I.map (e : Disc A →+* Disc A) := by
    unfold I J
    rw [Ideal.map_span, Set.image_singleton, ← hg, Ideal.span_singleton_mul_right_unit hu]
    rfl
  let R := Ideal.quotientEquiv I J e hIJ
  have hI := QuotientRing.isOpenQuotientMap_mk I
  have hJ := QuotientRing.isOpenQuotientMap_mk J
  refine (isUniform_iff_of_ringEquiv R ?_ ?_).mp hU
  · rw [hI.isQuotientMap.continuous_iff]
    exact hJ.continuous.comp he
  rw [hJ.isQuotientMap.continuous_iff]
  exact hI.continuous.comp hi

/-- The map on the disc taking T to T / (1 + δ T). -/
theorem mobius {δ : A} (hδ : IsTopologicallyNilpotent δ) :
    ∃ e : Disc A ≃+* Disc A, Continuous e ∧ Continuous e.symm ∧
      (∀ a, e (c a) = c a) ∧ e t * (1 + c δ * t) = t := by
  have hs : IsTopologicallyNilpotent (c δ * t) := by
    rw [mul_comm]
    exact pt.isTopologicallyNilpotent_mul (hδ.map (continuous_weightedC _))
  obtain ⟨u, hu, hu'⟩ := small_unit hs
  obtain ⟨v, hv, hv'⟩ := small_unit hs.neg
  have hx := pt.mul hu'
  have hy := pt.mul hv'
  have he : substDisc hx (t * (↑v⁻¹ : Disc A)) = t := by
    apply ((Units.isUnit v).map (substDisc hx)).mul_left_inj.mp
    rw [← map_mul, mul_assoc, Units.inv_mul, mul_one, hv, map_add, map_one, map_neg,
      map_mul, substDisc_c, substDisc_t]
    apply u.isUnit.mul_left_inj.mp
    simp only [mul_assoc, Units.inv_mul, mul_one, add_mul, neg_mul, one_mul]
    rw [hu]
    ring
  have he' : substDisc hy (t * (↑u⁻¹ : Disc A)) = t := by
    apply ((Units.isUnit u).map (substDisc hy)).mul_left_inj.mp
    rw [← map_mul, mul_assoc, Units.inv_mul, mul_one, hu, map_add, map_one,
      map_mul, substDisc_c, substDisc_t]
    apply v.isUnit.mul_left_inj.mp
    simp only [mul_assoc, Units.inv_mul, mul_one, add_mul, one_mul]
    rw [hv]
    ring
  obtain ⟨e, hc, hi, hc', ht⟩ := change_of_variable hx hy he he'
  exact ⟨e, hc, hi, hc', by rw [ht, ← hu, mul_assoc, Units.inv_mul, mul_one]⟩

/-- The affine map T ↦ a T + d, with bounded inverse. -/
theorem affine (a : Aˣ) (ha : IsPowerBounded (a : A)) (ha' : IsPowerBounded (↑a⁻¹ : A))
    {d : A} (hd : IsPowerBounded d) :
    ∃ e : Disc A ≃+* Disc A, Continuous e ∧ Continuous e.symm ∧
      (∀ b, e (c b) = c b) ∧ e t = c (a : A) * t + c d := by
  have hx := ((pc ha).mul pt).add (pc hd)
  have hy := (pc ha').mul (show IsPowerBounded (t - c d) from
    mem_powerBoundedSubring.mp ((powerBoundedSubring _).sub_mem
      (mem_powerBoundedSubring.mpr pt) (mem_powerBoundedSubring.mpr (pc hd))))
  apply change_of_variable hx hy
  · rw [map_mul, map_sub, substDisc_t, substDisc_c, substDisc_c, add_sub_cancel_right,
      ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  rw [map_add, map_mul, substDisc_t, substDisc_c, substDisc_c, ← mul_assoc, ← map_mul,
    Units.mul_inv, map_one, one_mul, sub_add_cancel]

variable [IsUniform A] {k : ℕ}

/-- The first graph equation works even if g has zeros. -/
theorem denominator_cut (g q δ b : A) (hδ : IsTopologicallyNilpotent δ)
    (hu : IsUnit (g + q * δ)) (hb : b * (g + q * δ) = q)
    (F : A[X]) (hF : ∀ i, IsPowerBounded (F.coeff i)) (hk : F.coeff k = 1)
    (he : F.eval b = 0) (hd : IsUnit (F.derivative.eval b)) :
    IsClosedEmbedding (fun z : Disc A ↦ (c g * t - c q) * z) ∧
      IsUniform (Disc A ⧸ Ideal.span {c g * t - c q}) := by
  obtain ⟨e, hc, hi, hc', ht⟩ := mobius hδ
  have hs : IsTopologicallyNilpotent (c δ * t) := by
    rw [mul_comm]
    exact pt.isTopologicallyNilpotent_mul (hδ.map (continuous_weightedC _))
  obtain ⟨h1, h2⟩ := branch_cut F hF hk b he hd
  refine transport _ _ e hc hi _ (hs.isUnit_one_add.mul (hu.map c)) ?_ h1 h2
  have eq : toDisc (X - C b) = t - c b := by simp [toDisc, t, c]
  rw [eq]
  change e (t - c b) * ((1 + c δ * t) * c (g + q * δ)) = _
  rw [map_sub, hc', ← mul_assoc, sub_mul, ht, sub_mul, mul_right_comm (c b), ← map_mul, hb,
    map_add, map_mul]
  ring

/-- After adjoining the first fraction y = q/g, the remaining graph
equations can use the same perturbed denominator and any integral shift. -/
theorem numerator_cut (g q δ y f d b : A) (hδ : IsTopologicallyNilpotent δ)
    (hu : IsUnit (g + q * δ)) (hy : g * y = q) (hp : IsPowerBounded y)
    (hshift : IsPowerBounded d) (hb : (b - d) * (g + q * δ) = f)
    (F : A[X]) (hF : ∀ i, IsPowerBounded (F.coeff i)) (hk : F.coeff k = 1)
    (he : F.eval b = 0) (hd : IsUnit (F.derivative.eval b)) :
    IsClosedEmbedding (fun z : Disc A ↦ (c g * t - c f) * z) ∧
      IsUniform (Disc A ⧸ Ideal.span {c g * t - c f}) := by
  have hs := hp.isTopologicallyNilpotent_mul hδ
  obtain ⟨v, hv, hv'⟩ := small_unit hs
  have hpb : IsPowerBounded (↑v : A) := hv.symm ▸
    isPowerBounded_one.add (IsPowerBounded.of_isTopologicallyNilpotent hs)
  have heq : (↑v⁻¹ : A) * (g + q * δ) = g := by
    rw [Units.inv_mul_eq_iff_eq_mul, hv, ← hy]
    ring
  obtain ⟨e, hc, hi, hc', ht⟩ := affine v⁻¹ hv' (by simpa using hpb) hshift
  obtain ⟨h1, h2⟩ := branch_cut F hF hk b he hd
  refine transport _ _ e hc hi _ (hu.map c) ?_ h1 h2
  have eq : toDisc (X - C b) = t - c b := by simp [toDisc, t, c]
  rw [eq, map_sub, hc', ht, ← sub_sub_eq_add_sub, ← map_sub, sub_mul,
    mul_right_comm (c (↑v⁻¹ : A)), ← map_mul, heq, ← map_mul, hb]

end ScottishNine.Branch
end
