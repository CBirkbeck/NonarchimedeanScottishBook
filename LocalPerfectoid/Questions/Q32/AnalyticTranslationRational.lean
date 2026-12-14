module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationSummand
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial

/-!
# Projection from rational to integral exponents

A polynomial with nonnegative rational exponents projects onto its
integral terms. This is linear over ordinary polynomials because adding
an integral exponent preserves each coset of the integral lattice.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.RationalExponents

open TauCeti.Huber TauCeti.MvPowerSeries MvPowerSeries UniformSpace Topology Filter
local notation:max "Disc" σ:max A:max =>
  MvPowerSeries.IsRestricted.subring (R := A) (fun _ : σ => 1)
local notation:max "RatPoly" σ:max A:max =>
  AddMonoidAlgebra A (σ →₀ ℚ≥0)

variable {σ A : Type*}

def inc : (σ →₀ ℕ) →+ (σ →₀ ℚ≥0) :=
  Finsupp.mapRange.addMonoidHom (Nat.castRingHom ℚ≥0).toAddMonoidHom

theorem inc_apply (m : σ →₀ ℕ) (i : σ) : inc m i = m i := rfl

theorem le_iff (m n : σ →₀ ℕ) : inc m ≤ inc n ↔ m ≤ n := by
  rw [Finsupp.le_def, Finsupp.le_def]
  simp only [inc_apply, Nat.cast_le]

theorem inc_injective : Function.Injective (inc (σ := σ)) :=
  fun a b e => le_antisymm ((le_iff a b).mp e.le) ((le_iff b a).mp e.ge)

section Algebraic

variable [CommRing A]

def inclusion : MvPolynomial σ A →+* RatPoly σ A :=
  AddMonoidAlgebra.mapDomainRingHom A inc

def projection : RatPoly σ A →+ MvPolynomial σ A where
  toFun f := AddMonoidAlgebra.ofCoeff (Finsupp.comapDomain inc f.coeff inc_injective.injOn)
  map_zero' := AddMonoidAlgebra.ext (Finsupp.ext fun _ => rfl)
  map_add' _ _ := AddMonoidAlgebra.ext (Finsupp.ext fun _ => rfl)

theorem projection_coeff (f : RatPoly σ A) (m : σ →₀ ℕ) :
    (projection f).coeff m = f.coeff (inc m) := rfl

theorem inclusion_coeff (f : MvPolynomial σ A) (m : σ →₀ ℕ) :
    (inclusion f).coeff (inc m) = f.coeff m :=
  Finsupp.mapDomain_apply_of_injective inc_injective _ _

theorem retract (f : MvPolynomial σ A) : projection (inclusion f) = f := by
  apply AddMonoidAlgebra.ext
  exact Finsupp.ext (inclusion_coeff f)

theorem projection_one : projection (1 : RatPoly σ A) = 1 := by
  simpa using retract (1 : MvPolynomial σ A)

theorem projection_linear (a : MvPolynomial σ A) (b : RatPoly σ A) :
    projection (inclusion a * b) = a * projection b := by
  induction a using MvPolynomial.induction_on' with
  | add a a' h h' => rw [map_add, add_mul, map_add, h, h', add_mul]
  | monomial m c =>
    have ht : inclusion (MvPolynomial.monomial m c) = AddMonoidAlgebra.single (inc m) c :=
      AddMonoidAlgebra.mapDomain_single (f := inc)
    rw [ht]
    apply AddMonoidAlgebra.ext
    apply Finsupp.ext
    intro n
    change (AddMonoidAlgebra.single (inc m) c * b).coeff (inc n) =
      (AddMonoidAlgebra.single m c * projection b).coeff n
    by_cases h : m ≤ n
    · obtain ⟨u,rfl⟩ := exists_add_of_le h
      rw [map_add, AddMonoidAlgebra.coeff_single_mul_add, AddMonoidAlgebra.coeff_single_mul_add]
      rfl
    · rw [AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne (m := inc m) (m' := inc n) c b (fun d hd =>
        h ((le_iff m n).mp (le_self_add.trans_eq hd))),
        AddMonoidAlgebra.coeff_single_mul_of_forall_add_ne (m := m) (m' := n) c (projection b) (fun d hd =>
          h (le_self_add.trans_eq hd))]

end Algebraic

variable [NormedCommRing A] [IsUltrametricDist A]

local notation:max "toDisc" σ:max A:max =>
  AlgHom.toRingHom (polynomialToRestricted (R := A) (fun _ : σ => (1:ℝ)))

def proj : RatPoly σ A →+ Disc σ A :=
  (toDisc σ A).toAddMonoidHom.comp projection

theorem toDisc_coeff (f : MvPolynomial σ A) (m : σ →₀ ℕ) :
    coeff m ((toDisc σ A) f).val = f.coeff m := by
  change coeff m (polynomialToRestricted (fun _ : σ => (1:ℝ)) f).val = f.coeff m
  rw [coe_polynomialToRestricted]
  rfl

theorem proj_coeff (f : RatPoly σ A) (m : σ →₀ ℕ) :
    coeff m (proj f).val = f.coeff (inc m) := toDisc_coeff (projection f) m

theorem proj_one : proj (1 : RatPoly σ A) = 1 := by
  change (toDisc σ A) (projection 1) = 1
  rw [projection_one, map_one]

theorem proj_linear (a : MvPolynomial σ A) (b : RatPoly σ A) :
    proj (inclusion a * b) = (toDisc σ A) a * proj b := by
  change (toDisc σ A) (projection _) = (toDisc σ A) a * (toDisc σ A) (projection b)
  rw [projection_linear, map_mul]

variable [UniformSpace (RatPoly σ A)] [IsUniformAddGroup (RatPoly σ A)]
    (hB : (𝓝 (0 : RatPoly σ A)).HasBasis (fun U => U ∈ 𝓝 (0:A))
      (fun U => { f | ∀ m, f.coeff m ∈ U }))

include hB in
theorem continuous_proj : Continuous (proj (σ := σ) (A := A)) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, Metric.nhds_basis_ball.tendsto_right_iff]
  intro ε hε
  refine (hB.eventually_iff).mpr ⟨Metric.ball 0 ε, Metric.ball_mem_nhds 0 hε, fun f hf => ?_⟩
  obtain ⟨m,hm⟩ := exists_norm_coeff_eq_norm (proj f)
  rw [mem_ball_zero_iff, ← hm, proj_coeff]
  exact mem_ball_zero_iff.mp (hf (inc m))

include hB in
theorem uniformContinuous_inclusion :
    letI := polynomialGaussUniformSpace (R := A) (fun _ : σ => 1)
    UniformContinuous (inclusion (A := A) (σ := σ)) := by
  let _ := polynomialGaussUniformSpace (R := A) (fun _ : σ => 1)
  have hi : IsUniformInducing (toDisc σ A) := isUniformInducing_polynomialToRestricted
  have _ := hi.isUniformAddGroup (toDisc σ A)
  apply uniformContinuous_addMonoidHom_of_continuous
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero, hB.tendsto_right_iff]
  intro U hU
  obtain ⟨ε,hε,hεU⟩ := Metric.mem_nhds_iff.mp hU
  have hm : ∀ᶠ f in 𝓝 0, (toDisc σ A) f ∈ Metric.ball 0 ε := by
    exact hi.uniformContinuous.continuous.continuousAt.preimage_mem_nhds
      (by rw [map_zero]; exact Metric.ball_mem_nhds _ hε)
  refine hm.mono fun f hf m => ?_
  by_cases h : m ∈ Set.range (inc (σ := σ))
  · obtain ⟨n,rfl⟩ := h
    rw [inclusion_coeff]
    apply hεU
    rw [mem_ball_zero_iff]
    rw [← toDisc_coeff]
    exact (norm_coeff_le_norm ((toDisc σ A) f) n).trans_lt (mem_ball_zero_iff.mp hf)
  · have hz : (inclusion f).coeff m = 0 := Finsupp.mapDomain_of_notMem_range f.coeff m h
    rw [hz]
    exact mem_of_mem_nhds hU

variable [IsTopologicalRing (RatPoly σ A)] [CompleteSpace A]

include hB in
/-- The integral-exponent Tate algebra is a continuous module direct
summand of the completed nonnegative rational-exponent algebra. -/
theorem exists_splitting :
    ∃ (e : Disc σ A →+* Completion (RatPoly σ A))
        (r : Completion (RatPoly σ A) →+ Disc σ A),
      Continuous e ∧ Continuous r ∧ r 1 = 1 ∧ ∀ a b, r (e a * b) = a * r b := by
  let _ := polynomialGaussUniformSpace (R := A) (fun _ : σ => 1)
  let i := toDisc σ A
  let u : MvPolynomial σ A →+* Completion (RatPoly σ A) :=
    Completion.coeRingHom.comp inclusion
  have hi : IsUniformInducing i := isUniformInducing_polynomialToRestricted
  have hd : DenseRange i := denseRange_polynomialToRestricted
  have hu : UniformContinuous u := Completion.uniformContinuous_coe _ |>.comp
    (uniformContinuous_inclusion hB)
  let e := IsDenseInducing.extendRingHom hi hd hu
  have he : Continuous e := IsDenseInducing.continuous_extendRingHom hi hd hu
  have hp := continuous_proj hB
  let r := proj.extension hp
  have hr : Continuous r := proj.continuous_extension hp
  refine ⟨e, r, he, hr, ?_, ?_⟩
  · rw [← Completion.coe_one]
    exact (proj.extension_coe hp 1).trans proj_one
  · intro a b
    refine hd.induction_on a (isClosed_eq (hr.comp (he.mul continuous_const))
      (continuous_id.mul continuous_const)) ?_
    intro p
    rw [show e (i p) = u p from IsDenseInducing.extendRingHom_eq hi hd hu p]
    refine Completion.induction_on b (isClosed_eq (hr.comp (continuous_const.mul continuous_id))
      (continuous_const.mul hr)) ?_
    intro q
    change r (Completion.coeRingHom (inclusion p) * Completion.coeRingHom q) = i p * r q
    rw [← map_mul]
    exact (proj.extension_coe hp _).trans ((proj_linear p q).trans
      (congrArg (fun x => i p * x) (proj.extension_coe hp q).symm))

end LocalPerfectoid.ScottishBook.RationalExponents
