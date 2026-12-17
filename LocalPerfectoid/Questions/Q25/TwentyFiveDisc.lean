module
public import LocalPerfectoid.Questions.Q25.TwentyFiveAnalytic
public import TauCeti.Analysis.Normed.Field.Basic
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UnitBall
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial
public import TauCeti.RingTheory.Perfectoid.Field

/-!
# The integral Tate algebra and stationary polydisc presentations

We supply the lifts, reduction and generation modulo a fixed scalar for the
Gauss-normed Tate algebra. The same calculation applies to the one-variable
transition z ↦ z^p - c z arising in Problem 21.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Disc
open TauCeti.Huber TauCeti.Perfectoid TauCeti.MvPowerSeries
open _root_.MvPowerSeries
open scoped NormedField Valued

variable {I K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

abbrev Tate (I K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  IsRestricted.subring (R := K) (fun _ : I ↦ 1)

local notation "T" => Tate I K
local notation "T°" => powerBoundedSubring (Tate I K)
local notation "Tint" => IsRestricted.subring (R := 𝒪[K]) (fun _ : I ↦ 1)

def liftIntegral : Tint ≃+* T° :=
  restrictedIntegerEquiv.trans (RingEquiv.subringCongr powerBoundedSubring_eq_unitClosedBall.symm)

theorem lift_norm (x : Tint) : ‖(liftIntegral x : T)‖ = ‖x‖ := by
  change ‖(restrictedIntegerEquiv x : T)‖ = ‖x‖
  exact norm_restrictedIntegerEquiv _

def poly : MvPolynomial I 𝒪[K] →+* T° :=
  liftIntegral.toRingHom.comp (polynomialToRestricted (fun _ : I ↦ 1)).toRingHom

theorem poly_apply (g : MvPolynomial I 𝒪[K]) :
    poly g = liftIntegral (K := K) (I := I) (polynomialToRestricted (R := 𝒪[K])
    (fun _ : I ↦ 1) g) := by
  rfl

theorem lift_val (y : Tint) : (liftIntegral y : T) = (restrictedIntegerEquiv y : T) := by
  rw [liftIntegral, RingEquiv.trans_apply, RingEquiv.coe_subringCongr_apply]

def constant : 𝒪[K] →+* T° := poly.comp MvPolynomial.C

def coord (i : I) : T° := poly (MvPolynomial.X i)

theorem constant_coe (a : 𝒪[K]) :
    (constant (I := I) a : T) = algebraMap K T (a : K) := by
  classical
  rw [constant, RingHom.comp_apply, poly_apply, lift_val]
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro t
  simp only [coeff_restrictedIntegerEquiv, coe_polynomialToRestricted, MvPolynomial.coe_C,
    coe_algebraMap_isRestrictedSubring, coeff_C]
  split_ifs <;> simp

theorem coord_coe (i : I) :
    (coord (K := K) i : T) = ⟨X i, isRestricted_X _ i⟩ := by
  rw [coord, poly_apply, lift_val]
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro t
  classical
  simp only [coeff_restrictedIntegerEquiv, coe_polynomialToRestricted, MvPolynomial.coe_X, coeff_X]
  split_ifs <;> simp

def red : T° →+* MvPolynomial I 𝓀[K] :=
  restrictedReduction.comp (RingEquiv.subringCongr powerBoundedSubring_eq_unitClosedBall).toRingHom

theorem red_surj : Function.Surjective (red (I := I) (K := K)) :=
  restrictedReduction_surjective.comp (RingEquiv.surjective _)

theorem red_zero_iff (a : T°) : red a = 0 ↔ ‖(a : T)‖ < 1 :=
  restrictedReduction_eq_zero_iff

theorem red_poly (g : MvPolynomial I 𝒪[K]) :
    red (poly g) = g.map (IsLocalRing.residue 𝒪[K]) := by
    rw [poly_apply, red, RingHom.comp_apply]
    change restrictedReduction (restrictedIntegerEquiv (K := K) (σ := I)
      (polynomialToRestricted (R := 𝒪[K]) (fun _ : I ↦ 1) g)) = _
    rw [polynomialToRestricted_apply]
    exact restrictedReduction_restrictedIntegerEquiv g

theorem red_constant (a : 𝒪[K]) :
    red (constant a : T°) = MvPolynomial.C (IsLocalRing.residue 𝒪[K] a) := by
  rw [constant, RingHom.comp_apply, red_poly, MvPolynomial.map_C]

theorem red_coord (i : I) : red (coord i : T°) = MvPolynomial.X i := by
  rw [coord, red_poly, MvPolynomial.map_X]

private theorem divides_of_norm (w : 𝒪[K]) (hw : 0 < ‖(w : K)‖) (x : T°)
    (h : ‖(x : T)‖ ≤ ‖(w : K)‖) : constant w ∣ x := by
  have hu : IsUnit (constant (I := I) w : T) := by
    rw [constant_coe]
    exact (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp hw)).map _
  let b := (↑hu.unit⁻¹ : T) * (x : T)
  have he : (constant (I := I) w : T) * b = (x : T) := by
    unfold b
    rw [← mul_assoc, hu.mul_val_inv, one_mul]
  have h1 : ‖b‖ ≤ 1 := by
    rw [← he, norm_mul, constant_coe, norm_algebraMap_isRestrictedSubring] at h
    exact (mul_le_mul_iff_right₀ hw).mp (by rwa [mul_one])
  exact ⟨⟨b, powerBoundedSubring_eq_unitClosedBall.ge (Subring.mem_unitClosedBall.mpr h1)⟩,
    Subtype.ext he.symm⟩

theorem generate (w : 𝒪[K]) (hw : 0 < ‖(w : K)‖) :
    Subring.closure (Set.range (constant (I := I) (K := K)) ∪ Set.range coord ∪
      {x | constant w ∣ x}) = ⊤ := by
  let U := Subring.closure (Set.range (constant (I := I) (K := K)) ∪ Set.range coord ∪
      {x | constant w ∣ x})
  have hpoly (g : MvPolynomial I 𝒪[K]) : poly g ∈ U := by
    induction g using MvPolynomial.induction_on with
    | C a => exact Subring.subset_closure (Or.inl (Or.inl (Set.mem_range_self a)))
    | add a b ha hb => rw [map_add]; exact U.add_mem ha hb
    | mul_X a i ha =>
      rw [map_mul]
      exact U.mul_mem ha (Subring.subset_closure (Or.inl (Or.inr (Set.mem_range_self i))))
  apply top_unique
  intro x _
  obtain ⟨y, rfl⟩ := liftIntegral.surjective x
  obtain ⟨g, hg⟩ := denseRange_polynomialToRestricted.exists_dist_lt y hw
  rw [dist_eq_norm] at hg
  have h : constant w ∣ liftIntegral y - poly g := by
    refine divides_of_norm w hw _ ?_
    rw [poly_apply]
    rw [← map_sub, lift_norm]
    exact hg.le
  have hsub : liftIntegral y - poly g ∈ U := Subring.subset_closure (Or.inr h)
  simpa only [sub_add_cancel] using U.add_mem hsub (hpoly g)

variable [CompleteSpace K] [Fintype I]
variable (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidField p K]

private theorem choose_scalar (e : I → T°) (he : ∀ i, red (e i) = 0) :
    ∃ a : 𝒪[K], 0 < ‖(a : K)‖ ∧ ‖(a : K)‖ < 1 ∧ ‖(p : K)‖ ≤ ‖(a : K)‖ ^ p ∧
      ∀ i, ‖(e i : T)‖ ≤ ‖(a : K)‖ ^ p := by
  let g : Option I → ℝ := fun o ↦ o.elim ‖(p : K)‖ fun i ↦ ‖(e i : T)‖
  let m := Finset.univ.sup' Finset.univ_nonempty g
  have hm : m < 1 := by
    refine (Finset.sup'_lt_iff _).mpr ?_
    rintro (_ | i) _
    · exact IsPerfectoidField.norm_natCast_lt_one p K
    · exact (red_zero_iff _).mp (he i)
  obtain ⟨a, ha, hb, hc⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p) hm p
  have hu (o : Option I) : g o ≤ ‖a‖ ^ p :=
    (Finset.le_sup' g (Finset.mem_univ o)).trans hc.le
  exact ⟨⟨a, Valued.integer.mem_iff_norm_le_one.mpr hb.le⟩, ha, hb, hu none, fun i ↦ hu (some i)⟩

variable (σ : powerBoundedSubring (Tate I K) →+* powerBoundedSubring (Tate I K))
  (hσ : ∀ a : 𝒪[K], σ (constant (I := I) (K := K) a) = constant (I := I) (K := K) a)

/-- The polynomial map on the special fibre induced by σ. -/
def reductionMap : MvPolynomial I 𝓀[K] →ₐ[𝓀[K]] MvPolynomial I 𝓀[K] :=
  MvPolynomial.aeval (fun i : I ↦ red (K := K) (I := I) (σ (coord (K := K) i)))

omit [Fintype I] [CompleteSpace K] in
include hσ in
theorem red_compat (x : T°) : red (I := I) (K := K) (σ x) = reductionMap (K := K) (I := I) σ
    (red x) := by
  obtain ⟨a, ha, hb⟩ := NormedField.exists_norm_lt_one K
  let u : 𝒪[K] := ⟨a, Valued.integer.mem_iff_norm_le_one.mpr hb.le⟩
  have hu : red (constant u : T°) = 0 := by
    rw [red_zero_iff, constant_coe, norm_algebraMap_isRestrictedSubring]
    exact hb
  let E := ((red (K := K) (I := I)).comp σ).eqLocus
    ((reductionMap (K := K) (I := I) σ).toRingHom.comp red)
  have htop : ⊤ ≤ E := by
    rw [← generate (I := I) u ha, Subring.closure_le]
    rintro y ((⟨c, rfl⟩ | ⟨i, rfl⟩) | ⟨b, rfl⟩)
    · change red (σ (constant c)) = reductionMap (K := K) (I := I) σ (red (constant c))
      rw [hσ, red_constant]
      exact (MvPolynomial.aeval_C _ _).symm
    · change red (σ (coord i)) = reductionMap (K := K) (I := I) σ (red (coord i))
      rw [red_coord, reductionMap, MvPolynomial.aeval_X]
    · change red (σ (constant u * b)) = reductionMap (K := K) (I := I) σ (red (constant u * b))
      rw [map_mul, hσ, map_mul, hu, zero_mul, map_mul, hu, zero_mul, map_zero]
  exact htop (Subring.mem_top x)

local instance tateRing : IsTateRing T := IsTateRing.of_normedAlgebra K T

include hσ in
theorem data : ReductionData (A := T) p σ (red (K := K) (I := I))
    (reductionMap (K := K) (I := I) σ).toRingHom coord := by
  refine ⟨red_surj, red_compat σ hσ, ?_⟩
  intro e he
  obtain ⟨a, ha, hb, hc, he'⟩ := choose_scalar p e he
  have hu : IsPseudoUniformizer (constant (I := I) a : T) := by
    rw [constant_coe]
    exact (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨norm_pos_iff.mp ha, hb⟩).map
      (continuous_algebraMap K T)
  have hz : red (constant a : T°) = 0 := by
    rw [red_zero_iff, constant_coe, norm_algebraMap_isRestrictedSubring]
    exact hb
  have hpos : 0 < ‖((a ^ p : 𝒪[K]) : K)‖ := by
    rw [Subring.coe_pow, norm_pow]; exact pow_pos ha _
  have hdiv : (constant a : T°) ^ p ∣ (p : T°) := by
    rw [← map_pow]
    apply divides_of_norm _ hpos
    rw [Subring.coe_pow, norm_pow, Subring.coe_natCast, ← map_natCast (algebraMap K T),
      norm_algebraMap_isRestrictedSubring]
    exact hc
  refine ⟨constant a, hu, hσ a, hdiv, hz, ?_, Set.range constant, ?_, ?_⟩
  · intro i
    rw [← map_pow]
    apply divides_of_norm _ hpos
    rw [Subring.coe_pow, norm_pow]
    exact he' i
  · rw [← map_pow]
    exact generate _ hpos
  · rintro _ ⟨c, rfl⟩
    obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p)
      (powerBoundedSubringEquivInteger.symm c)
    refine ⟨hσ c, constant (powerBoundedSubringEquivInteger y), hdiv.trans ?_⟩
    have h := map_dvd (constant (I := I)) (map_dvd powerBoundedSubringEquivInteger hy)
    simpa only [map_natCast, map_sub, map_pow, RingEquiv.apply_symm_apply] using h

theorem residue_char : CharP 𝓀[K] p := by
  rw [CharP.charP_iff_prime_eq_zero hp.out, ← map_natCast (IsLocalRing.residue 𝒪[K]),
    IsLocalRing.residue_eq_zero_iff, Valued.integer.mem_maximalIdeal_iff, AddSubgroupClass.coe_norm,
    Subring.coe_natCast]
  exact IsPerfectoidField.norm_natCast_lt_one p K

theorem residue_perfect [CharP 𝓀[K] p] : PerfectRing 𝓀[K] p := by
  apply PerfectRing.ofSurjective
  intro x
  obtain ⟨c, rfl⟩ := IsLocalRing.residue_surjective (R := 𝒪[K]) x
  obtain ⟨a, b, hb⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p)
    (powerBoundedSubringEquivInteger.symm c)
  let u := (IsLocalRing.residue 𝒪[K]).comp powerBoundedSubringEquivInteger.toRingHom
  refine ⟨u a, ?_⟩
  change u a ^ p = _
  have h := congrArg u hb
  rw [map_sub, map_pow, map_mul, map_natCast, CharP.cast_eq_zero 𝓀[K] p, zero_mul] at h
  simpa [u] using (sub_eq_zero.mp h).symm

variable {B : Type*} [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] [IsUniform B]
    {ι : ℕ → ↥(Tate I K) →+* B} (P : Presentation (A := Tate I K) (B := B) σ ι)

omit [Fintype I] [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] [IsUniform B] in
include hσ P p in
theorem reduction_injective : Function.Injective (reductionMap (I := I) (K := K) σ) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨y, rfl⟩ := red_surj x
  rw [← red_compat σ hσ] at hx
  have h := (red_zero_iff _).mp hx
  obtain ⟨a, ha, hb, hc⟩ := NormedField.exists_lt_norm_pow_of_forall_exists_one_lt_norm_lt
    (𝕜 := K) (fun _ ↦ IsPerfectoidField.exists_one_lt_norm_lt p) h 1
  rw [pow_one] at hc
  let w : 𝒪[K] := ⟨a, Valued.integer.mem_iff_norm_le_one.mpr hb.le⟩
  have hu : IsUnit (constant (I := I) w : T) := by
    rw [constant_coe]
    exact (isUnit_iff_ne_zero.mpr (norm_pos_iff.mp ha)).map _
  have hd := map_dvd (P.level 1) (divides_of_norm w ha (σ y) hc.le)
  rw [P.fixed (hσ w), show P.level 1 (σ y) = P.level 0 y from Subtype.ext (P.transition 0 y)] at hd
  obtain ⟨b, hb'⟩ := P.reflect 0 hu hd
  have hz : red (constant w : T°) = 0 := by
    rw [red_zero_iff, constant_coe, norm_algebraMap_isRestrictedSubring]
    exact hb
  rw [hb', map_mul, hz, zero_mul]

include hσ P in
/-- The finite Jacobian test for a completed stationary tower of actual unit
polydisc algebras. The structural hypotheses are precisely the presentation
into the ambient ring B and the fact that the transition fixes coefficients. -/
theorem jacobian_iff :
    IsPerfectoidTateRing p B ↔
    ∀ a i : I, MvPolynomial.pderiv i
      (((reductionMap (I := I) (K := K) σ).toRingHom ^ Fintype.card I) (MvPolynomial.X a)) = 0 := by
  let : CharP 𝓀[K] p := residue_char p
  let : PerfectRing 𝓀[K] p := residue_perfect p
  exact P.jacobian_criterion p (data p σ hσ) (reduction_injective p σ hσ P)

include hσ P in
/-- A small linear perturbation of the p-th power map on the closed disc. -/
theorem perfectoid_of_small_linear [Unique I] (c : 𝒪[K]) (hc : ‖(c : K)‖ < 1)
    (ht : ∀ i : I, σ (coord i) = coord i ^ p - constant c * coord i) :
    IsPerfectoidTateRing p B := by
  let : CharP 𝓀[K] p := residue_char p
  have hz : red (constant c : T°) = 0 := by
    rw [red_zero_iff, constant_coe, norm_algebraMap_isRestrictedSubring]
    exact hc
  apply (jacobian_iff p σ hσ P).mpr
  intro a i
  rw [Fintype.card_unique, pow_one]
  change MvPolynomial.pderiv i (reductionMap (I := I) (K := K) σ (MvPolynomial.X a)) = 0
  rw [reductionMap, MvPolynomial.aeval_X, ht, map_sub, map_mul, hz, zero_mul, sub_zero,
    map_pow, MvPolynomial.pderiv_pow, CharP.cast_eq_zero (MvPolynomial I 𝓀[K]) p, zero_mul,
    zero_mul]

end ScottishTwentyFive.Disc
