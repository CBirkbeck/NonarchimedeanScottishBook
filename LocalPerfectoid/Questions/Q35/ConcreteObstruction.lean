module

public import LocalPerfectoid.Shared.Obstruction
public import LocalPerfectoid.Shared.MixedVanishing
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.PowerSeries.TateAlgebra

/-!
# The explicit bounded product of quadratic curves

We use the shifted coordinate T = W + π. Evaluation at T = 0 is the
constant term homomorphism on the Tate algebra. The two coordinates in
the monic basis control both the adic topology and the power-bounded
elements. For residue characteristic different from two the quadratic square
identity gives the estimates without reducing a power series modulo π.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction.Disc
noncomputable section
open TauCeti.Huber TauCeti.Localization Polynomial
open scoped Pointwise

section Coefficients
variable {R : Type*} [CommRing R] (d : Disc R) (m : ℕ)

def rhs := d.w ^ (m * 2 + 1) + (d.u : R) ^ (m * 2 + 1)

def form (a b : R) := d.scalar m a + d.scalar m b * d.coord m

theorem form_add (a b c e : R) :
    d.form m a b + d.form m c e = d.form m (a+c) (b+e) := by
  simp only [form, map_add]
  ring

theorem form_neg (a b : R) : -d.form m a b = d.form m (-a) (-b) := by
  simp only [form, map_neg]
  ring

theorem form_mul (a b c e : R) :
    d.form m a b * d.form m c e = d.form m (a*c + b*e*d.rhs m) (a*e+b*c) := by
  have h : d.scalar m (d.rhs m) = d.coord m ^ 2 := by
    rw [rhs, map_add, map_pow, map_pow, d.coord_square]
  simp only [form, map_add, map_mul, h]
  ring

theorem scalar_form (r a b : R) :
    d.scalar m r * d.form m a b = d.form m (r*a) (r*b) := by
  rw [form, form, map_mul, map_mul, mul_add, mul_assoc]

theorem form_zero : d.form m 0 0 = 0 := by simp [form]

theorem form_surj (x : d.Curve m) : ∃ a b : R, x = d.form m a b := by
  induction x using AdjoinRoot.induction_on with
  | ih f =>
    induction f using Polynomial.induction_on with
    | C a => exact ⟨a, 0, by simp [form, scalar]⟩
    | add f g hf hg =>
      obtain ⟨a,b,ha⟩ := hf
      obtain ⟨c,e,hc⟩ := hg
      exact ⟨_, _, by rw [map_add, ha, hc, form_add]⟩
    | monomial n c h =>
      obtain ⟨a,b,ha⟩ := h
      have hx : AdjoinRoot.mk (d.equation m) X = d.form m 0 1 := by
        simp [form, coord]
      rw [pow_succ, ← mul_assoc, map_mul, ha, hx, form_mul]
      exact ⟨_,_,rfl⟩

theorem form_eq_zero [Nontrivial R] {a b : R}
    (h : d.form m a b = 0) : a = 0 ∧ b = 0 := by
  have z : C a + C b * X = 0 := by
    by_contra hz
    have hn : (C a + C b * X).natDegree < (d.equation m).natDegree := by
      rw [equation, natDegree_X_pow_sub_C]
      apply lt_of_le_of_lt (natDegree_add_le _ _)
      rw [max_lt_iff, natDegree_C]
      exact ⟨by decide, lt_of_le_of_lt natDegree_mul_le (by simp)⟩
    apply AdjoinRoot.mk_ne_zero_of_natDegree_lt (monic_X_pow_sub_C _ (by decide)) hz hn
    change AdjoinRoot.mk (d.equation m) _ = 0
    rw [map_add (AdjoinRoot.mk _), map_mul (AdjoinRoot.mk _)]
    exact h
  constructor
  · simpa using congrArg (fun p : R[X] ↦ p.coeff 0) z
  · simpa using congrArg (fun p : R[X] ↦ p.coeff 1) z

theorem form_inj [Nontrivial R] {a b c e : R}
    (h : d.form m a b = d.form m c e) : a = c ∧ b = e := by
  have z := sub_eq_zero.mpr h
  rw [sub_eq_add_neg, form_neg, form_add, ← sub_eq_add_neg, ← sub_eq_add_neg] at z
  exact (d.form_eq_zero m z).imp sub_eq_zero.mp sub_eq_zero.mp

theorem mem_form {a b : R} (ha : a ∈ d.R₀) (hb : b ∈ d.R₀) :
    d.form m a b ∈ d.integral m :=
  (d.integral m).add_mem (d.scalar_mem m ha)
    ((d.integral m).mul_mem (d.scalar_mem m hb) (d.coord_mem m))

theorem integral_surj {x : d.Curve m} (hx : x ∈ d.integral m) :
    ∃ a b : d.R₀, x = d.form m a b := by
  unfold integral at hx
  induction hx using Subring.closure_induction with
  | mem a ha =>
    rcases ha with rfl | ⟨b,hb,rfl⟩
    · exact ⟨0, 1, by simp [form]⟩
    · exact ⟨⟨b,hb⟩, 0, by simp [form]⟩
  | zero => exact ⟨0, 0, (d.form_zero m).symm⟩
  | one => exact ⟨1, 0, by simp [form]⟩
  | neg _ _ ha =>
    obtain ⟨a,b,rfl⟩ := ha
    exact ⟨-a,-b,d.form_neg m _ _⟩
  | add _ _ _ _ ha hb =>
    obtain ⟨a,b,rfl⟩ := ha
    obtain ⟨c,e,rfl⟩ := hb
    exact ⟨a+c,b+e,d.form_add m _ _ _ _⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨a,b,rfl⟩ := ha
    obtain ⟨c,e,rfl⟩ := hb
    let s : d.R₀ := ⟨d.rhs m, d.R₀.add_mem (d.R₀.pow_mem d.hw _) (d.R₀.pow_mem d.hu _)⟩
    exact ⟨a*c+b*e*s,a*e+b*c,d.form_mul m _ _ _ _⟩

theorem mem_form_iff [Nontrivial R] {a b : R} :
    d.form m a b ∈ d.integral m ↔ a ∈ d.R₀ ∧ b ∈ d.R₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ d.mem_form m h.1 h.2⟩
  obtain ⟨c,e,hce⟩ := d.integral_surj m h
  obtain ⟨rfl, rfl⟩ := d.form_inj m hce
  exact ⟨c.property, e.property⟩

def pair (a b : d.R₀) : d.integral m :=
  ⟨d.form m a b, d.mem_form m a.property b.property⟩

def cπ : d.R₀ := ⟨d.u, d.hu⟩

theorem surj_pair (x : d.integral m) : ∃ a b, x = d.pair m a b := by
  obtain ⟨a,b,h⟩ := d.integral_surj m x.property
  exact ⟨a, b, Subtype.ext h⟩

private theorem smod_dvd_iff {S : Type*} [CommRing S] {x y p : S} {n : ℕ} :
    x ≡ y [SMOD (Ideal.span {p} ^ n • ⊤ : Submodule S S)] ↔ p ^ n ∣ x - y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton]

theorem pair_dvd [Nontrivial R] (n : ℕ) (a b c e : d.R₀) :
    d.integralParam m ^ n ∣ d.pair m a b - d.pair m c e ↔
    d.cπ ^ n ∣ a-c ∧ d.cπ ^ n ∣ b-e := by
  have eqn (x y : d.R₀) :
      d.pair m a b - d.pair m c e = d.integralParam m ^ n * d.pair m x y ↔
      a-c = d.cπ ^ n * x ∧ b-e = d.cπ ^ n * y := by
    rw [Subtype.ext_iff]
    change d.form m a b - d.form m c e = d.scalar m d.u ^ n * d.form m x y ↔ _
    rw [sub_eq_add_neg, form_neg, form_add, ← map_pow, scalar_form, ← sub_eq_add_neg, ← sub_eq_add_neg]
    constructor
    · intro h
      exact (d.form_inj m h).imp Subtype.ext Subtype.ext
    · rintro ⟨ha,hb⟩
      exact congrArg₂ (d.form m) (congrArg d.R₀.subtype ha) (congrArg d.R₀.subtype hb)
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨x,y,rfl⟩ := d.surj_pair m z
    exact ⟨⟨x,((eqn x y).mp hz).1⟩,⟨y,((eqn x y).mp hz).2⟩⟩
  · rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩
    exact ⟨_, (eqn x y).mpr ⟨hx,hy⟩⟩

theorem complete_curve_integral [Nontrivial R]
    (h : IsAdicComplete (Ideal.span {d.cπ}) d.R₀) :
    IsAdicComplete (Ideal.span {d.integralParam m}) (d.integral m) where
  haus' x hx := by
    obtain ⟨a,b,rfl⟩ := d.surj_pair m x
    have hzero : d.pair m 0 0 = 0 := Subtype.ext (d.form_zero m)
    have hr (n : ℕ) := (d.pair_dvd m n a b 0 0).mp (by rw [hzero]; exact smod_dvd_iff.mp (hx n))
    rw [h.haus a (fun n ↦ smod_dvd_iff.mpr (hr n).1),
      h.haus b (fun n ↦ smod_dvd_iff.mpr (hr n).2), hzero]
  prec' f hf := by
    choose a b hab using fun i ↦ d.surj_pair m (f i)
    have hd {i j : ℕ} (hij : i ≤ j) := (d.pair_dvd m i (a i) (b i) (a j) (b j)).mp (by
      rw [← hab, ← hab]; exact smod_dvd_iff.mp (hf hij))
    obtain ⟨A,hA⟩ := h.prec (f := a) (fun hij ↦ smod_dvd_iff.mpr (hd hij).1)
    obtain ⟨B,hB⟩ := h.prec (f := b) (fun hij ↦ smod_dvd_iff.mpr (hd hij).2)
    refine ⟨d.pair m A B, fun i ↦ smod_dvd_iff.mpr ?_⟩
    rw [hab, pair_dvd]
    exact ⟨smod_dvd_iff.mp (hA i), smod_dvd_iff.mp (hB i)⟩

end Coefficients

section Estimates
variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormMulClass R] [NormOneClass R]
    (d : Disc R) (m : ℕ)

/-- The hypotheses on the Gauss norm used for the integral model. -/
structure UnitCoefficients : Prop where
  mem : ∀ a : R, a ∈ d.R₀ ↔ ‖a‖ ≤ 1
  param : ‖(d.u : R)‖ < 1
  unit : ∀ i, ‖d.rhs i‖ = 1
  two : ‖(2 : R)‖ = 1

omit [NormOneClass R] in
theorem norm_pair_square (h : d.UnitCoefficients) (a b : R) :
    max ‖a‖ ‖b‖ ^ 2 ≤ max ‖a*a + b*b*d.rhs m‖ ‖a*b+b*a‖ := by
  by_cases he : ‖a‖ = ‖b‖
  · apply le_max_of_le_right
    rw [mul_comm b, ← two_mul, norm_mul, h.two, norm_mul, he, max_self, one_mul, sq]
  · apply le_max_of_le_left
    have hn : ‖a*a‖ ≠ ‖b*b*d.rhs m‖ := by
      rw [norm_mul, norm_mul (b*b), norm_mul b, h.unit, mul_one, ← sq, ← sq]
      exact fun hab ↦ he (le_antisymm
        (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hab.le)
        (le_of_pow_le_pow_left₀ (by decide) (norm_nonneg _) hab.ge))
    rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hn, norm_mul, norm_mul (b*b),
      norm_mul, h.unit, mul_one, ← sq, ← sq]
    rcases le_total ‖a‖ ‖b‖ with hl|hl
    · rw [max_eq_right hl]; exact le_max_right _ _
    · rw [max_eq_left hl]; exact le_max_left _ _

omit [NormOneClass R] in
theorem norm_pair_pow (h : d.UnitCoefficients) (a b : R) (n : ℕ) :
    ∃ c e, (d.form m a b) ^ (2 ^ n : ℕ) = d.form m c e ∧
      max ‖a‖ ‖b‖ ^ (2 ^ n : ℕ) ≤ max ‖c‖ ‖e‖ := by
  induction n with
  | zero => exact ⟨a,b,by simp⟩
  | succ n ih =>
    obtain ⟨c,e,hf,hl⟩ := ih
    rw [pow_succ, pow_mul, pow_mul, hf, sq, form_mul]
    exact ⟨_, _, rfl, (pow_le_pow_left₀ (by positivity) hl 2).trans (d.norm_pair_square m h c e)⟩

omit [IsUltrametricDist R] [NormMulClass R] [NormOneClass R] in
theorem norm_param_pos (h : d.UnitCoefficients) : 0 < ‖(d.u : R)‖ := by
  rcases subsingleton_or_nontrivial R with h0|h0
  · have hz : (2 : R) = 0 := Subsingleton.elim _ _
    have he := h.two
    rw [hz, norm_zero] at he
    exact False.elim (zero_ne_one he)
  · exact norm_pos_iff.mpr d.u.ne_zero

variable [Nontrivial R]

theorem mem_of_form_pow (h : d.UnitCoefficients) (a b : R)
    (hpow : ∃ N : ℕ, ∀ k : ℕ, d.scalar m d.u ^ N * (d.form m a b) ^ k ∈ d.integral m) :
    d.form m a b ∈ d.integral m := by
  obtain ⟨N,hN⟩ := hpow
  rw [mem_form_iff, h.mem, h.mem, ← max_le_iff]
  by_contra! hgt
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (‖(d.u : R)‖ ^ N)⁻¹ hgt
  obtain ⟨c,e,he,hl⟩ := d.norm_pair_pow m h a b n
  have hp := d.norm_param_pos h
  have hc := hN (2 ^ n)
  rw [he, ← map_pow, scalar_form, mem_form_iff, h.mem, h.mem, norm_mul, norm_mul, norm_pow,
    ← max_le_iff, ← mul_max_of_nonneg _ _ (pow_nonneg hp.le N)] at hc
  apply (not_lt_of_ge hc)
  rw [← inv_lt_iff_one_lt_mul₀' (pow_pos hp N)]
  exact hn.trans_le ((pow_le_pow_right₀ hgt.le (Nat.lt_pow_self (by decide : 1 < 2)).le).trans hl)

omit [NormOneClass R] in
theorem integral_square_test (h : d.UnitCoefficients) (x : d.integral m)
    (hx : d.integralParam m ^ 2 ∣ x ^ 2) : d.integralParam m ∣ x := by
  obtain ⟨a,b,hab⟩ := d.form_surj m (d.scalar m (↑d.u⁻¹ : R) * (x : d.Curve m))
  have hz : (d.form m a b) ^ 2 ∈ d.integral m := by
    obtain ⟨y,hy⟩ := hx
    have hx' : (x : d.Curve m) ^ 2 = d.scalar m d.u ^ 2 * (y : d.Curve m) :=
      congrArg (d.integral m).subtype hy
    rw [← hab, mul_pow, hx', ← mul_assoc, ← mul_pow, ← map_mul, Units.inv_mul, map_one,
      one_pow, one_mul]
    exact y.property
  rw [sq, form_mul, mem_form_iff, h.mem, h.mem, ← max_le_iff] at hz
  have hm : d.form m a b ∈ d.integral m := by
    rw [mem_form_iff, h.mem, h.mem, ← max_le_iff]
    apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) zero_le_one
    rw [one_pow]
    exact (d.norm_pair_square m h a b).trans hz
  refine ⟨⟨_,hm⟩, Subtype.ext ?_⟩
  change (x : d.Curve m) = d.scalar m d.u * d.form m a b
  rw [← hab, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]


theorem complete_lattice [CompleteSpace R] (h : d.UnitCoefficients) :
    IsAdicComplete (Ideal.span {d.integralParam m}) (d.integral m) := by
  refine d.complete_curve_integral m ?_
  have hu := IsPseudoUniformizer.of_norm_lt_one d.u.isUnit h.param
  have hpm : IsPowMul (fun x : R ↦ ‖x‖) := fun a {_} _ ↦ norm_pow a _
  have := IsTateRing.of_isUnit_norm_lt_one d.u.isUnit h.param
  have := IsUniform.of_isPowMul hu hpm
  have heq : d.R₀ = powerBoundedSubring R := by
    ext x
    rw [h.mem, mem_powerBoundedSubring, hu.isPowerBounded_iff_norm_le_one hpm]
  suffices hh : ∀ S : Subring R, S = powerBoundedSubring R →
      ∀ p : S, IsPseudoUniformizer (p : R) → IsAdicComplete (Ideal.span {p}) S from
    hh d.R₀ heq d.cπ hu
  rintro S rfl
  exact IsUniform.isAdicComplete_span_singleton

omit [IsUltrametricDist R] in
theorem curve_localization (h : d.UnitCoefficients) :
    IsLocalization.Away (d.integralParam m) (d.Curve m) := by
  apply IsLocalization.Away.mk (d.integralParam m) (d.u.isUnit.map (d.scalar m))
  · intro x
    obtain ⟨a,b,rfl⟩ := d.form_surj m x
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one
      (by positivity : 0 < (max (max ‖a‖ ‖b‖) 1)⁻¹) h.param
    have hle : ‖(d.u : R)‖ ^ N * max (max ‖a‖ ‖b‖) 1 ≤ 1 :=
      ((mul_lt_mul_of_pos_right hN (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))).le
    have hi : d.scalar m d.u ^ N * d.form m a b ∈ d.integral m := by
      rw [← map_pow, scalar_form, mem_form_iff, h.mem, h.mem, norm_mul, norm_mul, norm_pow,
        ← max_le_iff, ← mul_max_of_nonneg _ _ (pow_nonneg (norm_nonneg _) _)]
      exact (mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)).trans hle
    exact ⟨N, ⟨_,hi⟩, mul_comm _ _⟩
  · intro a b hab
    have h' : a = b := Subtype.ext hab
    exact ⟨0, by rw [h']⟩

omit [IsUltrametricDist R] [NormMulClass R] [NormOneClass R] [Nontrivial R] in
theorem curve_regular : d.integralParam m ∈ nonZeroDivisors (d.integral m) := by
  refine mem_nonZeroDivisors_iff_right.mpr fun x hx ↦ Subtype.ext ?_
  have he : (x : d.Curve m) * d.scalar m d.u = 0 := congrArg (d.integral m).subtype hx
  exact (d.u.isUnit.map (d.scalar m)).mul_right_cancel (he.trans (zero_mul _).symm)

open Topology in
theorem curve_powerBounded [TopologicalSpace (d.Curve m)]
    [IsTopologicalRing (d.Curve m)] [IsLocalization.Away (d.integralParam m) (d.Curve m)]
    (h : d.UnitCoefficients)
    (hb : (𝓝 (0 : d.Curve m)).HasBasis (fun _ : ℕ ↦ True)
      (fun n ↦ (awayNhd (d.integralParam m) (d.Curve m) n : Set _))) :
    letI := isTateRing_of_hasBasis hb
    d.integral m = powerBoundedSubring (d.Curve m) := by
  have := isTateRing_of_hasBasis hb
  have hu : IsTopologicallyNilpotent (d.scalar m d.u) :=
    (isPseudoUniformizer_algebraMap_of_hasBasis hb).isTopologicallyNilpotent
  ext x
  rw [mem_powerBoundedSubring]
  refine ⟨fun hx ↦ (isBounded_subring_of_hasBasis hb).isPowerBounded_of_mem hx, fun hx ↦ ?_⟩
  obtain ⟨a,b,rfl⟩ := d.form_surj m x
  obtain ⟨N,hN⟩ := (isPowerBounded_iff.mp hx).exists_pow_mul_subset hu
    ((isOpen_subring_of_hasBasis hb).mem_nhds (d.integral m).zero_mem)
  exact d.mem_of_form_pow m h a b ⟨N, fun k ↦ hN (Set.mul_mem_mul (Set.mem_singleton _) ⟨k,rfl⟩)⟩

theorem normed_product [CompleteSpace R] (h : d.UnitCoefficients) :
    T2Space d.boundedProduct ∧ CompleteSpace d.boundedProduct ∧ IsUniform d.boundedProduct := by
  obtain ⟨ht,hc⟩ := d.complete_product fun i ↦ d.complete_lattice i h
  exact ⟨ht,hc,d.uniform_product fun i ↦ d.integral_square_test i h⟩

end Estimates

section Curves
variable {R : Type} [NormedCommRing R] [IsUltrametricDist R] [NormMulClass R]
    [NormOneClass R] [Nontrivial R] [CompleteSpace R] (d : Disc R)

/-- The exact analytic claims for the curve algebras with their integral
models and for the bounded product. The last clause states a property of
*all* maps into stably uniform Tate rings. At least one of the projections
fails to extend to the target. -/
def AnalyticObstruction : Prop :=
  ∃ (_ : ∀ i, UniformSpace (d.Curve i))
    (_ : ∀ i, IsUniformAddGroup (d.Curve i))
    (_ : ∀ i, IsTopologicalRing (d.Curve i))
    (_ : ∀ i, IsTateRing (d.Curve i)),
    (∀ i, T2Space (d.Curve i) ∧ CompleteSpace (d.Curve i) ∧ IsUniform (d.Curve i) ∧
      d.integral i = powerBoundedSubring (d.Curve i) ∧ Continuous (d.proj i)) ∧
    T2Space d.boundedProduct ∧ CompleteSpace d.boundedProduct ∧
    IsUniform d.boundedProduct ∧ ¬ IsStablyUniform d.boundedProduct ∧
    ∀ (B : Type) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
      [IsStablyUniform B] (f : d.boundedProduct →+* B), Continuous f →
      ∃ i, ¬ ∃ β : B →+* d.Curve i, Continuous β ∧ β.comp f = d.proj i

theorem analytic_obstruction (h : d.UnitCoefficients)
    {K : Type} [CommRing K] (O : Subring K) (π : Kˣ) (hπ : (↑π⁻¹ : K) ∉ O)
    (ev : R →+* K) (hev : ∀ a ∈ d.R₀, ev a ∈ O)
    (hevπ : ev d.u = π) (hw : ev d.w = -ev d.u) :
    d.AnalyticObstruction := by
  let : ∀ i, IsLocalization.Away (d.integralParam i) (d.Curve i) :=
    fun i ↦ d.curve_localization i h
  let : ∀ i, UniformSpace (d.Curve i) := fun i ↦ awayUniformSpace (d.integralParam i) _
  have : ∀ i, IsUniformAddGroup (d.Curve i) :=
    fun i ↦ isUniformAddGroup_awayUniformSpace (π := d.integralParam i)
  have : ∀ i, IsTopologicalRing (d.Curve i) :=
    fun i ↦ isTopologicalRing_awayTopology (π := d.integralParam i)
  have hb (i : ℕ) := hasBasis_nhds_zero_awayTopology (π := d.integralParam i) (A := d.Curve i)
  have : ∀ i, IsTateRing (d.Curve i) := fun i ↦ isTateRing_of_hasBasis (hb i)
  have : ∀ i, IsUniform (d.Curve i) :=
    fun i ↦ isUniform_of_dvd_of_pow_dvd_pow (hb i) (p := 2) (by decide)
      (d.curve_regular i) (d.integral_square_test i h)
  have hI (i : ℕ) : d.integral i = powerBoundedSubring (d.Curve i) :=
    d.curve_powerBounded i h (hb i)
  have hu (i : ℕ) : IsTopologicallyNilpotent (d.scalar i d.u) :=
    (isPseudoUniformizer_algebraMap_of_hasBasis (hb i)).isTopologicallyNilpotent
  obtain ⟨ht,hc,hu'⟩ := d.normed_product h
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, ht,hc,hu',
    d.not_stablyUniform hI hu O π hπ ev hev hevπ hw, ?_⟩
  · intro i
    have := d.complete_lattice i h
    exact ⟨t2Space_of_hasBasis (hb i) (d.curve_regular i),
      completeSpace_of_hasBasis (hb i) (d.curve_regular i), inferInstance, hI i,
      d.continuous_proj hI hu i⟩
  · intro B _ _ _ _ hB f hf
    by_contra! hh
    apply d.not_stablyUniform_of_continuous_lifts hI O π hπ ev hev hevπ hw f hf _ hB
    exact hh

end Curves

section TateDisc
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

abbrev UnitDisc (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  PowerSeries.IsRestricted.subring (R := K) 1

def constant : K →+* UnitDisc K :=
  (PowerSeries.C : K →+* PowerSeries K).codRestrict _
    (fun a ↦ PowerSeries.isRestricted_C 1 a)

def origin : UnitDisc K →+* K := PowerSeries.constantCoeff.comp (UnitDisc K).subtype

def variableT : UnitDisc K := ⟨PowerSeries.X, by rw [PowerSeries.X_eq]; exact PowerSeries.isRestricted_monomial 1 1 (1 : K)⟩

@[simp] theorem constant_norm (a : K) : ‖constant a‖ = ‖a‖ :=
  TauCeti.PowerSeries.norm_C (c := 1) a

@[simp] theorem variableT_norm : ‖variableT (K := K)‖ = 1 :=
  TauCeti.PowerSeries.norm_X (R := K) (c := 1)

@[simp] theorem origin_constant (a : K) : origin (constant a) = a :=
  PowerSeries.constantCoeff_C _

@[simp] theorem origin_variableT : origin (variableT (K := K)) = 0 :=
  PowerSeries.constantCoeff_X

theorem origin_norm (a : UnitDisc K) : ‖origin a‖ ≤ ‖a‖ := by
  have hh := TauCeti.PowerSeries.norm_coeff_mul_pow_le a 0
  rw [pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff] at hh
  exact hh

variable (π : Kˣ) (hπ : ‖(π : K)‖ < 1)

include hπ in
theorem parameter_tate : IsTateRing (UnitDisc K) :=
  IsTateRing.of_isUnit_norm_lt_one (π.isUnit.map constant) (by rwa [constant_norm])

include hπ in
theorem pb_iff (a : UnitDisc K) : IsPowerBounded a ↔ ‖a‖ ≤ 1 :=
  (IsPseudoUniformizer.of_norm_lt_one (π.isUnit.map constant)
    (by rwa [constant_norm])).isPowerBounded_iff_norm_le_one (fun x {_} _ ↦ norm_pow x _)

def oddDisc : Disc (UnitDisc K) := by
  have := parameter_tate π hπ
  refine ⟨powerBoundedSubring _, variableT - constant (π : K),
    Units.map constant.toMonoidHom π, ?_, ?_⟩
  · rw [mem_powerBoundedSubring, pb_iff π hπ]
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    simpa using hπ.le
  · rw [mem_powerBoundedSubring, pb_iff π hπ]
    exact (constant_norm _).trans_le hπ.le

theorem oddDisc_unit (h2 : ‖(2 : K)‖ = 1) : (oddDisc π hπ).UnitCoefficients := by
  have := parameter_tate π hπ
  have hu : ‖((oddDisc π hπ).u : UnitDisc K)‖ < 1 := (constant_norm _).trans_lt hπ
  have hw : ‖(oddDisc π hπ).w‖ = 1 := by
    change ‖variableT - constant (π : K)‖ = 1
    rw [sub_eq_add_neg, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_neg, constant_norm, variableT_norm]; exact hπ.ne'),
      norm_neg, constant_norm, variableT_norm, max_eq_left hπ.le]
  refine ⟨fun a ↦ mem_powerBoundedSubring.trans (pb_iff π hπ _),hu,fun i ↦ ?_, ?_⟩
  · have hl : ‖((oddDisc π hπ).u : UnitDisc K) ^ (i*2+1)‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hu (by omega)
    rw [rhs, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm
      (by rw [norm_pow, hw, one_pow]; exact hl.ne'), norm_pow, hw, one_pow, max_eq_left hl.le]
  · simpa only [map_ofNat] using (constant_norm (2 : K)).trans h2

end TateDisc

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem obstruction_over (π : Kˣ) (hπ : ‖(π : K)‖ < 1) (h2 : ‖(2 : K)‖ = 1) :
    (oddDisc π hπ).AnalyticObstruction := by
  refine analytic_obstruction _ (oddDisc_unit π hπ h2) (powerBoundedSubring K) π ?_ origin ?_ ?_ ?_
  · have hn : ‖(↑π⁻¹ : K)‖ * ‖(π : K)‖ = 1 := by rw [← norm_mul, Units.inv_mul, norm_one]
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, not_le]
    apply lt_of_mul_lt_mul_right _ (norm_nonneg (π : K))
    rwa [one_mul, hn]
  · intro a ha
    have := parameter_tate π hπ
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one]
    apply (origin_norm a).trans
    exact (pb_iff π hπ a).mp (mem_powerBoundedSubring.mp ha)
  · exact origin_constant _
  · change origin (variableT - constant (π : K)) = -origin (constant (π : K))
    rw [map_sub, origin_variableT, zero_sub]

/-- The bounded product over the 3-adic complex numbers, with π = 3. -/
def complexCurves : Disc (UnitDisc ℂ_[3]) :=
  oddDisc (Units.mk0 3 (by norm_num)) (by
    simpa using LocalPerfectoid.ScottishBook.norm_p_Complex_lt_one 3)

/-- An unconditional obstruction to extending the continuous projections
of the explicit complete uniform Tate ring over the 3-adic complex numbers. -/
theorem complexCurves_obstruction : complexCurves.AnalyticObstruction := by
  apply obstruction_over
  have h : ‖((2 : ℕ) : ℂ_[3])‖ = 1 := by
    rw [← PadicComplex.coe_natCast, PadicComplex.norm_extends,
      ← map_natCast (algebraMap ℚ_[3] (PadicAlgCl 3)), PadicAlgCl.norm_extends]
    exact Padic.norm_natCast_eq_one_iff.mpr (by decide)
  simpa using h

end
end LocalPerfectoid.ScottishBook.Obstruction.Disc
