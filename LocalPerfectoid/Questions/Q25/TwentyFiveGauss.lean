module
public import LocalPerfectoid.Questions.Q25.TwentyFiveAffinoid

/-!
# Testing perfectoidness at the Gauss path

The field carries only a system of isometric evaluations with dense fractions.
The argument for necessity uses just the ordinary residue field and allows a
canonical reduction with finite lifted coordinates.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive
open TauCeti TauCeti.Huber TauCeti.Perfectoid
open scoped NormedField Valued

variable {A : Type*} [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] [IsTateRing A] {f : A →+* A}
    {H : Type*} [NontriviallyNormedField H] [IsUltrametricDist H]

/-- A field of values at the stationary multiplicative norm. Only fractions
of the finite-level functions are required to be dense. -/
structure GaussPath (f : A →+* A) (H : Type*) [NontriviallyNormedField H] where
  ev : ℕ → A →+* H
  norm_ev : ∀ i x, ‖ev i x‖ = ‖x‖
  compat : ∀ i x, ev (i + 1) (f x) = ev i x
  dense : Dense {z : H | ∃ i a b, b ≠ 0 ∧ ev i a = z * ev i b}

namespace GaussPath
variable (P : GaussPath f H) (h : ∀ x, ‖f x‖ = ‖x‖)
    (hs : ∀ b : A, b ≠ 0 → ∃ d : A, ‖d * b‖ = 1)

theorem integral_norm (x : A) : x ∈ powerBoundedSubring A ↔ ‖x‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  rw [mem_powerBoundedSubring, ha.isPowerBounded_iff_norm_le_one (fun x n _ ↦ norm_pow x n)]

def atLevel (n : ℕ) : powerBoundedSubring A →+* powerBoundedSubring H :=
  ((P.ev n).comp (powerBoundedSubring A).subtype).codRestrict _ fun x ↦ by
    rw [mem_powerBoundedSubring, isPowerBounded_iff_norm_le_one, RingHom.comp_apply,
      P.norm_ev]
    exact (integral_norm _).mp x.property

theorem pull (i n : ℕ) (x : powerBoundedSubring A) :
    P.atLevel (i + n) ((Isometric.integral f h ^ n) x) = P.atLevel i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ← ih]
    exact Subtype.ext (P.compat (i + n) _)

theorem fixed {w : powerBoundedSubring A} (hw : Isometric.integral f h w = w) (i : ℕ) :
    P.atLevel i w = P.atLevel 0 w := by
  simpa only [zero_add, RingHom.coe_pow, Function.iterate_fixed hw] using P.pull h 0 i w

include hs in
/-- Normalise the denominator before passing to the ordinary residue field. -/
theorem approx (x : powerBoundedSubring H) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1) :
    ∃ n, ∃ (a b : powerBoundedSubring A), ‖(b : A)‖ = 1 ∧
      ‖(P.ev n a - (x : H) * P.ev n b)‖ < ε := by
  obtain ⟨z, ⟨n, a, b, hb, hz⟩, hx⟩ := P.dense.exists_dist_lt (x : H) he
  rw [dist_eq_norm, norm_sub_rev] at hx
  have hle : ‖z‖ ≤ 1 := by
    rw [← sub_add_cancel z (x : H)]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (hx.le.trans he') ((integral_norm _).mp x.property))
  obtain ⟨d, hd⟩ := hs b hb
  have eq : P.ev n (d * a) = z * P.ev n (d * b) := by
    rw [map_mul, map_mul, hz, mul_left_comm]
  have ha : ‖d * a‖ ≤ 1 := by
    rw [← P.norm_ev n, eq, norm_mul, P.norm_ev, hd, mul_one]
    exact hle
  refine ⟨n, ⟨_, (integral_norm _).mpr ha⟩, ⟨_, (integral_norm _).mpr hd.le⟩, hd, ?_⟩
  change ‖P.ev n (d * a) - (x : H) * P.ev n (d * b)‖ < ε
  rwa [eq, ← sub_mul, norm_mul, P.norm_ev, hd, mul_one]

/-- Reduction to the ordinary residue field of the Gauss point. -/
def res (H : Type*) [NontriviallyNormedField H] [IsUltrametricDist H] :
    powerBoundedSubring H →+* 𝓀[H] :=
  (IsLocalRing.residue 𝒪[H]).comp powerBoundedSubringEquivInteger.toRingHom

theorem res_zero (x : powerBoundedSubring H) : res H x = 0 ↔ ‖(x : H)‖ < 1 := by
  rw [res, RingHom.comp_apply, IsLocalRing.residue_eq_zero_iff, Valued.integer.mem_maximalIdeal_iff,
    AddSubgroupClass.coe_norm]
  simp

theorem res_surj : Function.Surjective (res H) :=
  IsLocalRing.residue_surjective.comp powerBoundedSubringEquivInteger.surjective

/-- Clearing the denominator gives a root in the function field. -/
theorem rational_power {D : Type*} [CommRing D] [IsDomain D]
    {p : ℕ} {a b z : D} (hb : b ≠ 0) (he : a ^ p = z * b ^ p) :
    ∃ y : FractionRing D, algebraMap D _ z = y ^ p := by
  let j := algebraMap D (FractionRing D)
  have hj := IsFractionRing.injective D (FractionRing D)
  have hb' : j b ≠ 0 := (map_ne_zero_iff j hj).mpr hb
  have he' : (j a / j b) ^ p = j z := by
    rw [div_pow, ← map_pow, ← map_pow, he, map_mul, mul_div_cancel_right₀ _ (by
      rw [map_pow]; exact pow_ne_zero _ hb')]
  exact ⟨_, he'.symm⟩

variable {D I : Type*} [CommRing D] [Fintype I] {p : ℕ} [hp : Fact p.Prime]
    {r : powerBoundedSubring A →+* D} {τ : D →+* D} {t : I → powerBoundedSubring A}
    (R : ReductionData p (Isometric.integral f h) r τ t)

omit [Fintype I] hp in
include P hs R in
/-- Ordinary residue perfection supplies rational roots after a finite pullback. -/
theorem rational_of_perfect_residue [IsDomain D]
    (hr : ∀ x, r x = 0 ↔ ‖(x : A)‖ < 1)
    (hsur : Function.Surjective (fun x : 𝓀[H] ↦ x ^ p)) :
    ∀ z, ∃ n : ℕ, ∃ y : FractionRing D, algebraMap D _ ((τ ^ n) z) = y ^ p := by
  intro z
  obtain ⟨x, rfl⟩ := R.surj z
  obtain ⟨u, hu⟩ := hsur (res H (P.atLevel 0 x))
  obtain ⟨y, rfl⟩ := res_surj u
  change res H y ^ p = _ at hu
  obtain ⟨n, a, b, hb, ha⟩ := P.approx hs y one_pos le_rfl
  have hres : res H (P.atLevel n a) = res H y * res H (P.atLevel n b) := by
    rw [← map_mul, ← sub_eq_zero, ← map_sub, res_zero]
    exact ha
  let s := Isometric.integral f h
  have hrn (m : ℕ) : r ((s ^ m) x) = (τ ^ m) (r x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ' τ]
      exact (R.compat _).trans (congrArg τ ih)
  refine ⟨n, rational_power (a := r a) (b := r b)
    (fun e ↦ (hr b).mp e |>.ne hb) ?_⟩
  have he : res H (P.atLevel n (a ^ p - (s ^ n) x * b ^ p)) = 0 := by
    have e : P.atLevel n ((s ^ n) x) = P.atLevel 0 x := by simpa using P.pull h 0 n x
    rw [map_sub, map_mul, map_pow, map_pow, e, map_sub, map_mul, map_pow, map_pow,
      hres, mul_pow, hu, sub_self]
  rw [res_zero] at he
  change ‖P.ev n _‖ < 1 at he
  rw [P.norm_ev] at he
  rw [← hrn, ← sub_eq_zero, ← map_pow, ← map_pow, ← map_mul, ← map_sub]
  exact (hr _).mpr he

include P hs R in
/-- Under normality the rational roots are already regular. -/
theorem of_perfect_residue [IsDomain D] [IsIntegrallyClosed D]
    (hr : ∀ x, r x = 0 ↔ ‖(x : A)‖ < 1)
    (hsur : Function.Surjective (fun x : 𝓀[H] ↦ x ^ p)) :
    IsPerfectoidTateRing p (Isometric.Limit f h) := by
  rw [(Isometric.presentation f h).perfectoid_iff_reduction p R, surjective_power_iff]
  intro z
  obtain ⟨n, b, hb⟩ := P.rational_of_perfect_residue h hs R hr hsur z
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.of_pow hp.out.pos (show IsIntegral D (b ^ p) by
      rw [← hb]; exact isIntegral_algebraMap))
  exact ⟨n, y, IsFractionRing.injective D (FractionRing D) (by rw [map_pow, hy]; exact hb)⟩

variable [CompleteSpace H]

include P hs in
/-- Conversely the completed Gauss field of a perfectoid tower is perfectoid.
Clear denominators by multiplying the input by the p-th power of the
denominator. This works at one fixed precision in both characteristics. -/
theorem field_of_limit (w : powerBoundedSubring A)
    (hu : IsPseudoUniformizer (w : A)) (hw : Isometric.integral f h w = w)
    (hd : w ^ p ∣ (p : powerBoundedSubring A))
    (hlim : IsPerfectoidTateRing p (Isometric.Limit f h)) : IsPerfectoidField p H := by
  have hc : Continuous (P.ev 0) := by
    refine Isometry.continuous (Isometry.of_dist_eq fun x y ↦ ?_)
    rw [dist_eq_norm, dist_eq_norm, ← map_sub, P.norm_ev]
  have hpu : IsPseudoUniformizer (P.atLevel 0 w : H) := hu.map hc
  have hdiv : (P.atLevel 0 w) ^ p ∣ (p : powerBoundedSubring H) := by
    simpa using map_dvd (P.atLevel 0) hd
  refine isPerfectoidField_iff_isPerfectoidTateRing.mpr
    (IsPerfectoidTateRing.of_surjective _ hpu hdiv fun x ↦ ?_)
  obtain ⟨h0, h1⟩ := isPseudoUniformizer_iff_norm_lt_one.mp hpu
  obtain ⟨i, a, b, hb, ha⟩ := P.approx hs x (pow_pos (norm_pos_iff.mpr h0) p)
    (pow_le_one₀ (norm_nonneg _) h1.le)
  have ha' : (P.atLevel 0 w) ^ p ∣ P.atLevel i a - x * P.atLevel i b := by
    rw [powerBoundedSubring.dvd_iff_norm_le, Subring.coe_pow, norm_pow]
    exact ha.le
  have htest := ((Isometric.presentation f h).perfectoid_iff p w hu hw hd).mp hlim
  obtain ⟨n, c, hc'⟩ := htest (a * b ^ (p - 1))
  have hc'' := map_dvd (P.atLevel (i + n)) hc'
  rw [map_pow, P.fixed h hw, map_sub, P.pull h, map_pow, map_mul, map_pow] at hc''
  have hb' : IsUnit (P.atLevel i b) :=
    powerBoundedSubring.isUnit_iff_norm_eq_one.mpr ((P.norm_ev i b).trans hb)
  have e := dvd_sub hc'' (dvd_mul_of_dvd_left ha' (P.atLevel i b ^ (p - 1)))
  rw [sub_mul, sub_sub_sub_cancel_left, mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.pos] at e
  refine ⟨P.atLevel (i + n) c * (↑hb'.unit⁻¹ : powerBoundedSubring H), ?_⟩
  have he := dvd_mul_of_dvd_left e ((↑hb'.unit⁻¹ : powerBoundedSubring H) ^ p)
  rw [sub_mul, mul_assoc, ← mul_pow, hb'.mul_val_inv, one_pow, mul_one, ← mul_pow] at he
  exact he

include P R hs in
/-- A single Gauss field detects perfectoidness of the entire tower. -/
theorem field_iff_limit [IsDomain D] [IsIntegrallyClosed D]
    (hr : ∀ x, r x = 0 ↔ ‖(x : A)‖ < 1) :
    IsPerfectoidField p H ↔ IsPerfectoidTateRing p (Isometric.Limit f h) := by
  constructor
  · intro hf
    apply P.of_perfect_residue h hs R hr
    have : CharP 𝓀[H] p := Disc.residue_char p
    have := Disc.residue_perfect (K := H) p
    exact PerfectRing.bijective_frobenius.surjective
  · obtain ⟨w, hu, hw, hd, -⟩ := R.precision (fun _ ↦ 0) fun _ ↦ map_zero r
    exact P.field_of_limit h hs w hu hw hd

end GaussPath
end ScottishTwentyFive
