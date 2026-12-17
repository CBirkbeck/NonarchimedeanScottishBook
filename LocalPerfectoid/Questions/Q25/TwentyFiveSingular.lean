module
public import LocalPerfectoid.Questions.Q25.TwentyFiveNormal

/-!
# Non-normal integral special fibres

The finite test still works in the function field when the normalization
is module-finite over a Noetherian ring. The iterate needed for regular
roots may be larger. Bound that delay by the height of the purely
inseparable part of the normalization.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive
open Module TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {D : Type*} [CommRing D] [IsDomain D] (p : ℕ) [hp : Fact p.Prime]
    [CharP (FractionRing D) p]

local notation "L" => FractionRing D
local notation "Lᵖ" => RingHom.fieldRange (frobenius (FractionRing D) p)
local notation "inclD" => algebraMap D (FractionRing D)
local notation "N" => integralClosure D (FractionRing D)

/-- Elements in the normalization whose p^n-th power lies downstairs. -/
def layer (n : ℕ) : Submodule D N where
  carrier := {x | ∃ y : D, inclD y = (x : L) ^ (p ^ n)}
  zero_mem' := ⟨0, by rw [map_zero, ZeroMemClass.coe_zero, zero_pow (pow_ne_zero n hp.out.ne_zero)]⟩
  add_mem' := by
    rintro a b ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨x + y, by rw [map_add, hx, hy, Subalgebra.coe_add, add_pow_expChar_pow]⟩
  smul_mem' := by
    rintro c b ⟨y, hy⟩
    refine ⟨c ^ (p ^ n) * y, ?_⟩
    change inclD _ = (c • (b : L)) ^ (p ^ n)
    rw [Algebra.smul_def, mul_pow, map_mul, map_pow, hy]

/-- A uniform height bound in the purely inseparable closure inside L. -/
def HeightBound (e : ℕ) : Prop :=
  ∀ z : L, ∀ m : ℕ, (∃ x, inclD x = z ^ (p ^ m)) → ∃ y, inclD y = z ^ (p ^ e)

omit [IsDomain D] in
set_option linter.unusedSectionVars false in
theorem exists_height [IsNoetherian D N] : ∃ e, HeightBound (D := D) p e := by
  have up (m : ℕ) : layer (D := D) p m ≤ layer p (m + 1) := by
    rintro z ⟨x, hx⟩
    exact ⟨x ^ p, by rw [map_pow, hx, ← pow_mul, pow_succ]⟩
  let S : ℕ →o Submodule D N := ⟨layer p, monotone_nat_of_le_succ up⟩
  obtain ⟨e, he⟩ := monotone_stabilizes_iff_noetherian.mpr (by infer_instance) S
  refine ⟨e, fun z m hz ↦ ?_⟩
  have hInt : IsIntegral D z := by
    obtain ⟨x, hx⟩ := hz
    exact IsIntegral.of_pow (pow_pos hp.out.pos m)
      (show IsIntegral D (z ^ (p ^ m)) by rw [← hx]; exact isIntegral_algebraMap)
  let a : N := ⟨z, hInt⟩
  change a ∈ S e
  rcases le_total m e with hm | hm
  · exact S.monotone hm (show a ∈ S m from hz)
  · rw [he m hm]
    exact hz

omit hp [CharP (FractionRing D) p] in
/-- Regular roots appear a bounded number of steps after rational roots. -/
theorem clear_delay {e n : ℕ} (he : HeightBound (D := D) p e)
    (σ : D →+* D) (hi : Function.Injective σ)
    (hn : ∀ x : D, ∃ y : L, inclD ((σ ^ n) x) = y ^ p) :
    ∀ x, ∃ y, (σ ^ (n * (e + 1))) x = y ^ p := by
  let ρ : L →+* L := IsFractionRing.map (j := σ ^ n)
    (show Function.Injective (σ ^ n : D →+* D) by
      rw [RingHom.coe_pow]; exact hi.iterate n)
  have hρ (a : D) : ρ (inclD a) = inclD ((σ ^ n) a) := by simp [ρ, IsFractionRing.map]
  have H (z : L) : ∃ y, ρ z = y ^ p := by
    obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective D z
    obtain ⟨x, hx⟩ := hn a
    obtain ⟨y, hy⟩ := hn b
    exact ⟨x / y, by rw [map_div₀, hρ, hρ, hx, hy, div_pow]⟩
  intro x
  have iter (m : ℕ) : ∃ z : L, inclD ((σ ^ (n * m)) x) = z ^ (p ^ m) := by
    induction m with
    | zero => exact ⟨inclD x, by simp⟩
    | succ m ih =>
      obtain ⟨z, hz⟩ := ih
      obtain ⟨a, ha⟩ := H z
      refine ⟨a, ?_⟩
      rw [Nat.mul_succ, add_comm, pow_add]
      change inclD ((σ ^ n) ((σ ^ (n * m)) x)) = _
      rw [← hρ, hz, map_pow, ha, ← pow_mul, pow_succ']
  obtain ⟨z, hz⟩ := iter (e + 1)
  obtain ⟨y, hy⟩ := he z (e + 1) ⟨_, hz⟩
  exact ⟨y, IsFractionRing.injective D L (by rw [hz, map_pow, hy, ← pow_mul, pow_succ])⟩

theorem rational_bound (σ : D →+* D) (hi : Function.Injective σ)
    {d : ℕ} (hd : finrank Lᵖ L = p ^ d) (x : D) (n : ℕ)
    (hx : ∃ y : L, inclD ((σ ^ n) x) = y ^ p) :
    ∃ y : L, inclD ((σ ^ d) x) = y ^ p := by
  let ρ : L →+* L := IsFractionRing.map (j := σ) hi
  have hρ (m : ℕ) : (ρ ^ m) (inclD x) = inclD ((σ ^ m) x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ' ρ, pow_succ' σ]
      change ρ ((ρ ^ m) (inclD x)) = inclD (σ _)
      rw [ih]
      simp [ρ, IsFractionRing.map]
  rw [← hρ]
  exact field_bound p ρ hd (inclD x) n (by rw [hρ]; exact hx)

/-- A test in the function field, valid even when the reduction is singular. -/
theorem generic_test [IsNoetherian D N] (σ : D →+* D) (hi : Function.Injective σ)
    {d : ℕ} (hd : finrank Lᵖ L = p ^ d) :
    Function.Surjective (fun x : Tower σ ↦ x ^ p) ↔
      ∀ x : D, ∃ y : L, inclD ((σ ^ d) x) = y ^ p := by
  rw [surjective_power_iff]
  constructor
  · intro h x
    obtain ⟨n, y, hy⟩ := h x
    exact rational_bound p σ hi hd x n ⟨inclD y, by rw [hy, map_pow]⟩
  · intro h x
    obtain ⟨e, he⟩ := exists_height (D := D) p
    exact ⟨_, clear_delay p he σ hi h x⟩

section Analytic
open scoped NormedField Valued
open Isometric
variable {A I : Type} [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [IsUltrametricDist A] [IsTateRing A] (f : A →+* A) (h : ∀ x, ‖f x‖ = ‖x‖)
    [Fintype I] [IsNoetherian D (integralClosure D (FractionRing D))]
    {r : powerBoundedSubring A →+* D} {τ : D →+* D} {t : I → powerBoundedSubring A}
    (R : ReductionData p (integral f h) r τ t)

include R in
/-- Existence of an affinoid perfectoid limit with global density is tested by
a single iterate in the function field of the special fibre. -/
theorem Isometric.generic_affinoid (hi : Function.Injective τ)
    {d : ℕ} (hd : finrank Lᵖ L = p ^ d) :
    AffinoidLimit f p ↔ ∀ x : D, ∃ y : L, inclD ((τ ^ d) x) = y ^ p := by
  obtain ⟨w, hu, hw, hp', -⟩ := R.precision (fun _ ↦ 0) fun _ ↦ map_zero r
  rw [affinoidLimit_iff f h p w hu (congrArg Subtype.val hw) hp',
    ← (presentation f h).perfectoid_iff p w hu hw hp',
    (presentation f h).perfectoid_iff_reduction p R, generic_test p τ hi hd]

variable {H : Type*} [NontriviallyNormedField H] [IsUltrametricDist H] [CompleteSpace H]
    (P : GaussPath f H)
    (hs : ∀ b : A, b ≠ 0 → ∃ a : A, ‖a * b‖ = 1)
    (hr : ∀ x, r x = 0 ↔ ‖(x : A)‖ < 1)

include R P hs hr in
/-- One point suffices even for non-normal integral special fibres. -/
theorem GaussPath.singular (hi : Function.Injective τ)
    {d : ℕ} (hd : finrank Lᵖ L = p ^ d) :
    PerfectRing 𝓀[H] p ↔ IsPerfectoidTateRing p (Limit f h) := by
  constructor
  · intro hres
    rw [(presentation f h).perfectoid_iff_reduction p R, generic_test p τ hi hd]
    intro x
    obtain ⟨n, hn⟩ := P.rational_of_perfect_residue h hs R hr hres.bijective_frobenius.surjective x
    exact rational_bound p τ hi hd x n hn
  · intro hlim
    obtain ⟨w, hu, hw, hp', -⟩ := R.precision (fun _ ↦ 0) fun _ ↦ map_zero r
    have := P.field_of_limit h hs w hu hw hp' hlim
    have : CharP 𝓀[H] p := Disc.residue_char p
    exact Disc.residue_perfect p

include R P hs hr in
/-- A perfectoid field with only the Gauss-path density property forces
existence of a globally dense affinoid perfectoid limit, and conversely. -/
theorem GaussPath.affinoid_iff (hi : Function.Injective τ)
    {d : ℕ} (hd : finrank Lᵖ L = p ^ d) :
    IsPerfectoidField p H ↔ AffinoidLimit f p := by
  obtain ⟨w, hu, hw, hp', -⟩ := R.precision (fun _ ↦ 0) fun _ ↦ map_zero r
  rw [affinoidLimit_iff f h p w hu (congrArg Subtype.val hw) hp',
    ← (presentation f h).perfectoid_iff p w hu hw hp']
  constructor
  · intro hfield
    have : CharP 𝓀[H] p := Disc.residue_char p
    exact (GaussPath.singular p f h R P hs hr hi hd).mp (Disc.residue_perfect p)
  · exact P.field_of_limit h hs w hu hw hp'

end Analytic
end ScottishTwentyFive
