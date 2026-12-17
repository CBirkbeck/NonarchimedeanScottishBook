module
public import LocalPerfectoid.Questions.Q25.TwentyFiveGauss
public import Mathlib.FieldTheory.PurelyInseparable.Basic

/-!
# The sharp uniform iterate bound for a normal special fibre

Use inverse images of the Frobenius subfield to bound the first occurrence
of a p-th root. This avoids any choice of coordinates or smoothness assumption.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive
open Module TauCeti TauCeti.Huber TauCeti.Perfectoid

section Fields
variable {L : Type*} [Field L] (p : ℕ) [hp : Fact p.Prime] [CharP L p]
    (σ : L →+* L)

local notation "K" => RingHom.fieldRange (frobenius L p)

/-- The elements which have become p-th powers at step n. -/
def pulled (n : ℕ) : IntermediateField K L :=
  (Subfield.comap (σ ^ n) K).toIntermediateField fun x ↦ by
    change (σ ^ n) (x : L) ∈ K
    obtain ⟨y, hy⟩ := RingHom.mem_fieldRange.mp x.property
    change y ^ p = (x : L) at hy
    exact RingHom.mem_fieldRange.mpr ⟨(σ ^ n) y, by rw [← hy, map_pow]; rfl⟩

theorem mem_pulled (x : L) (n : ℕ) :
    x ∈ pulled p σ n ↔ ∃ y : L, (σ ^ n) x = y ^ p := by
  change (σ ^ n) x ∈ K ↔ _
  rw [RingHom.mem_fieldRange]
  exact exists_congr fun y ↦ eq_comm

/-- If the imperfection degree is d, an element which ever becomes
a p-th power becomes one by step d. -/
theorem field_bound {d : ℕ} (hd : finrank K L = p ^ d) (x : L) (n : ℕ)
    (hx : ∃ y, (σ ^ n) x = y ^ p) : ∃ y, (σ ^ d) x = y ^ p := by
  have : FiniteDimensional K L := finite_of_finrank_pos (hd.symm ▸ pow_pos hp.out.pos d)
  have : IsPurelyInseparable K L := by
    rw [isPurelyInseparable_iff_pow_mem _ p]
    intro a
    exact ⟨1, ⟨a ^ p, RingHom.mem_fieldRange.mpr ⟨a, rfl⟩⟩, by rw [pow_one]; rfl⟩
  have up (m : ℕ) : pulled p σ m ≤ pulled p σ (m + 1) := by
    intro y hy
    obtain ⟨a, ha⟩ := (mem_pulled p σ y m).mp hy
    apply (mem_pulled p σ y (m + 1)).mpr
    rw [pow_succ']
    exact ⟨σ a, (congrArg σ ha).trans (map_pow _ _ _)⟩
  have stable : ∃ m ≤ d, pulled p σ m = pulled p σ (m + 1) := by
    by_contra! hn
    have ranks (j : ℕ) : ∃ r, finrank K (pulled p σ j) = p ^ r := by
      have := IsPurelyInseparable.tower_bot K (pulled p σ j) L
      exact IsPurelyInseparable.finrank_eq_pow _ _ p
    choose r hr using ranks
    have growth (j : ℕ) (hj : j ≤ d + 1) : j ≤ r j := by
      induction j with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have e : finrank K (pulled p σ j) < finrank K (pulled p σ (j + 1)) :=
          lt_of_not_ge fun h ↦ hn j (by omega) (IntermediateField.eq_of_le_of_finrank_le (up j) h)
        rw [hr, hr, Nat.pow_lt_pow_iff_right hp.out.one_lt] at e
        exact lt_of_le_of_lt (ih (by omega)) e
    have u := IntermediateField.finrank_le_of_le_right (le_top : pulled p σ (d + 1) ≤ ⊤)
    rw [hr, IntermediateField.finrank_top', hd, Nat.pow_le_pow_iff_right hp.out.one_lt] at u
    exact (Nat.not_succ_le_self d) ((growth _ le_rfl).trans u)
  obtain ⟨m, hm, e⟩ := stable
  have down (j : ℕ) (y : L) (hy : y ∈ pulled p σ j) : y ∈ pulled p σ m := by
    induction j generalizing y with
    | zero => exact (monotone_nat_of_le_succ up (Nat.zero_le m)) hy
    | succ j ih =>
      rw [e]
      rw [mem_pulled, pow_succ] at hy ⊢
      exact (mem_pulled p σ (σ y) m).mp (ih _ ((mem_pulled p σ (σ y) j).mpr hy))
  exact (mem_pulled p σ x d).mp
    ((monotone_nat_of_le_succ up hm) (down n x ((mem_pulled p σ x n).mpr hx)))

end Fields

section Domains
variable {D : Type*} [CommRing D] [IsDomain D] (p : ℕ) [hp : Fact p.Prime]
    [CharP (FractionRing D) p] (σ : D →+* D)

local notation "L" => FractionRing D
local notation "Lᵖ" => RingHom.fieldRange (frobenius (FractionRing D) p)

/-- Normality is used once, to bring the root back from the function field. -/
theorem normal_bound [IsIntegrallyClosed D] (hi : Function.Injective σ)
    {d : ℕ} (hd : finrank Lᵖ L = p ^ d) (x : D) (n : ℕ)
    (hx : ∃ y, (σ ^ n) x = y ^ p) : ∃ y, (σ ^ d) x = y ^ p := by
  let j := algebraMap D L
  let τ : L →+* L := IsFractionRing.map (j := σ) hi
  have he (m : ℕ) : (τ ^ m) (j x) = j ((σ ^ m) x) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ' τ, pow_succ' σ]
      change τ ((τ ^ m) (j x)) = j (σ _)
      rw [ih]
      simp [τ, j, IsFractionRing.map]
  obtain ⟨a, ha⟩ := hx
  obtain ⟨b, hb⟩ := field_bound p τ hd (j x) n ⟨j a, by rw [he, ha, map_pow]⟩
  rw [he] at hb
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.mp
    (IsIntegral.of_pow hp.out.pos (show IsIntegral D (b ^ p) by
      rw [← hb]; exact isIntegral_algebraMap))
  exact ⟨y, IsFractionRing.injective D L (by rw [map_pow, hy]; exact hb)⟩

/-- A bounded test for Frobenius on an actual colimit of normal domains. -/
theorem normal_criterion [IsIntegrallyClosed D] (hi : Function.Injective σ)
    {d : ℕ} (hd : finrank Lᵖ L = p ^ d) :
    Function.Surjective (fun x : Tower σ ↦ x ^ p) ↔ ∀ x, ∃ y, (σ ^ d) x = y ^ p := by
  rw [surjective_power_iff]
  constructor
  · intro h x
    obtain ⟨n, hn⟩ := h x
    exact normal_bound p σ hi hd x n hn
  · exact fun h x ↦ ⟨d, h x⟩

end Domains

section Analytic
variable {A B D I : Type*} [CommRing A] [UniformSpace A] [IsTopologicalRing A] [IsTateRing A]
    [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] [IsUniform B]
    [CommRing D] [IsDomain D] [IsIntegrallyClosed D] [Fintype I]
    {σ : powerBoundedSubring A →+* powerBoundedSubring A}
    {ι : ℕ → A →+* B} (P : Presentation σ ι)
    (p : ℕ) [Fact p.Prime] [CharP (FractionRing D) p]
    {r : powerBoundedSubring A →+* D} {τ : D →+* D} {t : I → powerBoundedSubring A}
    (R : ReductionData p σ r τ t)

include P R in
/-- A finite list of checks on the normal special fibre suffices. There
is no assumption that the reduced coordinate ring is polynomial or smooth. -/
theorem Presentation.normal_test (hi : Function.Injective τ) {d : ℕ}
    (hd : finrank (frobenius (FractionRing D) p).fieldRange (FractionRing D) = p ^ d) :
    IsPerfectoidTateRing p B ↔ ∀ i, ∃ y, (τ ^ d) (r (t i)) = y ^ p := by
  constructor
  · intro hb i
    exact ((normal_criterion p τ hi hd).mp
      ((P.perfectoid_iff_reduction p R).mp hb)) (r (t i))
  · intro h
    choose y hy using h
    choose b hb using fun i ↦ R.surj (y i)
    have he (x) (n : ℕ) : r ((σ ^ n) x) = (τ ^ n) (r x) := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ', pow_succ' τ]
        exact (R.compat _).trans (congrArg τ ih)
    let e := fun i ↦ (σ ^ d) (t i) - (b i) ^ p
    have hz (i : I) : r (e i) = 0 := by
      unfold e
      rw [map_sub, he, hy, map_pow, hb, sub_self]
    obtain ⟨w, hu, hw, hp, _, hc, S, hg, hs⟩ := R.precision e hz
    have hall := generators σ p hp hw S t hg hs d fun i ↦ ⟨b i, hc i⟩
    exact (P.perfectoid_iff p w hu hw hp).mpr fun x ↦ ⟨d, hall x⟩

end Analytic
end ScottishTwentyFive
