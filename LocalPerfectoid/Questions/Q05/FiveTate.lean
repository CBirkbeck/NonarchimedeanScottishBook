module

public import LocalPerfectoid.Shared.NineChart
public import LocalPerfectoid.Shared.NineQuestion
public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StableUniform

@[expose] public section

namespace ScottishFive
open scoped nonZeroDivisors
open TauCeti.Huber UniformSpace ScottishNine ScottishBookQuestions
noncomputable section

/-- Localise a dense integral model at p, with its p-adic Tate topology. -/
def TateModel (p : ℕ) (H : Type*) [CommRing H] := Localization.Away (p : H)

namespace TateModel

variable (p : ℕ) (H : Type*) [CommRing H]

instance : CommRing (TateModel p H) :=
  inferInstanceAs (CommRing (Localization.Away (p : H)))

instance : Algebra H (TateModel p H) :=
  inferInstanceAs (Algebra H (Localization.Away (p : H)))

instance : IsLocalization.Away (p : H) (TateModel p H) :=
  inferInstanceAs (IsLocalization.Away (p : H) (Localization.Away (p : H)))

instance : UniformSpace (TateModel p H) := awayUniformSpace (p : H) _

instance : IsTopologicalRing (TateModel p H) := isTopologicalRing_awayTopology (π := (p : H))

instance : IsUniformAddGroup (TateModel p H) := isUniformAddGroup_awayUniformSpace (π := (p : H))

open Topology in
theorem basis : (𝓝 (0 : TateModel p H)).HasBasis (fun _ : ℕ ↦ True)
    (fun n ↦ (awayNhd (p : H) (TateModel p H) n : Set (TateModel p H))) :=
  hasBasis_nhds_zero_awayTopology

instance : IsTateRing (TateModel p H) := isTateRing_of_hasBasis (basis p H)

def pair : PairOfDefinition (TateModel p H) :=
  .ofIsPseudoUniformizer (algebraMap H (TateModel p H)).range
    (isOpen_range_algebraMap_of_hasBasis (basis p H))
    (isBounded_range_algebraMap_of_hasBasis (basis p H))
    (isPseudoUniformizer_algebraMap_of_hasBasis (basis p H)) ⟨_, rfl⟩

theorem pair_ring : (pair p H).ringOfDefinition = (algebraMap H (TateModel p H)).range :=
  PairOfDefinition.ofIsPseudoUniformizer_ringOfDefinition ..

theorem pair_ideal : (pair p H).idealOfDefinition =
    Ideal.span {(p : (pair p H).ringOfDefinition)} := by
  ext x
  have hx : x ∈ (pair p H).idealOfDefinition ↔
      ∃ y ∈ (algebraMap H (TateModel p H)).range,
        algebraMap H (TateModel p H) (p : H) * y = x.val :=
    PairOfDefinition.mem_ofIsPseudoUniformizer_idealOfDefinition ..
  rw [hx, map_natCast, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, hy, he⟩
    exact ⟨⟨y, by rw [pair_ring]; exact hy⟩, Subtype.ext he.symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.val, by rw [← pair_ring]; exact y.property, rfl⟩

theorem complete_uniform_iff :
    IsStablyUniform (Completion (TateModel p H)) ↔ UniformCharts (pair p H) :=
  isStablyUniform_completion_iff.trans
    (isStablyUniform_iff_forall_isUniform_completionLocObj (pair p H))

open Topology in
theorem range_basis : (𝓝 (0 : TateModel p H)).HasBasis (fun _ : ℕ ↦ True)
    (fun n ↦ {x | ∃ y ∈ (algebraMap H (TateModel p H)).range,
      (p : TateModel p H)^n * y = x}) := by
  have h := basis p H
  convert h using 1
  ext n x
  simp [mem_awayNhd]

/-- Reduced special fibre gives an exact model for all power-bounded elements. -/
theorem power_bounded_eq (hp : (p : H) ∈ nonZeroDivisors H)
    (hsat : ∀ a : H, ∀ n : ℕ, 0 < n → (p : H) ∣ a^n → (p : H) ∣ a) :
    powerBoundedSubring (TateModel p H) = (algebraMap H (TateModel p H)).range := by
  let A := TateModel p H
  let f := algebraMap H A
  refine le_antisymm (fun x hx ↦ ?_) ?_
  · rw [mem_powerBoundedSubring, isPowerBounded_iff, bounded_iff_mul_mem _ _ (range_basis p H)] at hx
    obtain ⟨d, hd⟩ := hx
    obtain ⟨b, hb⟩ := hd (x ^ (d+1)) ⟨d+1, rfl⟩
    change f b = (p : A)^d * x ^ (d+1) at hb
    obtain ⟨k,a,ha⟩ := IsLocalization.Away.surj (p : H) x
    change x * f (p : H)^k = f a at ha
    rw [map_natCast] at ha
    induction k generalizing a with
    | zero => exact ⟨a, by simpa using ha.symm⟩
    | succ k ih =>
      have h₁ : (p : H) ∣ a^(d+1) := by
        refine ⟨b * (p : H) ^ (k*(d+1)), ?_⟩
        apply IsLocalization.injective A (Submonoid.powers_le.mpr hp)
        change f _ = f _
        rw [map_pow, ← ha, mul_pow, ← pow_mul, Nat.succ_mul, map_mul, map_mul, hb,
          map_pow, map_natCast, pow_add, pow_succ]
        ring
      obtain ⟨a', rfl⟩ := hsat a _ (Nat.succ_pos _) h₁
      apply ih a'
      have hu : IsUnit (p : A) := by
        rw [← map_natCast f]
        exact IsLocalization.Away.algebraMap_isUnit (p : H)
      apply hu.mul_right_cancel
      rw [pow_succ, ← mul_assoc, map_mul, map_natCast, mul_comm (p : A)] at ha
      exact ha
  · rw [← pair_ring]
    exact (pair p H).le_powerBoundedSubring

theorem complete_power_bounded_eq (hp : (p : H) ∈ nonZeroDivisors H)
    (hsat : ∀ a : H, ∀ n : ℕ, 0 < n → (p : H) ∣ a^n → (p : H) ∣ a) :
    powerBoundedSubring (Completion (TateModel p H)) =
      ((algebraMap H (TateModel p H)).range.map Completion.coeRingHom).topologicalClosure := by
  rw [← topologicalClosure_map_coeRingHom_powerBoundedSubring, power_bounded_eq p H hp hsat]

end TateModel
end
end ScottishFive
