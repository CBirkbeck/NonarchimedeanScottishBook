module

public import LocalPerfectoid.Shared.SharpApproximation
import LocalPerfectoid.Questions.Q18.EighteenIntegral

/-!
# Bounded Laurent monomials over a perfectoid base

A term `ρ a * u^p` only needs to be power-bounded as a whole. Apply relative
sharp approximation with denominator `(u^p)⁻¹` in the target, so the precision
does not deteriorate when the absolute value of the period varies.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.Monomial
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step

variable {R B : Type} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p R]
    (ρ : R →+* B) (hρ : Continuous ρ)

local notation "S" => powerBoundedSubring R
local notation "T" => powerBoundedSubring B

def bounded (hρ : Continuous ρ) : S →+* T :=
  ρ.restrict (S) (T) fun _ h ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp h).map_of_isTateRing hρ.continuousAt)

include hρ in
/-- Remove the integral unit in `Good` using Frobenius on the base. -/
private theorem good_root {y : R} (hy : Good p y) (u : B) (Y : T)
    (hY : ρ y * (u : B) ^ p = Y) : ∃ z : T, (p : T) ∣ Y - z ^ p := by
  obtain ⟨v, hv, hi, r, hr, ht⟩ := hy
  let U : S := ⟨v, mem_powerBoundedSubring.mpr hv⟩
  let V : S := ⟨↑v⁻¹, mem_powerBoundedSubring.mpr hi⟩
  have huv : U * V = 1 := Subtype.ext v.val_inv
  let F := bounded ρ hρ
  have he : (ρ (r 1) * (u : B)) ^ p = ((Y * F U : T) : B) := by
    rw [mul_pow, ← map_pow, ht 0, hr, map_mul, mul_right_comm, hY]; rfl
  let w : T := ⟨ρ (r 1) * u, mem_powerBoundedSubring.mpr (IsPowerBounded.of_pow hp.out.ne_zero
    (by rw [he]; exact mem_powerBoundedSubring.mp (Y * F U).property))⟩
  have hw : w ^ p = Y * F U := Subtype.ext he
  obtain ⟨z, hz⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) V
  have hd := dvd_mul_of_dvd_right (map_dvd F hz) (Y * F U)
  rw [map_natCast, map_sub, map_pow, mul_sub, mul_assoc, ← map_mul, huv, map_one, mul_one] at hd
  exact ⟨w * F z, by rw [mul_pow, hw]; exact hd⟩

include hρ in
/-- An error estimate relative to the weight suffices even when it vanishes. -/
theorem root_of_error (π : PseudoUniformizerRoots p R) (x : T) (u : B)
    {y : R} (hy : Good p y) (hb : IsPowerBounded
      ((x.val - ρ y * u ^ p) * ρ ↑(π.isPseudoUniformizer_root_zero.isUnit.unit)⁻¹)) :
    ∃ z : T, bounded ρ hρ (π.rootPB 0) ∣ x - z ^ p := by
  let d := bounded ρ hρ (π.rootPB 0)
  let v := π.isPseudoUniformizer_root_zero.isUnit.unit
  have hdv : d.val = ρ v := congrArg ρ (π.coe_rootPB 0)
  let t : T := ⟨_, mem_powerBoundedSubring.mpr hb⟩
  have hY : ρ y * (u : B) ^ p = ((x - d * t : T) : B) := by
    change _ = x.val - d.val * ((x.val - ρ y * (u : B) ^ p) * ρ (↑v⁻¹))
    rw [hdv, mul_left_comm, ← map_mul, Units.mul_inv, map_one, mul_one, sub_sub_cancel]
  obtain ⟨z, hz⟩ := good_root p ρ hρ hy u _ hY
  have hd := map_dvd (bounded ρ hρ) (π.rootPB_pow_dvd 1)
  rw [π.rootPB_succ_pow 0, map_natCast] at hd
  refine ⟨z, ?_⟩
  rw [← sub_add_sub_cancel x (x - d * t) (z ^ p), sub_sub_cancel]
  exact dvd_add (dvd_mul_right _ _) (hd.trans hz)

include hρ in
theorem root (π : PseudoUniformizerRoots p R) (x : T) (a : R) (u : Bˣ)
    (hx : x.val = ρ a * (u : B) ^ p) : ∃ z : T, bounded ρ hρ (π.rootPB 0) ∣ x - z ^ p := by
  have h := (π.isPseudoUniformizer_root_zero.map hρ).isTopologicallyNilpotent.mul_const
    ((u : B) ^ p)
  rw [zero_mul] at h
  obtain ⟨k, hk⟩ := (h.eventually_mem ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists
  obtain ⟨y, hy, he⟩ := approximate p a π k
  have hb := he ρ hρ (u ^ p)⁻¹
    (by rw [inv_inv, Units.val_pow_eq_pow_val, ← hx]; exact mem_powerBoundedSubring.mp x.property)
    (by rw [inv_inv, Units.val_pow_eq_pow_val, map_pow]; exact mem_powerBoundedSubring.mp hk)
  rw [inv_inv, Units.val_pow_eq_pow_val, map_sub, sub_mul, ← hx] at hb
  exact root_of_error p ρ hρ π x u hy hb

include hρ in
theorem sum_root (π : PseudoUniformizerRoots p R) (x : T)
    {ι : Type} [Fintype ι] (a : ι → R) (u : ι → Bˣ)
    (hu : ∀ i, IsPowerBounded (ρ (a i) * (u i : B) ^ p))
    (hx : x.val = ∑ i, ρ (a i) * (u i : B) ^ p) :
    ∃ z : T, bounded ρ hρ (π.rootPB 0) ∣ x - z ^ p := by
  let X : ι → T := fun i ↦ ⟨_, mem_powerBoundedSubring.mpr (hu i)⟩
  choose z hz using fun i ↦ root p ρ hρ π (X i) (a i) (u i) rfl
  have he : x = ∑ i, X i := by
    apply Subtype.ext
    change _ = (T).subtype _
    rw [map_sum]
    exact hx
  have hd := map_dvd (bounded ρ hρ) (π.rootPB_pow_dvd 1)
  rw [π.rootPB_succ_pow 0, map_natCast] at hd
  refine ⟨∑ i, z i, ?_⟩
  rw [he, ← sub_sub_sub_cancel_right _ _ (∑ i, z i ^ p), ← Finset.sum_sub_distrib]
  exact dvd_sub (Finset.dvd_sum fun i _ ↦ hz i)
    (hd.trans (ScottishEighteen.sum_pow_dvd p z))

variable [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [IsUniform B]

include hρ in
omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] [IsPerfectoidTateRing p R] in
/-- It suffices to solve Frobenius on a dense subset of the unit ball. -/
theorem perfectoid_of_dense_roots (π : PseudoUniformizerRoots p R)
    (hd : Dense {x : T | ∃ z : T, bounded ρ hρ (π.rootPB 0) ∣ x - z ^ p}) :
    IsPerfectoidTateRing p B := by
  let F := bounded ρ hρ
  have hv : IsPseudoUniformizer (F (π.rootPB 1) : B) := by
    change IsPseudoUniformizer (ρ (π.rootPB 1))
    rw [π.coe_rootPB]; exact (π.isPseudoUniformizer_root _).map hρ
  have hdiv := map_dvd F (π.rootPB_pow_dvd 1)
  rw [map_natCast, map_pow] at hdiv
  apply IsPerfectoidTateRing.of_surjective (F (π.rootPB 1)) hv hdiv
  intro x
  rw [← map_pow, π.rootPB_succ_pow 0]
  let d := F (π.rootPB 0)
  have hu : IsUnit d.val := by
    change IsUnit (ρ (π.rootPB 0))
    rw [π.coe_rootPB]; exact π.isPseudoUniformizer_root_zero.isUnit.map ρ
  let l := fun y : T ↦ (x.val - y.val) * (↑hu.unit⁻¹ : B)
  have hl : Continuous l := (continuous_const.sub continuous_subtypeVal).mul continuous_const
  obtain ⟨y, ⟨z, hz⟩, ha⟩ := hd.exists_mem_open
    ((isOpen_powerBoundedSubring B).preimage hl)
    ⟨x, by change l x ∈ T; unfold l; rw [sub_self, zero_mul]; exact zero_mem _⟩
  refine ⟨z, ?_⟩
  rw [← sub_add_sub_cancel x y (z ^ p)]
  refine dvd_add ⟨⟨l y, ha⟩, Subtype.ext ?_⟩ hz
  change _ = d.val * ((x.val - y.val) * ↑hu.unit⁻¹)
  rw [mul_left_comm, hu.mul_val_inv, mul_one]; rfl

include hρ in
/-- Perfectoidness from density of sums of individually bounded monomials.
Neither the coefficients nor the units need to be power-bounded. -/
theorem perfectoid
    (hd : Dense {x : T | ∃ (n : ℕ) (a : Fin n → R) (u : Fin n → Bˣ),
      (∀ i, IsPowerBounded (ρ (a i) * (u i : B) ^ p)) ∧
      x.val = ∑ i, ρ (a i) * (u i : B) ^ p}) :
    IsPerfectoidTateRing p B := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := R)
  apply perfectoid_of_dense_roots p ρ hρ π
  apply hd.mono
  rintro y ⟨_, a, u, hu, hy⟩
  exact sum_root p ρ hρ π y a u hu hy

end ScottishForty.Monomial
end
