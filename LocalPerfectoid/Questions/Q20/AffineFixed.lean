module
public import LocalPerfectoid.Questions.Q20.AffineData

/-! # Transitivity on the geometric points of a radical algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

namespace Radical
open Polynomial

variable {m : ℕ} [NeZero m] {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
    {a : A} (z y : R) (hw : z ^ m = 1) (hy : y ^ m = algebraMap A R a)

local notation "L" => Aff m → R
local notation "Z" => shifted (m := m) z
local notation "Y" => rotated (m := m) z y
local notation "D" => Algebra.adjoin A ({Z, Y} : Set L)

omit [NeZero m] in
private theorem pair_ext {K : Type} [CommRing K] {x₀ y₁ : R}
    (f g : Algebra.adjoin A ({x₀, y₁} : Set R) →+* K)
    (h : f.comp (algebraMap A _) = g.comp (algebraMap A _))
    (hx : f ⟨x₀, Algebra.subset_adjoin (by simp)⟩ = g ⟨x₀, Algebra.subset_adjoin (by simp)⟩)
    (hy : f ⟨y₁, Algebra.subset_adjoin (by simp)⟩ = g ⟨y₁, Algebra.subset_adjoin (by simp)⟩) :
    f = g := by
  let _ := (g.comp (algebraMap A _)).toAlgebra
  let φ : Algebra.adjoin A ({x₀, y₁} : Set R) →ₐ[A] K :=
    { f with commutes' := DFunLike.congr_fun h }
  let ψ : Algebra.adjoin A ({x₀, y₁} : Set R) →ₐ[A] K := { g with commutes' := fun _ ↦ rfl }
  have he : φ = ψ := by
    apply AlgHom.adjoin_ext
    intro x hx'
    rcases Set.mem_insert_iff.mp hx' with rfl | h'
    · exact hx
    · rcases Set.mem_singleton_iff.mp h' with rfl
      exact hy
  exact congrArg AlgHom.toRingHom he

include hw hy in
theorem invariant [IsReduced R] (hi : Injective (algebraMap A R))
    (hu : IsUnit (m : A)) (hA : SwanSeminormal A)
    (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0) :
    ∃ (_ : MulSemiringAction (Aff m) (D)), SMulCommClass (Aff m) A (D) ∧
      Algebra.IsInvariant A (D) (Aff m) := by
  obtain ⟨act, hcomm, hact⟩ := generators (A := A) z y hw
  refine ⟨act, hcomm, ?_⟩
  have hi' : Injective (algebraMap A (D)) :=
    fun _ _ h ↦ hi (congrArg (fun d : D ↦ d.val 1) h)
  have : Algebra.IsIntegral A (D) := by
    apply Algebra.IsIntegral.adjoin
    intro x hx
    rcases Set.mem_insert_iff.mp hx with rfl | hx
    · exact IsIntegral.of_pow (NeZero.pos m) (by rw [shifted_pow z hw]; exact isIntegral_one)
    · rcases Set.mem_singleton_iff.mp hx with rfl
      exact IsIntegral.of_pow (NeZero.pos m)
        (by rw [rotated_pow z y hw hy]; exact isIntegral_algebraMap)
  have : IsReduced (D) := by
    constructor
    intro x hx
    exact Subtype.ext (IsReduced.eq_zero x.val (hx.map (D).val))
  let ζ₀ : D := ⟨Z, Algebra.subset_adjoin (by simp)⟩
  let y₀ : D := ⟨Y, Algebra.subset_adjoin (by simp)⟩
  have hm : IsUnit (m : D) := by rw [← map_natCast (algebraMap A (D))]; exact hu.map _
  have hw' : (ζ₀) ^ m = 1 := Subtype.ext (shifted_pow z hw)
  have hy' : (y₀) ^ m = algebraMap A (D) a := Subtype.ext (rotated_pow z y hw hy)
  have hz' (i : ℕ) : (∑ k ∈ range m, ((ζ₀) ^ i) ^ k) = if m ∣ i then (m : D) else 0 := by
    apply (show Injective (D).val from Subtype.val_injective)
    rw [map_sum, apply_ite (D).val, map_natCast, map_zero]
    simp only [map_pow]
    exact shifted_sum z hz i
  constructor
  intro x hx
  apply Descent.geometric hi' hA hf
  intro K _ _ f g he
  have he' : (f (y₀)) ^ m = (g (y₀)) ^ m := by
    rw [← map_pow, ← map_pow, hy']
    exact DFunLike.congr_fun he a
  obtain ⟨l, hl, hl'⟩ := move (Tame.primitive_image (ζ₀) hw' hz' hm f)
    (Tame.primitive_image (ζ₀) hw' hz' hm g) he'
  let s := MulSemiringAction.toRingHom (Aff m) (D) l
  have hu' : s (ζ₀) = (ζ₀) ^ l.u.val.val := by
    apply Subtype.ext
    funext k
    exact (hact l (ζ₀) k).trans (aexp_mul z hw k.u.val l.u.val)
  have hv' : s (y₀) = (ζ₀) ^ l.v.val * (y₀) := by
    apply Subtype.ext
    funext k
    refine (hact l (y₀) k).trans ?_
    change aexp z (k.v + k.u.val * l.v) * y = (aexp z k.u.val) ^ l.v.val * (aexp z k.v * y)
    rw [aexp_add z hw, aexp_mul z hw, mul_comm (aexp z k.v), mul_assoc]
  have heq : f.comp s = g := by
    apply pair_ext
    · apply RingHom.ext
      intro t
      change f (l • algebraMap A (D) t) = _
      rw [smul_algebraMap]
      exact DFunLike.congr_fun he t
    · change f (s (ζ₀)) = g (ζ₀)
      rw [hu', map_pow, hl]
    · change f (s (y₀)) = g (y₀)
      rw [hv', map_mul, map_pow, hl']
  exact (congrArg f (hx l).symm).trans (DFunLike.congr_fun heq x)

end Radical
end ScottishTwenty.Solvable
end
