module
public import LocalPerfectoid.Questions.Q20.CharacterLift
public import LocalPerfectoid.Questions.Q20.Geometric

/-! # Powers of Fourier components descend from geometric fibres -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open Polynomial Function Finset

variable {m : ℕ} [NeZero m] {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
    [Algebra A B] [Algebra B R] {a : A} {j : AdjoinRoot (X ^ m - C a) →ₐ[A] B}
    (hj : SwanMap j.toRingHom)
local notation "t" => j (AdjoinRoot.root (X ^ m - C a))

local notation "ρ" => algebraMap B R
local notation "ι" => algebraMap A B
variable (z : R) (hw : z ^ m = 1)
    (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0)
    (F : Fin m → B →+* R) (hF : ∀ i (u : A), F i (algebraMap A B u) = algebraMap B R
      (algebraMap A B u))
    (ht : ∀ i, F i (j (AdjoinRoot.root (X ^ m - C a))) =
      z ^ i.val * algebraMap B R (j (AdjoinRoot.root (X ^ m - C a))))

include hj hw hz hF ht in
lemma descend_moment [Algebra.IsIntegral A B] [IsReduced R] [Algebra.IsIntegral B R]
    (hu : IsUnit (m : R)) (hi : Injective ρ) (hiA : Injective ι) (hs : SwanSeminormal A)
    (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    (x : B) (k : ℕ) (b : B) (hb : ρ b = ∑ i, (z ^ i.val) ^ k * F i x) :
    ∃ c, b ^ m = ι c := by
  let : Algebra A R := ((ρ).comp ι).toAlgebra
  have : IsScalarTower A B R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral A R := Algebra.IsIntegral.trans B
  suffices ∃ c, algebraMap A R c = ρ (b ^ m) by
    obtain ⟨c, hc⟩ := this
    exact ⟨c, hi hc.symm⟩
  apply Descent.geometric (show Injective (algebraMap A R) from hi.comp hiA) hs hf
  intro K _ _ f g he
  have h (y : A) : f (ρ (ι y)) = g (ρ (ι y)) := DFunLike.congr_fun he y
  have h' : (f (ρ t)) ^ m = (g (ρ t)) ^ m := by
    rw [← map_pow f, ← map_pow g, ← map_pow (ρ), root_eq, h]
  rw [map_pow, hb, map_pow, map_pow, map_sum, map_sum]
  simp only [map_mul, map_pow]
  apply moment_eq (primitive_image z hw hz hu f) (primitive_image z hw hz hu g) h'
    (fun i ↦ f (F i x)) (fun i ↦ g (F i x))
  intro i l hil
  have hh : f.comp (F i) = g.comp (F l) := by
    apply unique_at_root hj
    · apply RingHom.ext
      intro y
      simp only [RingHom.comp_apply, hF, h]
    · simpa only [RingHom.comp_apply, ht, map_mul, map_pow] using hil
  exact DFunLike.congr_fun hh x

include hj hz hF ht in
lemma invert [IsReduced R] (x : B) (b : ℕ → B) (hb : ∀ k, ρ (b k) = ∑ i, (z ^ i.val) ^ k * F i x)
    (hi : Injective ρ) : ∑ k ∈ range m, b k = (m : B) * x := by
  let i₀ : Fin m := ⟨0, NeZero.pos m⟩
  have h₀ : F i₀ = ρ := by
    apply unique_at_root hj
    · exact RingHom.ext (hF i₀)
    · rw [ht, show i₀.val = 0 from rfl, pow_zero, one_mul]
  apply hi
  rw [map_sum, map_mul, map_natCast]
  simp_rw [hb]
  rw [sum_comm]
  simp_rw [← sum_mul, hz]
  rw [sum_eq_single i₀]
  · rw [show i₀.val = 0 from rfl, ite_eq_left (dvd_zero _), h₀]
  · intro i _ h
    have hn : i.val ≠ 0 := fun e ↦ h (Fin.ext e)
    rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hn) i.isLt), zero_mul]
  · exact fun h ↦ (h (mem_univ _)).elim

end ScottishTwenty.Tame
end
