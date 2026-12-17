module
public import LocalPerfectoid.Questions.Q20.PurityTensor
public import LocalPerfectoid.Questions.Q20.LaurentPush

/-! # Denominators for the second map from a scalar extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open TauCeti Function TensorProduct Shell.OpenTensor
open scoped nonZeroDivisors

variable {R T C : Type} [CommRing R] [CommRing T] [CommRing C] [Algebra R T] [Algebra R C]
  {A S B : Type} [CommRing A] [CommRing S] [CommRing B] [Algebra A S] [Algebra A B]
  [Algebra R A] [Algebra C S]

local notation "E" => S ⊗[A] B
local notation "L" => T ⊗[R] C
local notation "ι" => incl A B S
local notation "k" => algebraMap R T
local notation "q" => algebraMap R L

variable [Algebra T (S ⊗[A] B)] (hT : ∀ r : R, algebraMap T (S ⊗[A] B) ((algebraMap R T) r) =
  (incl A B S) (algebraMap A B (algebraMap R A r)))

/-- The part of the upstairs lattice which comes from the original algebra.
No boundedness of a chosen preimage is needed. -/
def lattice : Submodule R T where
  carrier := {t | algebraMap T E t ∈ (ι).range}
  zero_mem' := by simp only [Set.mem_ofPred_eq, map_zero, zero_mem]
  add_mem' := fun {a b} ha hb ↦ by
    simp only [Set.mem_ofPred_eq, map_add]
    exact add_mem ha hb
  smul_mem' r a ha := by
    simp only [Set.mem_ofPred_eq, Algebra.smul_def, map_mul, hT]
    exact mul_mem (RingHom.mem_range_self _ _) ha

variable {X : Type} [CommRing X] [Algebra (T ⊗[R] C) X] {π : R}
  [IsLocalization.Away ((algebraMap R T) π) (S ⊗[A] B)] [IsLocalization.Away (algebraMap R C π) S]
  {j₁ j₂ : (S ⊗[A] B) →+* X}
  (h₁ : ∀ y : T, j₁ (algebraMap T (S ⊗[A] B) y) = algebraMap (T ⊗[R] C) X (y ⊗ₜ[R] (1 : C)))
  (h₂ : ∀ c : C, j₂ (algebraMap S (S ⊗[A] B) (algebraMap C S c)) = algebraMap (T ⊗[R] C) X
    ((1 : T) ⊗ₜ[R] c))
  (he : ∀ b : B, j₂ ((incl A B S) b) = j₁ ((incl A B S) b))

local notation "j" => algebraMap L X
local notation "V" => lattice hT

include hT h₁ h₂ he in
theorem clear_second (y : E) :
    ∃ (m : ℕ) (e : V ⊗[R] C), j (q π) ^ m * j₂ y = j ((V).subtype.rTensor C e) := by
  induction y with
  | add x y hx hy =>
    obtain ⟨m, e, he⟩ := hx
    obtain ⟨n, f, hf⟩ := hy
    refine ⟨m + n, π ^ n • e + π ^ m • f, ?_⟩
    rw [map_add, mul_add, map_add, map_smul, map_smul, map_add,
      Algebra.smul_def, Algebra.smul_def, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
      ← he, ← hf, ← mul_assoc, ← mul_assoc, ← pow_add, ← pow_add, add_comm n m]
  | tmul s b =>
    obtain ⟨n, c, hc⟩ := IsLocalization.Away.surj (algebraMap R C π) s
    obtain ⟨m, t, ht⟩ := IsLocalization.Away.surj (k π) (ι b)
    have hv : t ∈ V := by
      change algebraMap T E t ∈ (ι).range
      rw [← ht, hT]
      exact mul_mem (RingHom.mem_range_self _ _) (pow_mem (RingHom.mem_range_self _ _) _)
    refine ⟨m + n, (⟨t, hv⟩ : V) ⊗ₜ[R] c, ?_⟩
    have he₁ : j (q π) = j₁ (algebraMap T E (k π)) := by
      rw [h₁]
      exact congrArg j ((Algebra.TensorProduct.includeLeft : T →ₐ[R] L).commutes π).symm
    have he₂ : j (q π) = j₂ (algebraMap S E (algebraMap C S (algebraMap R C π))) := by
      rw [h₂]
      exact congrArg j ((Algebra.TensorProduct.includeRight : C →ₐ[R] L).commutes π).symm
    have hsb : s ⊗ₜ[A] b = ι b * algebraMap S E s := by
      change _ = ((1 : S) ⊗ₜ[A] b) * (s ⊗ₜ[A] (1 : B))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    have htc : t ⊗ₜ[R] c = (t ⊗ₜ[R] (1 : C)) * ((1 : T) ⊗ₜ[R] c) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [LinearMap.rTensor_tmul, Submodule.subtype_apply, htc, map_mul, ← h₁, ← h₂, ← ht, ← hc,
      map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, ← he₁, ← he₂, hsb, map_mul, he, pow_add]
    ac_rfl

include hT h₁ h₂ he in
theorem from_tensor [IsLocalization.Away (q π) X] (hf : FlatAt π C) (hr : q π ∈ L⁰)
    (hu : IsUnit (algebraMap R A π)) (t : R) (ht : t ∣ π) (y : T)
    (hc : ∃ b : L, j₁ (algebraMap T E y) - j₂ (algebraMap T E y) = j (q t * b)) :
    ∃ (a : B) (w : T), algebraMap T E y = ι a + algebraMap T E (k t * w) := by
  rw [h₁] at hc
  obtain ⟨m, v, w, hw⟩ := descend_tensor hf hr ht X (V).subtype y _ hc
    (clear_second hT h₁ h₂ he (algebraMap T E y))
  obtain ⟨b, hb⟩ := (show algebraMap T E v.val ∈ (ι).range from v.property)
  let u := (hu.map (algebraMap A B)).pow m
  refine ⟨↑u.unit⁻¹ * b, w, ?_⟩
  apply (u.map ι).mul_left_cancel
  have hπ : ι (algebraMap A B (algebraMap R A π) ^ m) = algebraMap T E (k (π ^ m)) := by
    rw [map_pow, ← hT, map_pow, map_pow]
  rw [mul_add, map_mul, ← mul_assoc, ← map_mul, show (algebraMap A B (algebraMap R A π) ^ m) *
    (↑u.unit⁻¹ : B) = (1 : B) from u.unit.mul_inv,
    map_one, one_mul, hπ, ← map_mul, ← map_mul, hb, ← map_add]
  rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc] at hw
  exact congrArg _ hw

end ScottishTwenty.Purity
end
