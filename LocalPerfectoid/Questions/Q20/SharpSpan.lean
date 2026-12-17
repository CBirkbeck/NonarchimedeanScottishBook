module
public import LocalPerfectoid.Questions.Q20.SwanCompletion
public import LocalPerfectoid.Shared.PerfectPolyCompletion

/-! # Closed subrings containing all bounded elements with compatible roots -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image
open TauCeti TauCeti.Huber TauCeti.Perfectoid Topology Filter
open LocalPerfectoid.ScottishBook LocalPerfectoid.ScottishBook.Step

variable (p : ℕ) (B : Type) [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]

def system : Submonoid (ℕ → B) where
  carrier := {r | IsPowerBounded (r 0) ∧ ∀ n, r (n + 1) ^ p = r n}
  one_mem' := ⟨isPowerBounded_one, fun _ ↦ one_pow _⟩
  mul_mem' := by
    intro x y hx hy
    refine ⟨hx.1.mul hy.1, fun n ↦ ?_⟩
    simp only [Pi.mul_apply, mul_pow, hx.2, hy.2]

variable [hp : Fact p.Prime]

abbrev Exponents := Additive (system p B)

omit [IsTateRing B] in
theorem bijective : Function.Bijective (fun m : Exponents p B ↦ p • m) := by
  let g : Exponents p B → Exponents p B := fun x ↦
    Additive.ofMul (⟨fun n ↦ x.toMul.val (n + 1),
      IsPowerBounded.of_pow hp.out.ne_zero (by rw [x.toMul.property.2]; exact x.toMul.property.1),
      fun n ↦ x.toMul.property.2 _⟩ : system p B)
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨g, fun r ↦ ?_, fun r ↦ ?_⟩ <;>
    apply Additive.toMul.injective <;> apply Subtype.ext <;> funext n
  · change (r.toMul.val (n + 1)) ^ p = r.toMul.val n
    exact r.toMul.property.2 n
  · change (r.toMul.val (n + 1)) ^ p = r.toMul.val n
    exact r.toMul.property.2 n

def base : Multiplicative (Exponents p B) →* B where
  toFun x := x.toAdd.toMul.val 0
  map_one' := rfl
  map_mul' _ _ := rfl

section
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [IsTateRing A] [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
    (D : Subring A) (hD : IsClosed (D : Set A))
    (h : ∀ r : system p A, r.val 0 ∈ D)

local notation "O" => powerBoundedSubring A

include h in
lemma approximate (x : O) (n : ℕ) :
    ∃ y ∈ D, ∃ z : O, x.val - y = (p : A) ^ n * z.val := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let : Fact (IsTopologicallyNilpotent (p : A)) :=
    ⟨IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p⟩
  induction n generalizing x with
  | zero => exact ⟨0, zero_mem _, x, by simp⟩
  | succ n ih =>
    obtain ⟨b, r, hr⟩ := exists_sharp_mod_p (p := p) x
    obtain ⟨y, hy, z, hz⟩ := ih r
    let s : system p A :=
      ⟨fun k ↦ uniformTilt.coeff p A k b.val,
        mem_powerBoundedSubring.mp (uniformTilt.mem_plusSubring_iff.mp b.property 0),
        uniformTilt.coeff_pow_p b.val⟩
    refine ⟨s.val 0 + p * y, add_mem (h s) (mul_mem (natCast_mem _ _) hy), z, ?_⟩
    rw [← sub_sub, show x.val - s.val 0 = (p : A) * r.val from hr, ← mul_sub, hz, pow_succ',
      mul_assoc]

include h hD in
theorem all_bounded (x : O) : x.val ∈ D := by
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  choose y hy z hz using approximate p D h x
  have hp' : IsTopologicallyNilpotent (p : A) :=
    IsPerfectoidTateRing.isTopologicallyNilpotent_natCast p
  have ht := IsUniform.isBounded_powerBoundedSubring.tendsto_mul
    (a := fun n : ℕ ↦ (p : A) ^ n) (b := fun n ↦ (z n).val)
    hp' (Eventually.of_forall fun n ↦ (z n).property)
  have he : Tendsto y atTop (𝓝 (x.val)) := by
    rw [← sub_zero x.val]
    exact (tendsto_const_nhds.sub ht).congr fun n ↦ by rw [← hz, sub_sub_cancel]
  exact hD.mem_of_tendsto he (Eventually.of_forall hy)

end
end ScottishTwenty.Image
end
