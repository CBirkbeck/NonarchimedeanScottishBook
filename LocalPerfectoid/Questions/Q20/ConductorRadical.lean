module
public import LocalPerfectoid.Questions.Q20.FiniteEnvelope

/-! # The conductor of a Swan subalgebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Function

variable {B E : Type} [CommRing B] [CommRing E] (f : B →+* E)

def conductorIdeal : Ideal E where
  carrier := {x | ∀ y, x * y ∈ Set.range f}
  zero_mem' y := ⟨0, by rw [map_zero, zero_mul]⟩
  add_mem' {x z} hx hz y := by
    rw [add_mul]
    exact (show x * y + z * y ∈ f.range from add_mem (hx y) (hz y))
  smul_mem' a x hx y := by
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hx _

lemma conductor_mem {x : E} (hx : x ∈ conductorIdeal f) : x ∈ Set.range f := by
  simpa using (show x * 1 ∈ Set.range f from hx 1)

/-- The conductor in a reduced ring is radical as soon as its
coefficient subring is Swan-seminormal. -/
theorem conductor_root [IsReduced E] (hi : Injective f) (hs : SwanSeminormal B)
    (x : E) (hx : ∀ y, x ^ 2 * y ∈ Set.range f) (y : E) : x * y ∈ Set.range f := by
  obtain ⟨u, hu⟩ := hx (y ^ 2)
  obtain ⟨v, hv⟩ := hx (x * y ^ 3)
  rw [← mul_pow] at hu
  rw [← mul_assoc, ← pow_succ, ← mul_pow] at hv
  obtain ⟨w, hu', hv'⟩ := hs u v (hi (by rw [map_pow, map_pow, hu, hv, ← pow_mul, ← pow_mul]))
  refine ⟨w, Solvable.swan_unique ?_ ?_⟩
  · rw [← map_pow, hu', hu]
  · rw [← map_pow, hv', hv]

theorem radical_conductor [IsReduced E] (hi : Injective f) (hs : SwanSeminormal B) :
    (conductorIdeal f).IsRadical :=
  (Ideal.isRadical_iff_pow_one_lt 2 (by decide)).mpr (conductor_root f hi hs)

end ScottishTwenty.Ordinary
end
