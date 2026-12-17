module

public import LocalPerfectoid.Questions.Q25.UnitFar
public import LocalPerfectoid.Questions.Q25.PrimeTo
public import LocalPerfectoid.Questions.Q25.UnitTower
public import Mathlib.FieldTheory.KummerExtension
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.IndexNormal

/-! # Reduction of the unit basis problem to prime degree Kummer extensions -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function Module Finset IsUltrametricDist Polynomial IntermediateField
open scoped IntermediateField

/-- Only Kummer extensions by a single norm-one radical, over a finite
extension already admitting an orthonormal basis, have to be treated. -/
def KummerStep (F : Type) [NontriviallyNormedField F] (p : ℕ) : Prop :=
  ∀ (E L : Type) [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra F E] [NormedAlgebra F L] [NormedAlgebra E L] [IsScalarTower F E L]
    [FiniteDimensional F E] [FiniteDimensional F L] [FiniteDimensional E L],
    UnitBasis F E → finrank E L = p → ∀ z : L, ‖z‖ = 1 →
    (∀ x : E, algebraMap E L x ≠ z) → (∃ a : E, algebraMap E L a = z ^ p) →
    ∃ w : L, ‖w‖ = 1 ∧ ∀ x : E, 1 ≤ ‖w - algebraMap E L x‖

variable {F E L : Type} [NontriviallyNormedField F]
    [NontriviallyNormedField E] [IsUltrametricDist E] [CompleteSpace E]
    [NontriviallyNormedField L] [IsUltrametricDist L] [CompleteSpace L]
    [NormedAlgebra F E] [NormedAlgebra F L] [NormedAlgebra E L] [IsScalarTower F E L]
    [FiniteDimensional F E] [FiniteDimensional F L] [FiniteDimensional E L]
    {p : ℕ} [Fact p.Prime]

theorem KummerStep.of_galois [IsGalois E L]
    (H : KummerStep F p) (hp : ‖(p : F)‖ < 1) (hr : finrank E L = p)
    (hs : ∀ x : L, ∃ a : F, ‖a‖ = ‖x‖) (hζ : ∃ ζ : F, IsPrimitiveRoot ζ p)
    (he : UnitBasis F E) : UnitBasis F L := by
  have : IsCyclic Gal(L / E) := isCyclic_of_prime_card ((IsGalois.card_aut_eq_finrank E L).trans hr)
  obtain ⟨ζ, hζ⟩ := hζ
  have hζ' : (primitiveRoots (finrank E L) E).Nonempty := by
    rw [hr]
    exact ⟨_, (mem_primitiveRoots (Fact.out : p.Prime).pos).mpr
      (hζ.map_of_injective (algebraMap F E).injective)⟩
  obtain ⟨x, ⟨y, hy⟩, hx⟩ := exists_root_adjoin_eq_top_of_isCyclic E L hζ'
  have hx' (a : E) : algebraMap E L a ≠ x := by
    intro ha
    have h₀ : E⟮x⟯ = ⊥ := adjoin_simple_eq_bot_iff.mpr (mem_bot.mpr ⟨a, ha⟩)
    have h := finrank_mul_finrank E E⟮x⟯ L
    rw [h₀, IntermediateField.finrank_bot, one_mul, ← h₀, hx, IntermediateField.finrank_top,
      hr] at h
    exact (Fact.out : p.Prime).ne_one h.symm
  have h0 : x ≠ 0 := by simpa using (hx' 0).symm
  obtain ⟨b, hb⟩ := hs x
  let c := algebraMap F E b
  have hc : ‖c‖ = ‖x‖ := (norm_algebraMap' E b).trans hb
  have hc' : c ≠ 0 := norm_ne_zero_iff.mp (by rw [hc]; exact norm_ne_zero_iff.mpr h0)
  let z := x / algebraMap E L c
  have hz : ‖z‖ = 1 := by
    unfold z
    rw [norm_div, norm_algebraMap', hc, div_self (norm_ne_zero_iff.mpr h0)]
  have hz' (a : E) : algebraMap E L a ≠ z := by
    intro ha
    apply hx' (a * c)
    rw [map_mul, ha]
    exact div_mul_cancel₀ _ ((map_ne_zero_iff _ (algebraMap E L).injective).mpr hc')
  have hz'' : algebraMap E L (y / c ^ p) = z ^ p := by
    unfold z
    rw [map_div₀, map_pow, hy, hr, div_pow]
  obtain ⟨w, hw, hw'⟩ := H E L he hr z hz hz' ⟨_, hz''⟩
  have hp' : ‖(p : E)‖ < 1 := by rw [← map_natCast (algebraMap F E), norm_algebraMap']; exact hp
  exact he.trans (unitBasis_of_far hp' hr hw hw')

end ScottishTwentyFive.Eventual.Stable
end
