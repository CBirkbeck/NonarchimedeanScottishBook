module

public import LocalPerfectoid.Questions.Q25.ApproxFinite
public import LocalPerfectoid.Questions.Q25.PowerFamily

/-! # Monomial coordinates over q-th powers on a Tate algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.EqualChar

open Function TauCeti TauCeti.Huber TauCeti.MvPowerSeries
open _root_.MvPowerSeries

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [hp : Fact p.Prime] [CharP K p] [PerfectRing K p] (e n : ℕ)

local notation "T" => Disc.Tate (Fin n) K
local notation "I" => Fin n → Fin (p ^ e)

omit [CompleteSpace K] in
theorem monomials :
    ∃ b : I → T, (∀ i, ‖b i‖ = 1) ∧
      (∀ x : T, ∃ y : I → T, ∑ i, (y i) ^ (p ^ e) * b i = x) ∧
        ∀ y : I → T, ∀ i, ‖y i‖ ^ (p ^ e) ≤ ‖∑ j, (y j) ^ (p ^ e) * b j‖ := by
  have : CharP (Disc.Tate (Fin n) K) p :=
    charP_of_injective_ringHom (algebraMap K (Disc.Tate (Fin n) K)).injective p
  let r := fun _ : Fin n ↦ (1 : ℝ)
  have : ∀ i, Fact (0 < r i) := fun _ ↦ ⟨zero_lt_one⟩
  have hr (i : Fin n) : r i ^ (p ^ e) = r i := one_pow _
  have hne := pow_ne_zero e hp.out.ne_zero
  let ex := restrictedExpand (R := K) (p ^ e) hne hr
  let exp (ν : I) := Finsupp.equivFunOnFinite.symm (Fin.val ∘ ν)
  let b (ν : I) : T := ⟨monomial (exp ν) 1, isRestricted_monomial r _ 1⟩
  refine ⟨b, ?_, ?_, ?_⟩
  · intro i
    change ‖(⟨monomial (exp i) 1, isRestricted_monomial r _ 1⟩ :
      IsRestricted.subring (R := K) r)‖ = 1
    rw [norm_monomial]
    simp [r]
  · intro x
    obtain ⟨g, hg⟩ := tate_expansion (K := K) p e n hr
    have he (v : T) : (g v) ^ (p ^ e) = ex v := DFunLike.congr_fun hg v
    refine ⟨fun i ↦ g (restrictedExpandComponent hne hr (exp i) x), ?_⟩
    simp only [he, mul_comm _ (b _)]
    exact sum_monomial_mul_restrictedExpand_restrictedExpandComponent hne hr x
  · intro y i
    have hc : Continuous (iterateFrobenius K p e) := continuous_id'.pow _
    let a (j : I) : T := restrictedMapOfContinuous (φ := iterateFrobenius K p e) hc (y j)
    have he (j : I) : (y j) ^ (p ^ e) = ex (a j) := by
      apply Subtype.ext
      change (↑(y j ^ (p ^ e)) : MvPowerSeries (Fin n) K) =
        (↑(restrictedExpand (R := K) _ hne hr (a j)) : MvPowerSeries (Fin n) K)
      have ha : (a j : MvPowerSeries (Fin n) K) = MvPowerSeries.map (iterateFrobenius K p e)
        (y j) :=
        coe_restrictedMapOfContinuous (φ := iterateFrobenius K p e) hc (y j)
      rw [SubmonoidClass.coe_pow, coe_restrictedExpand, ha, ← MvPowerSeries.map_expand,
        MvPowerSeries.map_iterateFrobenius_expand p hp.out.ne_zero _ e]
    have hnorm (v : T) : ‖ex v‖ = ‖v‖ := norm_restrictedExpand _ hne hr v
    rw [← norm_pow, he, hnorm]
    simp only [he, mul_comm _ (b _)]
    have hb := norm_restrictedExpandComponent_mul_prod_le hne hr (exp i)
      (∑ j, b j * ex (a j))
    have hcomp : restrictedExpandComponent hne hr (exp i) (∑ j, b j * ex (a j)) = a i :=
      restrictedExpandComponent_sum_monomial_mul_restrictedExpand hne hr a i
    rw [hcomp] at hb
    simpa [r] using hb

end ScottishTwentyFive.Eventual.EqualChar
end
