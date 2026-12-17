module
public import LocalPerfectoid.Questions.Q20.SplitNode
import Mathlib.Tactic.Ring

/-! # Full Kummer and cyclotomic initial projections -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Kummer.Node
open ScottishTwenty.Fourier Finset
open Algebra (trace)

universe u
variable {p : ℕ} [hp : Fact p.Prime] {S R : Type u} [CommRing S] [CommRing R] [Algebra S R]
    [Nontrivial R] (D : Data p S) (hR : IsUnit (p : R)) (κ : S) (hκ : κ * ((p : S) - 1) = 1)
    {B : Type*} [CommRing B] [Algebra S B]
    (ρ : R →+* B) (hρ : ∀ a, ρ (algebraMap S R a) = algebraMap S B a)
    (φ : PadicAlgCl p →+* B) (Z : Roots p (PadicAlgCl p))
local notation "η" => algebraMap S B
local notation "μ" => algebraMap S R

theorem split_start (x : Sˣ) (cut : ℕ) :
    Split Z (start D hR x cut) 0 False ρ φ (ρ (μ x.val)) := by
  refine ⟨Unit, inferInstance, fun _ ↦ ρ, fun _ ↦ 0, fun _ ↦ 1, fun _ _ ↦ rfl,
    fun _ h ↦ False.elim h, ?_, ?_, by simp, ?_⟩
  · intro i
    rw [pow_zero, one_mul]
    rfl
  · exact fun _ ↦ ⟨1, isIntegral_one, rfl⟩
  · intro a
    rw [Fintype.sum_unique, one_mul]
    rfl

abbrev first (cut : ℕ) := start D hR (1 : Sˣ) cut

def trivialRoot (cut : ℕ) : (first D hR cut).Y →+* R :=
  Data.ev μ (1 : Sˣ) (RingHom.id R) (1 : R) (by simp)

def cyclo (cut : ℕ) : Node D R cut := (first D hR cut).extend
  (fun z ↦ μ κ * (trace R (Data.full p μ (1 : Sˣ)) z - trivialRoot D hR cut z))

include hκ hρ in
theorem split_cyclo (cut : ℕ) : Split Z (cyclo D hR κ cut) 1 True ρ φ 1 := by
  let f := Data.split φ (primitive Z) μ (1 : Sˣ) ρ 1 (by simp)
  have hf (i : Fin p) (r : R) : f i ((first D hR cut).base r) = ρ r :=
    Data.ev_base _ _ _ _ _ _
  have hf' (i : Fin p) : f i (first D hR cut).y = φ (Z.root 1) ^ i.val * 1 := Data.ev_gen _ _ _ _ _
  have h0 : f 0 = ρ.comp (trivialRoot D hR cut) := by
    apply AdjoinRoot.ringHom_ext
    · ext r
      have e : trivialRoot D hR cut ((first D hR cut).base r) = r :=
        Data.ev_base μ (1 : Sˣ) (RingHom.id R) (1 : R) (by simp) r
      exact (hf 0 r).trans (congrArg ρ e).symm
    · change f 0 (first D hR cut).y = ρ (trivialRoot D hR cut (first D hR cut).y)
      have h' : trivialRoot D hR cut (first D hR cut).y = 1 := Data.ev_gen _ _ _ _ _
      rw [hf', Fin.val_zero, pow_zero, h', map_one, one_mul]
  let T := (univ : Finset (Fin p)).erase 0
  have hc : #T = p - 1 := by simp [T, card_erase_of_mem]
  refine ⟨↥T, inferInstance, fun i ↦ f i, fun i ↦ i.val.val, fun _ ↦ η κ,
    fun i r ↦ hf i r, ?_, fun i ↦ hf' i, ?_, ?_, ?_⟩
  · intro i _
    have hi : 0 < i.val.val := Nat.pos_of_ne_zero fun h ↦ (mem_erase.mp i.property).1 (Fin.ext h)
    exact ⟨Nat.zero_lt_one, fun h ↦ i.val.isLt.not_ge (Nat.le_of_dvd hi h)⟩
  · intro i
    refine ⟨η (D.t (cut + 1 + 1)) ^ (p - 1) * η κ,
      (isIntegral_algebraMap.pow _).mul isIntegral_algebraMap, ?_⟩
    change η (D.t (cut + 1)) * η κ = η (D.t (cut + 1 + 1)) * _
    rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hp.out.pos, ← map_pow, D.roots]
  · rw [sum_const, card_univ, Fintype.card_coe, hc, nsmul_eq_mul, Nat.cast_sub hp.out.pos,
      Nat.cast_one,
      mul_comm, ← map_natCast η, ← map_one η, ← map_sub, ← map_mul, hκ]
  · intro a
    change ρ (μ κ * (trace R (Data.full p μ (1 : Sˣ)) a - trivialRoot D hR cut a)) = ∑ i : ↥T,
      η κ * f i a
    have ht : ρ (trace R (Data.full p μ (1 : Sˣ)) a) = ∑ i, f i a :=
      Data.split_trace φ (primitive Z) μ (1 : Sˣ) ρ 1 (by simp) _
    have eh : f 0 a = ρ (trivialRoot D hR cut a) := DFunLike.congr_fun h0 a
    rw [map_mul, map_sub, hρ, ht, ← mul_sum, ← eh,
      ← sum_erase_eq_sub (mem_univ (0 : Fin p))]
    exact congrArg (η κ * ·) (sum_attach T (fun i ↦ f i a)).symm

end ScottishTwenty.Kummer.Node
end
