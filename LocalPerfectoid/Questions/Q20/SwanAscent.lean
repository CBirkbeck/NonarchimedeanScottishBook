module
public import LocalPerfectoid.Questions.Q20.SwanTrace
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
import Mathlib.Tactic.FieldSimp

/-! # Ascent of Swan seminormality by a trace duality identity -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.SwanAscent
open Finset

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]

lemma field_root {K : Type} [Field K] (x y : K) (h : x ^ 3 = y ^ 2) :
    ∃ z, z ^ 2 = x ∧ z ^ 3 = y := by
  by_cases hx : x = 0
  · have hy : y = 0 := IsReduced.eq_zero _ ⟨2, by rw [← h, hx]; simp⟩
    exact ⟨0, by simp [hx, hy]⟩
  have he : (y / x) ^ 2 = x := by rw [div_pow, ← h]; field_simp
  exact ⟨y / x, he, by rw [pow_succ, he, mul_div_cancel₀ _ hx]⟩

abbrev Primes (B : Type) [CommRing B] := {q : Ideal B // q.IsPrime}
local instance (q : Primes B) : q.val.IsPrime := q.property

abbrev Points (B : Type) [CommRing B] := ∀ q : Primes B, q.val.ResidueField

lemma faithful [IsReduced B] : Function.Injective (algebraMap B (Points B)) := by
  intro x y he
  apply sub_eq_zero.mp
  have h : x - y ∈ (⊥ : Ideal B).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro q ⟨_, hq⟩
    apply Ideal.algebraMap_residueField_eq_zero.mp
    rw [map_sub, sub_eq_zero]
    exact congrFun he ⟨q, hq⟩
  exact IsReduced.eq_zero _ (show IsNilpotent (x - y) from h)

lemma exists_ambient [IsReduced B] (A : Type) [CommRing A] [Algebra A B]
    [Algebra.IsIntegral A B] :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (_ : Algebra.IsIntegral A R)
      (_ : IsReduced R) (i : B →ₐ[A] R), Function.Injective i ∧
      ∀ a b, a ^ 3 = b ^ 2 → ∃ y, y ^ 2 = i a ∧ y ^ 3 = i b := by
  let P := Points B
  have : IsScalarTower A B P := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    funext q
    exact IsScalarTower.algebraMap_apply A B q.val.ResidueField a
  let f := IsScalarTower.toAlgHom A B P
  let R := integralClosure A P
  let i : B →ₐ[A] R := f.codRestrict R fun x ↦
    (Algebra.IsIntegral.isIntegral (R := A) x).map f
  have hi : Function.Injective i := fun _ _ h ↦ faithful (congrArg Subtype.val h)
  have red : IsReduced R := by
    constructor
    rintro z ⟨n, hn⟩
    apply Subtype.ext
    funext q
    apply IsReduced.eq_zero
    exact ⟨n, congrArg (fun w : R ↦ w.val q) hn⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, red, i, hi, ?_⟩
  intro a b h
  choose y hy hz using fun q : Primes B ↦ field_root (f a q) (f b q)
    (congrFun (show f a ^ 3 = f b ^ 2 by rw [← map_pow, ← map_pow, h]) q)
  have h₁ : y ^ 2 = f a := funext hy
  have h₂ : y ^ 3 = f b := funext hz
  have hm : IsIntegral A y := IsIntegral.of_pow (by decide : 0 < 2) (by
    rw [h₁]; exact (i a).property)
  exact ⟨⟨y, hm⟩, Subtype.ext h₁, Subtype.ext h₂⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Algebra.IsIntegral A B]

theorem swan (hs : SwanSeminormal A) (hinj : Function.Injective (algebraMap A B))
    (g : ι → B →ₐ[A] B) (e : ι) (he : ∀ x, g e x = x)
    (ht : ∀ x, ∃ a : A, (∑ i, g i x) = algebraMap A B a)
    (u v : κ → B) (h : ∀ i, (∑ j, u j * g i (v j)) = if i = e then 1 else 0) :
    SwanSeminormal B := by
  have : IsReduced A := reduced_of_swan hs
  have : IsReduced B := by
    constructor
    intro x hx
    have hz (j : κ) : (∑ i, g i (v j * x)) = 0 := by
      obtain ⟨a, ha⟩ := ht (v j * x)
      have hn : IsNilpotent (algebraMap A B a) := by
        rw [← ha]
        apply isNilpotent_sum
        intro i _
        obtain ⟨n, hn⟩ := hx
        exact ⟨n, by rw [← map_pow, mul_pow, hn, mul_zero, map_zero]⟩
      obtain ⟨n, hn⟩ := hn
      have ha' : a = 0 := IsReduced.eq_zero _ ⟨n, hinj (by rw [map_pow, hn, map_zero])⟩
      rw [ha, ha', map_zero]
    calc
      x = ∑ i, (∑ j, u j * g i (v j)) * g i x := by simp [h, he]
      _ = ∑ j, u j * (∑ i, g i (v j * x)) := by
        simp only [sum_mul, map_mul, mul_sum, mul_assoc]
        rw [sum_comm]
      _ = 0 := by simp only [hz, mul_zero, sum_const_zero]
  obtain ⟨R, _, _, _, _, f, hf, hr⟩ := exists_ambient (B := B) A
  let G := fun i ↦ f.comp (g i)
  have hi : Function.Injective (algebraMap A R) := by
    intro a b hab
    exact hinj (hf (by rw [f.commutes, f.commutes, hab]))
  have hG (x : B) : ∃ a : A, (∑ i, G i x) = algebraMap A R a := by
    obtain ⟨a, ha⟩ := ht x
    exact ⟨a, by simp only [G, AlgHom.comp_apply, ← map_sum, ha, f.commutes]⟩
  intro a b hab
  choose y hy hz using fun i ↦ hr (g i a) (g i b) (by rw [← map_pow, ← map_pow, hab])
  apply obtain_root G hG hs hi e _ u v _ y (a := a) (b := b) hy hz
  · intro x y heq
    simp only [G, AlgHom.comp_apply, he] at heq
    exact hf heq
  · intro i
    simp only [G, AlgHom.comp_apply, he, ← map_mul, ← map_sum, h]
    split <;> simp

end ScottishTwenty.SwanAscent
end
