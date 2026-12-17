module
public import LocalPerfectoid.Questions.Q20.CycloBase
public import Mathlib.Algebra.Polynomial.Lifts

/-! # Functoriality and invariants of the cyclotomic algebra -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial

variable (p : ℕ) {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

def changeBase (f : A →+* B) : Ext p A →+* Ext p B :=
  AdjoinRoot.map f (cyclotomic p A) (cyclotomic p B) (by rw [map_cyclotomic])

local notation "mk" => AdjoinRoot.mk

lemma change_mk (f : A →+* B) (a : A[X]) :
    changeBase p f (mk _ a) = mk _ (a.map f) := by
  induction a using Polynomial.induction_on' with
  | add x y hx hy => rw [map_add, map_add, Polynomial.map_add, map_add, hx, hy]
  | monomial n a =>
    simp only [← C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_C, Polynomial.map_X, AdjoinRoot.mk_C, AdjoinRoot.mk_X, changeBase,
      AdjoinRoot.map_root, AdjoinRoot.map_of]

theorem change_coeff (f : A →+* B) (a : A) :
    changeBase p f (algebraMap A (Ext p A) a) = algebraMap B (Ext p B) (f a) := by
  rw [changeBase, AdjoinRoot.algebraMap_eq, AdjoinRoot.algebraMap_eq, AdjoinRoot.map_of]

theorem change_comp (f : A →+* B) (g : B →+* C) (x : Ext p A) :
    changeBase p g (changeBase p f x) = changeBase p (g.comp f) x := by
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
  rw [change_mk, change_mk, change_mk, Polynomial.map_map]

theorem change_period (f : A →+* A) (n : ℕ) (hf : ∀ x, f^[n] x = x) (x : Ext p A) :
    (changeBase p f)^[n] x = x := by
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
  have h (k : ℕ) : ∃ b : A[X], (changeBase p f)^[k] (mk (cyclotomic p A) a) =
      mk (cyclotomic p A) b ∧ ∀ i, b.coeff i = f^[k] (a.coeff i) := by
    induction k with
    | zero => exact ⟨a, rfl, fun _ ↦ rfl⟩
    | succ k ih =>
      obtain ⟨b, hb, hb'⟩ := ih
      exact ⟨b.map f, by rw [Function.iterate_succ_apply', hb, change_mk],
        fun i ↦ by rw [coeff_map, hb', Function.iterate_succ_apply']⟩
  obtain ⟨b, hb, hb'⟩ := h n
  exact hb.trans (congrArg (mk _) (show b = a by ext i; exact (hb' i).trans (hf _)))

theorem representative [Nontrivial A] (x : Ext p A) :
    ∃ a : A[X], mk (cyclotomic p A) a = x ∧ a.degree < (cyclotomic p A).degree := by
  obtain ⟨a, rfl⟩ := AdjoinRoot.mk_surjective x
  refine ⟨a %ₘ cyclotomic p A, ?_, degree_modByMonic_lt _ (cyclotomic.monic _ _)⟩
  rw [modByMonic_eq_sub_mul_div, map_sub, map_mul, AdjoinRoot.mk_self, zero_mul, sub_zero]

theorem change_injective [Nontrivial A] [Nontrivial B] (f : A →+* B)
    (hf : Function.Injective f) : Function.Injective (changeBase p f) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  obtain ⟨a, rfl, ha⟩ := representative p x
  rw [change_mk] at hx
  have h : (a.map f).degree < (cyclotomic p B).degree :=
    degree_map_le.trans_lt (ha.trans_eq (by rw [degree_cyclotomic, degree_cyclotomic]))
  have hz := of_not_not fun hn ↦ AdjoinRoot.mk_ne_zero_of_degree_lt (cyclotomic.monic _ _) hn h hx
  have ha' : a = 0 := (Polynomial.map_injective f hf) (by rw [hz, Polynomial.map_zero])
  rw [ha', map_zero]

theorem change_fixed [Nontrivial B] (f : A →+* B) (g : B →+* B)
    (h : ∀ x, g x = x → ∃ y, x = f y) (x : Ext p B) (hx : changeBase p g x = x) :
    ∃ y, x = changeBase p f y := by
  obtain ⟨a, rfl, ha⟩ := representative p x
  rw [change_mk] at hx
  have he : a.map g = a := by
    apply sub_eq_zero.mp
    by_contra hn
    exact AdjoinRoot.mk_ne_zero_of_degree_lt (cyclotomic.monic p B) hn
      (degree_sub_le _ _ |>.trans_lt (max_lt (degree_map_le.trans_lt ha) ha))
      (by rw [map_sub, hx, sub_self])
  have hl : a ∈ lifts f := by
    apply (lifts_iff_coeff_lifts _).mpr
    intro i
    obtain ⟨b, hb⟩ := h (a.coeff i) (by rw [← coeff_map, he])
    exact ⟨b, hb.symm⟩
  obtain ⟨b, hb⟩ := (mem_lifts _).mp hl
  exact ⟨mk _ b, by rw [change_mk, hb]⟩

end ScottishTwenty.Cyclo
end
