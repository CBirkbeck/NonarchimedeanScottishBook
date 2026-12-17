module
public import LocalPerfectoid.Questions.Q20.CycloTrace
public import LocalPerfectoid.Questions.Q20.CycloPerfect
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Descent of Frobenius through the prime cyclotomic factor -/

@[expose] public section
namespace ScottishTwenty.Cyclo
open TauCeti TauCeti.Huber TauCeti.Perfectoid Finset

variable {p : ℕ} [hp : Fact p.Prime] {B : Type} [CommRing B]

lemma sum_root {x : B} (y : Fin (p - 1) → B) (h : ∀ i, (p : B) ∣ x - y i ^ p) :
    (p : B) ∣ x - (-(∑ i, y i)) ^ p := by
  have hs (s : Finset (Fin (p - 1))) : (p : B) ∣ (s.card : B) * x - (∑ i ∈ s, y i) ^ p := by
    induction s using Finset.induction_on with
    | empty => simp [zero_pow hp.out.ne_zero]
    | @insert i s hi ih =>
      rw [card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one, sum_insert hi]
      obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp.out (y i) (∑ j ∈ s, y j)
      obtain ⟨a, ha⟩ := h i
      obtain ⟨b, hb⟩ := ih
      exact ⟨a + b - y i * (∑ j ∈ s, y j) * c, by linear_combination ha + hb - hc⟩
  let z := ∑ i, y i
  obtain ⟨b, hb⟩ := hs univ
  rw [card_univ, Fintype.card_fin, Nat.cast_sub hp.out.pos, Nat.cast_one] at hb
  obtain ⟨c, hc⟩ := exists_add_pow_prime_eq hp.out (-z) z
  rw [neg_add_cancel, zero_pow hp.out.ne_zero] at hc
  change ((p : B) - 1) * x - z ^ p = _ at hb
  change (p : B) ∣ x - (-z) ^ p
  exact ⟨x - b - z ^ 2 * c, by linear_combination hc - hb⟩

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] [Algebra A B] [Nontrivial B]
local notation "S" => powerBoundedSubring A
local notation "T" => plus A B
local notation "E" => Ext p B
local notation "R" => plus A (E)
local notation "j" => algebraMap B (E)

lemma descend (hu : IsUnit (p : B)) (h : ∀ x : R, ∃ y : R, (p : R) ∣ x - y ^ p) :
    ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  let F : T →ₐ[S] R :=
    ((IsScalarTower.toAlgHom (S) B (E)).comp (T).val).codRestrict (R)
      fun x ↦ (show IsIntegral (S) x.val from x.property).algebraMap
  let G (i : Fin (p - 1)) : R →ₐ[S] R :=
    (((twist p hu i).restrictScalars (S)).comp (R).val).codRestrict (R)
      fun x ↦ (show IsIntegral (S) x.val from x.property).map (twist p hu i)
  intro x
  obtain ⟨y, hy⟩ := h (F x)
  have hy' (i : Fin (p - 1)) : (p : R) ∣ F x - (G i y) ^ p := by
    have e := map_dvd (G i) hy
    rwa [map_natCast, map_sub, map_pow,
      show G i (F x) = F x from Subtype.ext ((twist p hu i).commutes x.val)] at e
  obtain ⟨b, hb⟩ := scalar p hu y.val
  let s := ∑ i, G i y
  have he : s.val = j b := by
    change (R).val s = _
    unfold s
    rw [map_sum]
    exact hb
  have hi : IsIntegral (S) b := IsIntegral.tower_bot (injective p B)
    (by rw [← he]; exact s.property)
  let z : T := ⟨b, hi⟩
  have hz : F z = s := Subtype.ext he.symm
  obtain ⟨w, hw⟩ := sum_root (fun i ↦ G i y) hy'
  have hw' : j (x - (-z) ^ p).val = (p : E) * w.val := by
    have e := congrArg (R).val hw
    rw [map_mul, map_natCast] at e
    change (R).val (F (x - (-z) ^ p)) = _
    rw [map_sub, map_pow, map_neg, hz]
    exact e
  obtain ⟨v, hv⟩ := hu.dvd (a := (x - (-z) ^ p).val)
  rw [hv, map_mul, map_natCast] at hw'
  have hu' : IsUnit (p : E) := by rw [← map_natCast j]; exact hu.map _
  have hi' : IsIntegral (S) v := IsIntegral.tower_bot (injective p B) (by
    rw [hu'.mul_left_cancel hw']; exact w.property)
  exact ⟨-z, ⟨v, hi'⟩, Subtype.ext hv⟩

end ScottishTwenty.Cyclo
end
