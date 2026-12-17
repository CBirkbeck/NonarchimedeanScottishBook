module

public import LocalPerfectoid.Questions.Q25.PowerDenom

/-! # Integral denominators from a comparison of generic ranks -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti

variable {R S : Type} [CommRing R] [CommRing S] {I : Type} [Fintype I] (φ : R →+* S)

/-- Independence over the integral domain R can be checked without
constructing either fraction field. -/
def Independent (t : I → S) : Prop :=
  ∀ c : I → R, ∑ i, φ (c i) * t i = 0 → ∀ i, c i = 0

theorem clear_one (hd : ∀ w : Option I → S, ¬ Independent φ w)
    (v : I → S) (hv : Independent φ v) (x : S) :
    ∃ b : R, b ≠ 0 ∧ ∃ a : I → R, ∑ i, φ (a i) * v i = φ b * x := by
  have he := hd (fun i ↦ i.elim x v)
  unfold Independent at he
  push Not at he
  obtain ⟨c, hc, i, hi⟩ := he
  have h : φ (c none) * x + ∑ i, φ (c (some i)) * v i = 0 := by
    rw [Fintype.sum_option] at hc
    exact hc
  have hne : c none ≠ 0 := by
    intro hz
    rw [hz, map_zero, zero_mul, zero_add] at h
    cases i with
    | none => exact hi hz
    | some i => exact hi (hv _ h i)
  refine ⟨-c none, neg_ne_zero.mpr hne, fun i ↦ c (some i), ?_⟩
  rw [map_neg, neg_mul]
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

theorem clear_all [IsDomain R] (hf : φ.Finite) (hd : ∀ w : Option I → S, ¬ Independent φ w)
    (v : I → S) (hv : Independent φ v) :
    ∃ b : R, b ≠ 0 ∧ ∀ x : S, ∃ a : I → R, ∑ i, φ (a i) * v i = φ b * x := by
  classical
  obtain ⟨m, z, hz⟩ := EqualChar.generators_aux φ hf
  choose h hn c hc using fun j ↦ clear_one φ hd v hv (z j)
  let b := ∏ j, h j
  have hb (j) : h j ∣ b := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  choose u hu using hb
  refine ⟨b, Finset.prod_ne_zero_iff.mpr (fun j _ ↦ hn j), fun x ↦ ?_⟩
  obtain ⟨a, ha⟩ := hz x
  refine ⟨fun i ↦ ∑ j, (a j * u j) * c j i, ?_⟩
  simp only [map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [Finset.sum_comm, ← ha, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum, ← Finset.mul_sum, hc, hu j, map_mul]
  ring

end ScottishTwentyFive.Eventual.Stable
end
