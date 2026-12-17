module
public import LocalPerfectoid.Questions.Q20.ListCover
public import LocalPerfectoid.Questions.Q20.OneRoot
public import LocalPerfectoid.Questions.Q20.FlatTower

/-! # Simultaneous André covers by adjoining one root at a time -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open Function Polynomial TauCeti
open scoped nonZeroDivisors

variable {p : ℕ} [hp : Fact p.Prime] (H : OneRoot p)
   {R : Type} [CommRing R] {π : R} (hr : π ∈ R⁰) (hd : π ^ p ∣ (p : R))
   (hf : Bijective (frobeniusModPow p hd)) (u : ℕ → R)
   (hu : ∀ n, u (n + 1) ^ p = u n) (hu₀ : u 0 = π)

include H hr hd hf u hu hu₀

private theorem OneRoot.empty :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S), FlatAt π S ∧
      algebraMap R S π ∈ S⁰ ∧ IsAdicComplete (Ideal.span {algebraMap R S π}) S ∧
      (∃ h : (algebraMap R S π) ^ p ∣ (p : S), Bijective (frobeniusModPow p h)) := by
  rcases subsingleton_or_nontrivial R with h | h
  · exact ⟨R, inferInstance, Algebra.id R, FlatAt.of_faithfullyFlat π R, hr, inferInstance, hd, hf⟩
  · obtain ⟨S, c, a, h₁, h₂, h₃, h₄, _⟩ := H R π hr hd hf u hu hu₀ X monic_X (by simp)
    exact ⟨S, c, a, h₁, h₂, h₃, h₄⟩

theorem OneRoot.splits (F : R[X]) (hF : F.Monic) :
    ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S), FlatAt π S ∧
      algebraMap R S π ∈ S⁰ ∧ IsAdicComplete (Ideal.span {algebraMap R S π}) S ∧
      (∃ h : (algebraMap R S π) ^ p ∣ (p : S), Bijective (frobeniusModPow p h)) ∧
      (F.map (algebraMap R S)).Splits := by
  suffices ∀ n, F.natDegree ≤ n →
      ∃ (S : Type) (_ : CommRing S) (_ : Algebra R S), FlatAt π S ∧
        algebraMap R S π ∈ S⁰ ∧ IsAdicComplete (Ideal.span {algebraMap R S π}) S ∧
        (∃ h : (algebraMap R S π) ^ p ∣ (p : S), Bijective (frobeniusModPow p h)) ∧
        (F.map (algebraMap R S)).Splits from this _ le_rfl
  intro n
  induction n using Nat.strong_induction_on generalizing R with
  | ind n ih =>
    intro hn
    by_cases hpos : 0 < F.natDegree
    · obtain ⟨S, c, a, h₁, h₂, h₃, ⟨hs, hfs⟩, x, hx⟩ := H R π hr hd hf u hu hu₀ F hF hpos
      let i := algebraMap R S
      let G := F.map i /ₘ (X - C x)
      have he : (X - C x) * G = F.map i := by
        apply mul_divByMonic_eq_iff_isRoot.mpr
        rw [IsRoot.def, eval_map]
        exact hx
      have hg : G.Monic := (monic_X_sub_C x).of_mul_monic_left (by rw [he]; exact hF.map _)
      have hlt : G.natDegree < n := by
        rcases subsingleton_or_nontrivial S with h | h
        · rw [show G = 0 from Subsingleton.elim _ _, natDegree_zero]
          exact hpos.trans_le hn
        · unfold G
          rw [natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]
          exact lt_of_le_of_lt (Nat.sub_le_sub_right natDegree_map_le _)
            (lt_of_lt_of_le (Nat.sub_lt hpos (by decide)) hn)
      obtain ⟨T, c', a', h₄, h₅, h₆, h₇, h₈⟩ := ih _ hlt h₂ hs hfs (fun n ↦ i (u n))
        (fun n ↦ by rw [← map_pow, hu]) (by rw [hu₀]) G hg le_rfl
      let : Algebra R T := ((algebraMap S T).comp i).toAlgebra
      let : IsScalarTower R S T := .of_algebraMap_eq fun _ ↦ rfl
      refine ⟨T, c', inferInstance, h₁.trans h₄, h₅, h₆, h₇, ?_⟩
      change (F.map ((algebraMap S T).comp i)).Splits
      rw [← map_map, ← he, Polynomial.map_mul]
      exact ((Splits.X_sub_C x).map _).mul h₈
    · obtain ⟨S, c, a, h₁, h₂, h₃, h₄⟩ := H.empty hr hd hf u hu hu₀
      exact ⟨S, c, a, h₁, h₂, h₃, h₄,
        (Splits.of_natDegree_eq_zero (Nat.eq_zero_of_not_pos hpos)).map _⟩

omit hr hd hf u hu hu₀ in
theorem OneRoot.listCover : ListCover p := by
  classical
  intro R _ π hr hd hf u hu hu₀ F
  induction F using Finset.induction_on with
  | empty =>
    intro _
    obtain ⟨S, c, a, h₁, h₂, h₃, h₄⟩ := H.empty hr hd hf u hu hu₀
    exact ⟨S, c, a, h₁, h₂, h₃, h₄, by simp⟩
  | @insert F s _ ih =>
    intro hF
    obtain ⟨S, c, a, h₁, h₂, h₃, ⟨hs, hfs⟩, hprev⟩ :=
      ih (fun f hf ↦ hF f (Finset.mem_insert_of_mem hf))
    let i := algebraMap R S
    obtain ⟨T, c', a', h₄, h₅, h₆, h₇, h₈⟩ :=
      H.splits h₂ hs hfs (fun n ↦ i (u n))
        (fun n ↦ by rw [← map_pow, hu]) (by rw [hu₀])
        (F.map i) ((hF _ (Finset.mem_insert_self _ _)).map _)
    let : Algebra R T := ((algebraMap S T).comp i).toAlgebra
    let : IsScalarTower R S T := .of_algebraMap_eq fun _ ↦ rfl
    refine ⟨T, c', inferInstance, h₁.trans h₄, h₅, h₆, h₇, ?_⟩
    intro f h
    change (f.map ((algebraMap S T).comp i)).Splits
    rw [← map_map]
    rcases Finset.mem_insert.mp h with rfl | hh
    · exact h₈
    · exact (hprev _ hh).map _

end ScottishTwenty.Purity
end
