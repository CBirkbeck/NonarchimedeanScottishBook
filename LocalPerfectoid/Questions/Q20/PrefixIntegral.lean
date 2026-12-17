module
public import LocalPerfectoid.Questions.Q20.LaurentTensorCut
public import LocalPerfectoid.Questions.Q20.LaurentTransfer

/-! # Extending an integral splitting over the preceding shells -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber

variable {E F : ℕ → Type} [∀ i, CommRing (E i)] [∀ i, CommRing (F i)]
    [∀ i, TopologicalSpace (E i)] [∀ i, IsTopologicalRing (E i)]
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i)
    {i : ℕ} {S : Type} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S]
    [IsTateRing S] (part : ∀ j, j ≤ i → S →+* E j)
    (hc : ∀ j h, Continuous (part j h))
    (hm : ∀ j (h : j < i) x, L j (part j h.le x) = R j (part (j + 1) h x))

include hc hm in
theorem extend_prefix_integral {x : S} {y : E (i + 1)} {z : F i}
    (hx : IsPowerBounded x) (hy : IsPowerBounded y)
    (he : L i (part i le_rfl x) - R i y = z) :
    ∃ a : ∀ j, E j, (∀ j, IsPowerBounded (a j)) ∧
      (∀ j, i + 1 < j → a j = 0) ∧ (∀ j, j < i → L j (a j) - R j (a (j + 1)) = 0) ∧
      L i (a i) - R i (a (i + 1)) = z := by
  let a (j) : E j := if h : j ≤ i then part j h x else if hj : j = i + 1 then hj.symm ▸ y else 0
  have ha (j) (h : j ≤ i) : a j = part j h x := by simp only [a, h, dite_true]
  have hb : a (i + 1) = y := by simp [a]
  have hz (j) (hj : i + 1 < j) : a j = 0 := by
    simp [a, show ¬ j ≤ i by omega, hj.ne']
  refine ⟨a, ?_, hz, ?_, ?_⟩
  · intro j
    rcases le_or_gt j i with hj | hj
    · rw [ha j hj]
      exact hx.map_of_isTateRing (hc j hj).continuousAt
    rcases eq_or_lt_of_le (show i + 1 ≤ j from hj) with h | h
    · rw [← h, hb]
      exact hy
    rw [hz j h]
    exact isPowerBounded_zero
  · intro j hj
    rw [ha j hj.le, ha (j + 1) hj, hm j hj, sub_self]
  · rw [ha i le_rfl, hb, he]

end ScottishTwenty.Shell
end
