module
public import LocalPerfectoid.Questions.Q20.TailSwan

/-! # The ordinary reduced special fibre and the uniformity issue -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tail
open TauCeti.Perfectoid Kummer Function

abbrev Special (p : ℕ) (T : Type) [CommRing T] :=
  T ⧸ (Ideal.span {(p : T)}).radical

variable {p : ℕ} [hp : Fact p.Prime] {S T : Type} [CommRing S] [CommRing T] [Algebra S T]

theorem special_iff [Algebra.IsIntegral S T] (hs : ∀ a : S, ∃ b : S, (p : S) ∣ a - b ^ p) :
    SwanSeminormal (Special p T) ↔ ∀ x : T, ∃ (y : T) (m : ℕ), (p : T) ∣ (x - y ^ p) ^ m := by
  let Q := Special p T
  let f : T →+* Q := Ideal.Quotient.mk _
  have : IsReduced Q := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have hz : (p : Q) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.mem_span_singleton_self _))
  have iff (x y : T) : f x = (f y) ^ p ↔ ∃ m : ℕ, (p : T) ∣ (x - y ^ p) ^ m := by
    rw [← map_pow]
    exact Ideal.Quotient.eq.trans (exists_congr fun _ ↦ Ideal.mem_span_singleton)
  constructor
  · intro h x
    obtain ⟨z, hz⟩ := reduced_roots hz f Ideal.Quotient.mk_surjective hs h (f x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    exact ⟨y, (iff x y).mp hz.symm⟩
  · intro h
    apply reduced_swan hz
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, hy⟩ := h x
    exact ⟨f y, ((iff x y).mpr hy).symm⟩

theorem special_product_iff (D : Data p S) [Algebra.IsIntegral (ℕ → S) (ℕ → T)]
    {B : Type} [CommRing B] [Algebra T B] [IsIntegrallyClosedIn T B] (hB : IsUnit (p : B)) :
    SwanSeminormal (Special p (ℕ → T)) ↔ ∀ x : T, ∃ y : T, (p : T) ∣ x - y ^ p := by
  rw [special_iff (pi_roots D.surj)]
  constructor
  · intro h
    apply uniform D (algebraMap S T) hB
    intro z
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨y, m, v, hv⟩ := h x
    refine ⟨red p y, ?_⟩
    rw [← map_pow]
    apply Eq.symm
    apply Ideal.Quotient.eq.mpr
    refine ⟨m, 0, fun n _ ↦ ?_⟩
    exact ⟨v n, congrFun hv n⟩
  · intro h x
    obtain ⟨y, hy⟩ := pi_roots h x
    exact ⟨y, 1, by rwa [pow_one]⟩

end ScottishTwenty.Tail
end
