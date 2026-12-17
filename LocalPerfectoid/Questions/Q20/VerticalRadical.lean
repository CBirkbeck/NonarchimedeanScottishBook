module
public import LocalPerfectoid.Questions.Q20.TateVertical
public import LocalPerfectoid.Questions.Q20.CommonRoots

/-! # Radical extension of primes on the characteristic p locus -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content

open TauCeti TauCeti.Huber TauCeti.Perfectoid

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

variable [CommRing B] [Algebra A B]
local notation "j" => algebraMap A B
local notation "I" => Ideal.radical (Ideal.span {(p : B)})

theorem vertical_radical (hs : SwanSeminormal B)
    (hpow : ∀ x : B, ∃ y : B, y ^ p - x ∈ I)
    (q : Ideal A) [hq : q.IsPrime] (hpq : (p : A) ∈ q) :
    (q.map j).IsRadical := by
  have hi : I ≤ q.map j := by
    rintro x ⟨n, hn⟩
    obtain ⟨a, ha, b, hb⟩ := divide_tate hs q hpq (Nat.succ_pos n)
      ((Ideal.mem_span_singleton.mp hn).trans (pow_dvd_pow x (Nat.le_succ n)))
    exact hb ▸ (q.map j).mul_mem_right b (Ideal.mem_map_of_mem _ ha)
  let T := B ⧸ I
  let r := Ideal.Quotient.mk (I)
  rcases subsingleton_or_nontrivial T with h | h
  · exact fun x _ ↦ hi (Ideal.Quotient.eq_zero_iff_mem.mp (Subsingleton.elim (r x) 0))
  have : IsReduced T := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have : CharP T p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
    rw [← map_natCast r]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.le_radical (Ideal.mem_span_singleton_self _)))
  have hroot (x : B) (hx : x ∈ Ideal.span (j '' (q : Set A))) :
      ∃ y ∈ q.map j, r y ^ p = r x := by
    induction hx using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨t, ht, ht'⟩ := tate_deep (p := p) a 1
      have htq : t ∈ q := hq.isRadical.radical_le_iff.mpr
        ((Ideal.span_singleton_le_iff_mem _).mpr ha) ht
      refine ⟨j t, Ideal.mem_map_of_mem _ htq, ?_⟩
      rw [pow_one, ← map_pow] at ht'
      have he := Ideal.map_radical_le j (Ideal.mem_map_of_mem _ (Ideal.Quotient.eq.mp ht'))
      rw [Ideal.map_span, Set.image_singleton, map_natCast, map_sub, map_pow] at he
      rw [← map_pow]
      exact Ideal.Quotient.eq.mpr he
    | zero => exact ⟨0, Ideal.zero_mem _, by rw [map_zero, zero_pow hp.out.ne_zero]⟩
    | add x y _ _ hx hy =>
      obtain ⟨u, hu, eu⟩ := hx
      obtain ⟨v, hv, ev⟩ := hy
      exact ⟨u + v, Ideal.add_mem _ hu hv, by rw [map_add, add_pow_char, eu, ev, map_add]⟩
    | smul a x _ hx =>
      obtain ⟨u, hu, eu⟩ := hx
      obtain ⟨v, hv⟩ := hpow a
      have ev : r v ^ p = r a := by rw [← map_pow]; exact Ideal.Quotient.eq.mpr hv
      exact ⟨v * u, Ideal.mul_mem_left _ _ hu, by
        rw [smul_eq_mul, map_mul, mul_pow, ev, eu, map_mul]⟩
  refine (Ideal.isRadical_iff_pow_one_lt p hp.out.one_lt).mpr ?_
  intro x hx
  obtain ⟨u, hu, he⟩ := hroot _ hx
  rw [map_pow] at he
  have hux : r u = r x := frobenius_inj T p he
  exact sub_sub_cancel u x ▸ (q.map j).sub_mem hu (hi (Ideal.Quotient.eq.mp hux))

end ScottishTwenty.Content
end
