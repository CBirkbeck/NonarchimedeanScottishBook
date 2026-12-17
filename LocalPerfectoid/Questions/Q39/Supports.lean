module
public import LocalPerfectoid.Questions.Q39.Affinoid
public import LocalPerfectoid.Questions.Q39.Pointwise
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-! # Separating the isolated minimal primes of an affinoid

The separation is algebraic and works before reduction. The resulting
idempotent belongs to the ring of power-bounded elements. Vanishing on
the two complementary summands can be tested after independent refinements.
-/

@[expose] public section
noncomputable section

namespace ScottishThirtyNine.Charts

variable {R α : Type*} [CommRing R] [Finite α] {f : α → R} {k : ℕ} {π : R} {x y : Charts.H f k}

theorem Vanishes.add (hx : Vanishes f π x) (hy : Vanishes f π y) : Vanishes f π (x + y) := by
  let z : Bool → Charts.H f k := fun i ↦ if i then y else x
  have hz : ∀ i, Vanishes f π (z i) := by
    rintro (_ | _)
    · exact hx
    · exact hy
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := collect f (fun _ ↦ k) z hz
  refine ⟨κ, hκ, hne, h, hh, ?_⟩
  rw [map_add]
  exact (congrArg₂ (· + ·) (he false) (he true)).trans (zero_add _)

theorem Vanishes.smul (hx : Vanishes f π x) (a : R) : Vanishes f π (a • x) := by
  obtain ⟨κ, hκ, hne, h, hh, he⟩ := hx
  refine ⟨κ, hκ, hne, h, hh, ?_⟩
  rw [map_smul, he, smul_zero]

theorem vanishes_iff_parts (e : R) :
    Vanishes f π x ↔ Vanishes f π (e • x) ∧ Vanishes f π ((1 - e) • x) := by
  refine ⟨fun h ↦ ⟨h.smul _, h.smul _⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  simpa only [← add_smul, add_sub_cancel, one_smul] using h.add h'

namespace Affinoid

/-- The open and closed union of the zero-dimensional irreducible
components of a Noetherian spectrum, with no reducedness assumption. -/
theorem exists_isolated_idempotent (B : Type*) [CommRing B] [IsNoetherianRing B] :
    ∃ e : B, IsIdempotentElem e ∧ ∀ p ∈ minimalPrimes B,
      (p.IsMaximal → 1 - e ∈ p) ∧ (¬ p.IsMaximal → e ∈ p) := by
  classical
  let s := (minimalPrimes.finite_of_isNoetherianRing B).toFinset
  let I : Ideal B := ⨅ p ∈ s.filter (fun p ↦ p.IsMaximal), p
  let J : Ideal B := ⨅ p ∈ s.filter (fun p ↦ ¬ p.IsMaximal), p
  have hs (p : Ideal B) : p ∈ s ↔ p ∈ minimalPrimes B :=
    (minimalPrimes.finite_of_isNoetherianRing B).mem_toFinset
  have hI (p) (hp : p ∈ minimalPrimes B) (hm : p.IsMaximal) : I ≤ p :=
    iInf₂_le p (Finset.mem_filter.mpr ⟨(hs p).mpr hp, hm⟩)
  have hJ (p) (hp : p ∈ minimalPrimes B) (hm : ¬ p.IsMaximal) : J ≤ p :=
    iInf₂_le p (Finset.mem_filter.mpr ⟨(hs p).mpr hp, hm⟩)
  have hc : I ⊔ J = ⊤ := by
    refine Ideal.iInf_sup_eq_top (J := fun p ↦ p) fun p hp ↦ ?_
    refine Ideal.sup_iInf_eq_top (J := fun q ↦ q) fun q hq ↦ ?_
    obtain ⟨hp, hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hq, hn⟩ := Finset.mem_filter.mp hq
    by_contra h
    have hqp : q ≤ p := (hm.eq_of_le h le_sup_left).symm ▸ le_sup_right
    have hpq : p ≤ q := ((hs p).mp hp).2 ((hs q).mp hq).1 hqp
    exact hn ((le_antisymm hpq hqp) ▸ hm)
  have hr : I * J ≤ nilradical B := by
    change I * J ≤ (⊥ : Ideal B).radical
    rw [← Ideal.sInf_minimalPrimes]
    refine Ideal.mul_le_inf.trans (le_sInf fun p hp ↦ ?_)
    by_cases hm : p.IsMaximal
    · exact inf_le_left.trans (hI p hp hm)
    · exact inf_le_right.trans (hJ p hp hm)
  obtain ⟨n, hn⟩ := IsNoetherianRing.isNilpotent_nilradical B
  have htop : I ^ (n + 1) ⊔ J ^ (n + 1) = ⊤ := Ideal.pow_sup_pow_eq_top hc
  have h1 : (1 : B) ∈ I ^ (n + 1) ⊔ J ^ (n + 1) := by rw [htop]; exact Submodule.mem_top
  obtain ⟨x, hx, e, he, hxe⟩ := Submodule.mem_sup.mp h1
  have hz : x * e = 0 := by
    have hm := Ideal.mul_mem_mul hx he
    rw [← mul_pow] at hm
    have hpow : (I * J) ^ (n + 1) ≤ nilradical B ^ (n + 1) := pow_le_pow_left hr _
    have ht := hpow hm
    rw [pow_succ, hn, zero_mul, Ideal.zero_eq_bot] at ht
    exact Ideal.mem_bot.mp ht
  refine ⟨e, ?_, fun p hp ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩⟩
  · have h := congrArg (· * e) hxe
    rw [add_mul, hz, zero_add, one_mul] at h
    exact h
  · rw [← hxe, add_sub_cancel_right]
    exact hI p hp hm (Ideal.pow_le_self (Nat.succ_ne_zero n) hx)
  · exact hJ p hp hm (Ideal.pow_le_self (Nat.succ_ne_zero n) he)

open TauCeti.Huber

/-- The same projector in the integral ring of the affinoid. -/
theorem exists_isolated_powerBounded (B : Type*) [CommRing B] [IsNoetherianRing B]
    [TopologicalSpace B] [NonarchimedeanAddGroup B] [SeparatelyContinuousMul B] :
    ∃ e : powerBoundedSubring B, IsIdempotentElem e ∧ ∀ p ∈ minimalPrimes B,
      (p.IsMaximal → 1 - (e : B) ∈ p) ∧ (¬ p.IsMaximal → (e : B) ∈ p) := by
  obtain ⟨e, he, hp⟩ := exists_isolated_idempotent B
  have hb : e ∈ powerBoundedSubring B := by
    refine mem_powerBoundedSubring.mpr (isPowerBounded_iff.mpr
      ((isBounded_finite ((Set.finite_singleton e).insert 1)).subset ?_))
    rintro _ ⟨n, rfl⟩
    cases n with
    | zero => simp
    | succ n => simp [he.pow_succ_eq n]
  exact ⟨⟨e, hb⟩, isIdempotentElem_iff.mpr (Subtype.ext he.eq), hp⟩

end Affinoid

end ScottishThirtyNine.Charts
end
