module

public import LocalPerfectoid.Questions.Q25.FormalImage
public import TauCeti.RingTheory.UniversallyJapanese

/-! # Testing Frobenius on a finite equivariant subalgebra -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti

section Finite

variable {D E : Type} [CommRing D] [CommRing E] [IsNoetherianRing D]
    (u : D →+* D) (v : E →+* E) (q : D →+* E) (hq : q.Finite) (hi : Injective q)
    (hc : ∀ x, q (u x) = v (q x)) (p : ℕ) [Fact p.Prime] [CharP E p]

include hq hi hc in
/-- Frobenius surjectivity on stationary colimits descends along a finite
injective equivariant homomorphism, using uniform height of the source. -/
theorem finite_descent (h : Surjective (fun x : Tower v ↦ x ^ p)) :
    Surjective (fun x : Tower u ↦ x ^ p) := by
  obtain ⟨e, he⟩ := finite_height q hq p
  rw [surjective_power_iff]
  intro x
  obtain ⟨m, z, hz⟩ := deep_iterate p v h (q x) (e + 1)
  have hx : q ((u ^ m) x) = z ^ (p ^ (e + 1)) := by
    rw [← hz]
    clear hz
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [pow_succ', pow_succ' v]
      exact (hc _).trans (congrArg v ih)
  obtain ⟨a, ha⟩ := he z (e + 1) ⟨_, hx⟩
  exact ⟨m, a, hi (by rw [hx, map_pow, ha, ← pow_mul, pow_succ])⟩

include hq hi hc in
theorem finite_iff [Nontrivial E] [IsReduced E] [Ring.IsNagata E] :
    Surjective (fun x : Tower u ↦ x ^ p) ↔ Surjective (fun x : Tower v ↦ x ^ p) :=
  ⟨integral_ascent u v q hc p hq.to_isIntegral, finite_descent u v q hq hi hc p⟩

end Finite

section Polynomial

variable {k : Type} [Field k] {n : ℕ}
local notation "P" => MvPolynomial (Fin n) k

variable (J : Ideal (MvPolynomial (Fin n) k)) (u : MvPolynomial (Fin n) k →ₐ[k] MvPolynomial
  (Fin n) k) (hu : ∀ x ∈ J, u x ∈ J)

/-- Polynomial dynamics on the reduction of the given special fibre. -/
def reducedMap : (P ⧸ J.radical) →ₐ[k] (P ⧸ J.radical) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ k J.radical).comp u) fun x hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (by
      obtain ⟨m, hm⟩ := hx
      exact ⟨m, by rw [← map_pow]; exact hu _ hm⟩)

theorem reducedMap_mk (a : P) :
    reducedMap J u hu (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (u a) := rfl

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The bounded test using just an ordinary polynomial endomorphism and
its invariant ideal. Only the reduced quotient enters the generic fields. -/
def polynomialCondition : Prop :=
  letI := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k (P ⧸ J.radical)
  ∀ [Nontrivial (P ⧸ J.radical)], Test (reducedMap J u hu) p

omit [Fact p.Prime] in
theorem reducedQuotient : IsReduced (P ⧸ J.radical) := by
  constructor
  intro x hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨m, hm⟩ := hx
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem] at hm
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.radical_isRadical _ ⟨m, hm⟩)

theorem polynomialCondition_iff [Nontrivial (P ⧸ J.radical)] [PerfectRing k p] :
    polynomialCondition J u hu p ↔
      Surjective (fun x : Tower (reducedMap J u hu).toRingHom ↦ x ^ p) := by
  have := TauCeti.Ring.IsUniversallyJapanese.isNagata_of_finiteType k (P ⧸ J.radical)
  have := reducedQuotient J
  exact ⟨fun h ↦ (test_iff _ _).mp (h), fun h _ ↦ (test_iff _ _).mpr h⟩

end Polynomial
end ScottishTwentyFive.Eventual.Formal
end
