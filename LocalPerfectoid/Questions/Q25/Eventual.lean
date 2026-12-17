module

public import LocalPerfectoid.Questions.Q25.Paths
public import TauCeti.Analysis.Normed.Group.Quotient

/-! # The reduced eventual image of an affinoid endomorphism

Take the inverse image of the nilradical under an iterate. These ideals
stabilise by noetherianity. The endomorphism on the resulting quotient is
injective, and a finite map stays finite. A power-bounded class need not
have a power-bounded representative; instead every representative becomes
power-bounded after applying that iterate to it.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual

open Function TauCeti TauCeti.Huber

section Ring

variable {K A : Type} [Field K] [CommRing A] [Algebra K A]
    (f : A →ₐ[K] A) (n : ℕ)

/-- Equations of the reduced image after `n` steps. -/
def equations : Ideal A := (nilradical A).comap (f ^ n).toRingHom

theorem mem (x : A) : x ∈ equations f n ↔ IsNilpotent ((f ^ n) x) :=
  mem_nilradical

theorem mem_succ (x : A) : x ∈ equations f (n + 1) ↔ f x ∈ equations f n := by
  rw [mem, mem, pow_succ]
  rfl

theorem increasing : Monotone (equations f) := by
  apply monotone_nat_of_le_succ
  intro m x hx
  rw [mem, pow_succ']
  exact ((mem f m x).mp hx).map f

/-- One equality in the ascending chain suffices. -/
theorem stabilizes [IsNoetherianRing A] :
    ∃ n : ℕ, equations f n = equations f (n + 1) := by
  obtain ⟨m, hm⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian A A) ⟨equations f, increasing f⟩
  exact ⟨m, hm _ (Nat.le_succ _)⟩

abbrev Q := A ⧸ equations f n

theorem reduced : IsReduced (Q f n) := by
  constructor
  intro x hx
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨e, he⟩ := hx
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, mem, map_pow] at he
  obtain ⟨d, hd⟩ := he
  rw [Ideal.Quotient.eq_zero_iff_mem, mem]
  exact ⟨e * d, by rw [pow_mul, hd]⟩

theorem nontrivial [Nontrivial A] : Nontrivial (Q f n) := by
  refine ⟨1, 0, fun h ↦ ?_⟩
  have hm : (1 : A) ∈ equations f n := Ideal.Quotient.eq_zero_iff_mem.mp
    (show Ideal.Quotient.mk (equations f n) 1 = 0 by rw [map_one]; exact h)
  rw [mem, map_one] at hm
  obtain ⟨e, he⟩ := hm
  rw [one_pow] at he
  exact one_ne_zero he

/-- Self-map on the reduced image. -/
def next : Q f n →ₐ[K] Q f n :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp f) fun x hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr ((mem_succ f n x).mp
      (increasing f (Nat.le_succ _) hx))

theorem next_mk (a : A) :
    next f n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ (f a) := rfl

theorem finite (hf : f.Finite) : (next f n).Finite :=
  AlgHom.Finite.of_comp_finite (f := Ideal.Quotient.mkₐ K (equations f n))
    ((AlgHom.Finite.of_surjective _ (Ideal.Quotient.mkₐ_surjective K _)).comp hf)

theorem injective (hn : equations f n = equations f (n + 1)) :
    Injective (next f n) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦ ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [next_mk, Ideal.Quotient.eq_zero_iff_mem, ← mem_succ, ← hn] at hx
  exact Ideal.Quotient.eq_zero_iff_mem.mpr hx

/-- The iterate factors through the reduced image with values in the
reduction of the original ring. -/
def back : Q f n →ₐ[K] (A ⧸ nilradical A) :=
  Ideal.Quotient.liftₐ _ ((Ideal.Quotient.mkₐ K _).comp (f ^ n)) fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr hx

theorem back_mk (a : A) :
    back f n (Ideal.Quotient.mk _ a) = Ideal.Quotient.mk _ ((f ^ n) a) := rfl

theorem pow_apply (x : A) : (f.toRingHom ^ n) x = (f ^ n) x := by
  rw [RingHom.coe_pow, AlgHom.coe_pow]
  rfl

end Ring

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (n : ℕ)

omit [IsUltrametricDist A] [CompleteSpace A] in
include hA in
/-- The exact sup seminorm comparison needed for plus rings. -/
theorem sup_iterate_le (x : A) :
    supSeminorm K ((f ^ n) x) ≤ supSeminorm K (Ideal.Quotient.mk (equations f n) x) := by
  rw [← supSeminorm_mk_nilradical, ← back_mk]
  exact (hA.quotient _).supSeminorm_map_le (hA.quotient _) _ _

include hA in
theorem bounded_iterate [IsClosed (equations f n : Set A)] (x : A)
    (hx : Ideal.Quotient.mk (equations f n) x ∈ powerBoundedSubring (Q f n)) :
    (f.toRingHom ^ n) x ∈ powerBoundedSubring A := by
  rw [pow_apply, mem_powerBoundedSubring, hA.isPowerBounded_iff_supSeminorm_le_one]
  rw [mem_powerBoundedSubring, (hA.quotient _).isPowerBounded_iff_supSeminorm_le_one] at hx
  exact (sup_iterate_le hA f n x).trans hx

end ScottishTwentyFive.Eventual
end
