module
public import LocalPerfectoid.Questions.Q20.Kummer
public import LocalPerfectoid.Questions.Q20.ResidualSwan
public import TauCeti.RingTheory.Perfectoid.Integral.Glueing
import LocalPerfectoid.Questions.Q20.FiniteEnvelope
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent

/-! # Swan seminormality and the torsion-free decomposition -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid

/-- Compatibility of the two roots is automatic when the overlap is reduced. -/
theorem swan_pullback {A B C : Type} [CommRing A] [CommRing B] [CommRing C] [IsReduced C]
    (f : A →+* C) (g : B →+* C) (hA : SwanSeminormal A) (hB : SwanSeminormal B) :
    SwanSeminormal (f.pullback g) := by
  intro x y h
  have h' : x.val ^ 3 = y.val ^ 2 := congrArg Subtype.val h
  obtain ⟨a, ha₂, ha₃⟩ := hA x.val.1 y.val.1 (congrArg Prod.fst h')
  obtain ⟨b, hb₂, hb₃⟩ := hB x.val.2 y.val.2 (congrArg Prod.snd h')
  have he : f a = g b := by
    apply Solvable.swan_unique
    · rw [← map_pow, ← map_pow, ha₂, hb₂]
      exact x.property
    · rw [← map_pow, ← map_pow, ha₃, hb₃]
      exact y.property
  exact ⟨⟨(a, b), he⟩, Subtype.ext (Prod.ext ha₂ hb₂), Subtype.ext (Prod.ext ha₃ hb₃)⟩

theorem swan_of_equiv {A B : Type} [CommRing A] [CommRing B] (e : A ≃+* B)
    (hB : SwanSeminormal B) : SwanSeminormal A := by
  intro x y h
  obtain ⟨z, h₂, h₃⟩ := hB (e x) (e y) (by rw [← map_pow, ← map_pow, h])
  exact ⟨e.symm z, e.injective (by rw [map_pow, e.apply_symm_apply, h₂]),
    e.injective (by rw [map_pow, e.apply_symm_apply, h₃])⟩

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A] [IsIntegralPerfectoid p A]

/-- A reduced quotient in characteristic p inherits surjective Frobenius. -/
theorem swan_radical (I : Ideal A) (h : (p : A) ∈ I.radical) :
    SwanSeminormal (A ⧸ I.radical) := by
  have hz : (p : A ⧸ I.radical) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk I.radical)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr h
  have : IsReduced (A ⧸ I.radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  apply Tail.reduced_swan hz
  intro x
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨b, hb⟩ := IsIntegralPerfectoid.exists_natCast_dvd_sub_pow (p := p) a
  refine ⟨Ideal.Quotient.mk I.radical b, Eq.symm ?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq.mpr (Ideal.mem_of_dvd _ hb h)

/-- It suffices to establish Swan seminormality on integral perfectoid rings
where p is a nonzero divisor. -/
theorem swan_glue
    (h : ∀ (S : Type) [CommRing S] [IsIntegralPerfectoid p S],
      (p : S) ∈ nonZeroDivisors S → SwanSeminormal S) :
    SwanSeminormal A := by
  obtain ⟨D⟩ := Kummer.data_of_integral p A
  let π := D.t 1
  have hπ : π ^ p ∣ (p : A) := by
    rw [D.base, show π ^ p = D.t 0 from D.roots 0]
    exact dvd_mul_left _ _
  have ht : (p : A) ∣ π ^ p := by
    rw [D.base, show π ^ p = D.t 0 from D.roots 0]
    exact ⟨↑D.e⁻¹, by rw [mul_comm D.e.val, mul_assoc, Units.mul_inv, mul_one]⟩
  have : IsAdicComplete (Ideal.span {π} ^ p) A := by
    rw [Ideal.span_singleton_pow]
    exact IsAdicComplete.span_singleton_of_dvd ht
  have : IsAdicComplete (Ideal.span {π}) A := IsAdicComplete.of_pow hp.out.ne_zero
  let T := Submodule.torsion' A A (Submonoid.powers π)
  have : IsIntegralPerfectoid p (A ⧸ T) := isIntegralPerfectoid_quotient_torsion'_powers hπ
  have hreg : (p : A ⧸ T) ∈ nonZeroDivisors (A ⧸ T) := by
    rw [← map_natCast (Ideal.Quotient.mk T), D.base, ← D.roots 0, map_mul, map_pow]
    exact mul_mem ((D.e.isUnit.map _).mem_nonZeroDivisors)
      (pow_mem (Submodule.mk_mem_nonZeroDivisors_quotient_torsion'_powers π) p)
  have : IsReduced ((A ⧸ T) ⧸ (Ideal.span {Ideal.Quotient.mk T π}).radical) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  apply swan_of_equiv (IsIntegralPerfectoid.quotientTorsion'PullbackEquiv p hπ)
  apply swan_pullback _ _ (h (A ⧸ T) hreg)
  exact swan_radical (p := p) _ (Ideal.le_radical
    (Ideal.mem_span_singleton.mpr ((dvd_pow_self π hp.out.ne_zero).trans hπ)))

end ScottishTwenty.Content
end
