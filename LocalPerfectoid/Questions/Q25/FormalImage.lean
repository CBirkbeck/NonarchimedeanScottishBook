module

public import LocalPerfectoid.Questions.Q25.FormalOrbit

/-! # The reduced special fibre of an arbitrary presentation -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Formal

open Function TauCeti TauCeti.Huber
open scoped NormedField Valued

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    {n : ℕ} (hA : IsAffinoidAlgebra K A) (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)
    (hπ : Surjective π)

local notation "T" => Disc.Tate (Fin n) K
local notation "T°" => powerBoundedSubring T
local notation "P" => MvPolynomial (Fin n) 𝓀[K]
local notation "ρ" => Disc.red (I := Fin n) (K := K)
local notation "Φ" => π.powerBoundedMap isAffinoidAlgebra_tate hA
local notation "r" => Ideal.Quotient.mk (topologicallyNilpotentIdeal A)
local notation "D" => P ⧸ Ideal.radical (initialIdeal π)
local notation "d" => RingHom.comp (Ideal.Quotient.mk (Ideal.radical (initialIdeal π))) ρ

include hπ in
theorem zero_iff (x : T°) : d x = 0 ↔ r (Φ x) = 0 := by
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · rintro ⟨m, hm⟩
    rw [← map_pow] at hm
    obtain ⟨z, hz, he⟩ := (mem_initialIdeal π _).mp hm
    let Z : T° := ⟨z, mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hz.le)⟩
    have hZ : Φ Z = (Φ x) ^ m := by
      rw [← map_pow]
      exact Subtype.ext (by rw [AlgHom.coe_powerBoundedMap, AlgHom.coe_powerBoundedMap]; exact he)
    let hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
    have hrz : r (Φ Z) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr
        (hA.mem_topologicallyNilpotentIdeal_iff_supSeminorm_lt_one.mpr (by
          rw [AlgHom.coe_powerBoundedMap]
          exact (hT.supSeminorm_map_le hA π _).trans_lt
            ((hT.supSeminorm_le_norm _).trans_lt hz)))
    exact IsNilpotent.eq_zero ⟨m, by rw [← map_pow, ← hZ, hrz]⟩
  · intro hx
    apply image_nilpotent hA π hπ
    rw [← π.coe_powerBoundedMap isAffinoidAlgebra_tate hA]
    exact mem_topologicallyNilpotentIdeal.mp (Ideal.Quotient.eq_zero_iff_mem.mp hx)

include hπ in
/-- The polynomial quotient by the radical of the initial ideal maps
finitely and injectively into the canonical reduction. -/
theorem image :
    ∃ q : D →+* CanonicalReduction A, q.Finite ∧ Injective q ∧ ∀ x : T°, q (d x) = r (Φ x) := by
  let g := (r).comp (Φ)
  have hg : RingHom.ker (d) ≤ RingHom.ker g :=
    fun x hx ↦ RingHom.mem_ker.mpr ((zero_iff hA π hπ x).mp (RingHom.mem_ker.mp hx))
  have hd : Surjective (d) := Ideal.Quotient.mk_surjective.comp Disc.red_surj
  let q := (d).liftOfSurjective hd ⟨g, hg⟩
  have he (x : T°) : q (d x) = r (Φ x) :=
    RingHom.liftOfSurjective_comp_apply _ hd ⟨g, hg⟩ x
  refine ⟨q, ?_, ?_, he⟩
  · let hT : IsAffinoidAlgebra K T := isAffinoidAlgebra_tate
    let s := Ideal.Quotient.mk (topologicallyNilpotentIdeal T)
    have hs : RingHom.ker s ≤ RingHom.ker (d) := by
      intro x hx
      apply RingHom.mem_ker.mpr
      apply (zero_iff hA π hπ x).mpr
      have hx' : s x = 0 := RingHom.mem_ker.mp hx
      rw [← π.reductionMap_mk hT hA x]
      exact (congrArg (π.reductionMap hT hA) hx').trans (map_zero _)
    let j := s.liftOfSurjective Ideal.Quotient.mk_surjective ⟨d, hs⟩
    have hcomp : q.comp j = (π.reductionMap hT hA).toRingHom := by
      apply RingHom.ext
      intro x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hj : j (s a) = d a :=
        RingHom.liftOfSurjective_comp_apply _ Ideal.Quotient.mk_surjective ⟨d, hs⟩ _
      exact (congrArg q hj).trans ((he a).trans (π.reductionMap_mk hT hA a).symm)
    apply RingHom.Finite.of_comp_finite (f := j)
    rw [hcomp]
    exact π.finite_reductionMap hT hA (RingHom.isIntegral_of_surjective _ hπ)
  · rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
    intro x hx
    obtain ⟨y, rfl⟩ := hd x
    exact (zero_iff hA π hπ y).mpr ((he y).symm.trans hx)

end ScottishTwentyFive.Eventual.Formal
end
