module
public import LocalPerfectoid.Questions.Q20.Evaluation
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import TauCeti.RingTheory.IntegralClosure.ExtendAlgHom

/-! # Swan descent from equality at geometric points -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Descent

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
local notation "j" => algebraMap A B

/-- Vanishing on the geometric fibre gives radical membership after
clearing a denominator from the complement of the prime. -/
private theorem clear_geometric (q : Ideal A) [q.IsPrime] (z : B)
    (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : B →+* K) (r : q.ResidueField →+* K),
      (∀ a : A, f (j a) = r (algebraMap A q.ResidueField a)) → f z = 0) :
    ∃ t : A, t ∉ q ∧ j t * z ∈ (q.map j).radical := by
  let M := q.primeCompl.map j
  let R := Localization M
  let i := algebraMap B R
  have hz : i z ∈ ((q.map j).map i).radical := by
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    rintro Q ⟨hQ, hQp⟩
    let K := AlgebraicClosure Q.ResidueField
    let k := algebraMap Q.ResidueField K
    let u := k.comp (algebraMap R Q.ResidueField)
    let f := u.comp i
    have hl : q ≤ RingHom.ker (f.comp j) := by
      intro a ha
      have hm : i (j a) ∈ Q := hQ (Ideal.mem_map_of_mem i (Ideal.mem_map_of_mem j ha))
      change k (algebraMap R Q.ResidueField (i (j a))) = 0
      rw [Ideal.algebraMap_residueField_eq_zero.mpr hm, map_zero]
    have hu : q.primeCompl ≤ (IsUnit.submonoid K).comap (f.comp j) := by
      intro a ha
      have hm : j a ∈ M := Submonoid.mem_map.mpr ⟨a, ha, rfl⟩
      exact (IsLocalization.map_units R (⟨j a, hm⟩ : M)).map u
    let r := Ideal.ResidueField.lift q (f.comp j) hl hu
    have he := h K f r (fun a ↦ (Ideal.ResidueField.lift_algebraMap q _ hl hu a).symm)
    exact Ideal.algebraMap_residueField_eq_zero.mp (k.injective (he.trans (map_zero k).symm))
  obtain ⟨n, hn⟩ := hz
  unfold i at hn
  rw [← map_pow, IsLocalization.algebraMap_mem_map_algebraMap_iff M R] at hn
  obtain ⟨m, hm, he⟩ := hn
  obtain ⟨t, ht, rfl⟩ := Submonoid.mem_map.mp hm
  refine ⟨t, ht, n + 1, ?_⟩
  rw [mul_pow, pow_succ (j t), pow_succ' z, mul_mul_mul_comm]
  exact Ideal.mul_mem_left _ _ he

variable [Algebra.IsIntegral A B] (hi : Function.Injective (algebraMap A B))
    (b : B) (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (f g : B →+* K),
      f.comp (algebraMap A B) = g.comp (algebraMap A B) → f b = g b)

include hi h in
theorem scalar_of_geometric (q : Ideal A) [hq : q.IsPrime] [PerfectField q.ResidueField] :
    ScalarFibre q b := by
  let k := q.ResidueField
  let L := AlgebraicClosure k
  let r := algebraMap A k
  let i := algebraMap k L
  obtain ⟨φ, hφ⟩ := (j).exists_ringHom_comp_eq_of_isIntegral (i.comp r)
    (fun _ ↦ Algebra.IsIntegral.isIntegral _)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  have hbase (a : A) : φ (j a) = i (r a) := DFunLike.congr_fun hφ a
  have hv : φ b ∈ Set.range i := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := k) (K := L) _).mpr
    intro σ
    apply h L (σ.toRingHom.comp φ) φ
    refine RingHom.ext fun a ↦ ?_
    change σ (φ (j a)) = φ (j a)
    rw [hbase]
    exact σ.commutes _
  obtain ⟨v, hv⟩ := hv
  obtain ⟨a, s, hs, he⟩ := IsFractionRing.div_surjective (A ⧸ q) v
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective s
  have hs' : s ∉ q := fun hh ↦ nonZeroDivisors.ne_zero hs (Ideal.Quotient.eq_zero_iff_mem.mpr hh)
  change r a / r s = v at he
  have hsz : r s ≠ 0 := Ideal.algebraMap_residueField_eq_zero.not.mpr hs'
  have hzero : φ (j s * b - j a) = 0 := by
    rw [map_sub, map_mul, hbase, hbase, ← hv, ← map_mul, mul_comm (r s),
      ← (div_eq_iff hsz).mp he, sub_self]
  have hin : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : B →+* K) (u : k →+* K),
      (∀ a, f (j a) = u (r a)) → f (j s * b - j a) = 0 := by
    intro K _ _ f u hu
    let := u.toAlgebra
    let e : L →ₐ[k] K := IsAlgClosed.lift
    let g := e.toRingHom.comp φ
    have heq (a : A) : f (j a) = g (j a) := by
      change f (j a) = e (φ (j a))
      rw [hu, hbase]
      exact (e.commutes _).symm
    have hz : g (j s * b - j a) = 0 := (congrArg e hzero).trans (map_zero e)
    rw [map_sub, map_mul] at hz
    rw [map_sub, map_mul, heq, heq, h K f g (RingHom.ext heq)]
    exact hz
  obtain ⟨t, ht, hh⟩ := clear_geometric q (j s * b - j a) hin
  refine ⟨t * s, t * a, fun h ↦ (hq.mem_or_mem h).elim ht hs', ?_⟩
  rw [map_mul, map_mul, mul_assoc, ← mul_sub]
  exact hh

/-- An element constant on all geometric fibres of an integral faithful
algebra descends to a Swan-seminormal base with perfect residue fields. -/
theorem geometric [IsReduced B] (hi : Function.Injective j) (hs : SwanSeminormal A)
    (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    (b : B) (h : ∀ (K : Type) [Field K] [IsAlgClosed K] (f g : B →+* K),
      f.comp j = g.comp j → f b = g b) : ∃ a, j a = b := by
  apply integral_descent hi hs b
  intro q hq
  have := hf q
  exact scalar_of_geometric hi b h q

end ScottishTwenty.Descent
end
