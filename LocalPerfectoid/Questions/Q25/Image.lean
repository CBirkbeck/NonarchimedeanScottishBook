module

public import LocalPerfectoid.Questions.Q25.EventualPaths

/-! # Passing a perfectoid affinoid limit through the reduced image

The same complete Huber pair works before and after passage to the
reduced image of any iterate. In particular both the plus ring and the
density requirement are preserved. -/

@[expose] public section
noncomputable section

namespace ScottishTwentyFive.Eventual

open Function Topology TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [NormedCommRing A] [NormedAlgebra K A] [IsUltrametricDist A] [CompleteSpace A]
    (hA : IsAffinoidAlgebra K A) (f : A →ₐ[K] A) (n : ℕ)
    (p : ℕ) [Fact p.Prime]

local notation "J" => equations f n
local notation "α" => Ideal.Quotient.mk (equations f n)
local notation "g" => AlgHom.toRingHom (next f n)

omit [IsUltrametricDist K] [CompleteSpace K] [IsUltrametricDist A] [CompleteSpace A] in
theorem iterated {B : Type} [CommRing B] (j : ℕ → A →+* B)
    (ht : ∀ i x, j (i + 1) (f x) = j i x) (i : ℕ) (x : A) :
    j (i + n) ((f.toRingHom ^ n) x) = j i x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', ← Nat.add_assoc]
    exact (ht (i + n) _).trans ih

include hA in
theorem image_iff :
    letI := hA.isClosed_ideal J
    AffinoidLimit f.toRingHom p ↔ AffinoidLimit g p := by
  let := hA.isClosed_ideal J
  let := IsTateRing.of_normedAlgebra K A
  obtain ⟨H, hH⟩ := paths hA f n
  constructor
  · rintro ⟨B, _, _, _, _, _, _, _, S, j, hB, hS, hc, hp, ht, hd, E, hE⟩
    have := IsPerfectoidTateRing.isReduced p (R := B)
    have hz (i : ℕ) (x : A) (hx : x ∈ J) : j i x = 0 := by
      rw [← iterated f n j ht i x, pow_apply]
      exact (((mem f n x).mp hx).map (j (i + n))).eq_zero
    let k (i : ℕ) := Ideal.Quotient.lift J (j i) (hz i)
    have hk (i : ℕ) (x : A) : k i (α x) = j i x := Ideal.Quotient.lift_mk _ _ _
    refine ⟨B, _, _, _, _, _, _, _, S, k, hB, hS, ?_, ?_, ?_, ?_, E.trans H.symm, ?_⟩
    · intro i
      apply (show IsQuotientMap α from isQuotientMap_quotient_mk').continuous_iff.mpr
      exact hc i
    · intro i y hy
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      rw [hk, ← iterated f n j ht i x]
      exact hp _ _ (bounded_iterate hA f n x hy)
    · intro i y
      obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact (hk _ (f x)).trans ((ht i x).trans (hk i x).symm)
    · refine hd.mono ?_
      intro x hx
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨i, α y, hk _ _⟩
    · intro x i
      apply (isEmbedding_comap_quotientMk J).injective
      rw [← hH, Homeomorph.trans_apply, Homeomorph.apply_symm_apply, hE, comap_comap]
      exact congrArg (comap · x.val) (RingHom.ext (hk i)).symm
  · rintro ⟨B, _, _, _, _, _, _, _, S, j, hB, hS, hc, hp, ht, hd, E, hE⟩
    refine ⟨B, _, _, _, _, _, _, _, S, fun i ↦ (j i).comp α, hB, hS,
      fun i ↦ (hc i).comp continuous_quotient_mk',
      fun i a ha ↦ hp i _ (bounded_mk f n a ha), fun i a ↦ ht i (α a), ?_, E.trans H, ?_⟩
    · refine hd.mono ?_
      intro x hx
      obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hx
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩
    · intro x i
      rw [Homeomorph.trans_apply, hH, hE, comap_comap]

end ScottishTwentyFive.Eventual
end
