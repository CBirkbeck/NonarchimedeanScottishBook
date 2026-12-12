module

public import TauCeti.RingTheory.Affinoid.Reduction
public import TauCeti.RingTheory.Affinoid.MaximumModulus
public import TauCeti.RingTheory.Affinoid.ValueGroup
public import TauCeti.RingTheory.Affinoid.QuotientNorm

@[expose] public section

/-!
# Problem 11. Uniform control of maximum loci on strict affinoids

For increasing subsets Wₙ of the classical points of a strict affinoid, consider the
power-bounded functions strictly smaller than one off Wₙ. These ideals all contain
the topologically nilpotent ideal and thus stabilise by Grauert–Remmert finiteness.
Rescaling powers shows that the same index works for the maximum loci of arbitrary
functions with positive supremum seminorm.
-/

open TauCeti TauCeti.Huber

namespace ScottishEleven

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

private theorem stabilise_modulo {R : Type*} [CommRing R] (I : Ideal R)
    [IsNoetherianRing (R ⧸ I)] (J : ℕ → Ideal R) (hJ : Monotone J) (hI : ∀ n, I ≤ J n) :
    ∃ N, ∀ n, J n ≤ J N := by
  let q := Ideal.Quotient.mk I
  let F : ℕ →o Ideal (R ⧸ I) := ⟨fun n ↦ (J n).map q, fun _ _ h ↦ Ideal.map_mono (hJ h)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.mpr inferInstance F
  have h (n) : (F n).comap q = J n := by
    change ((J n).map q).comap q = J n
    rw [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot]
    simpa only [q, Ideal.mk_ker] using (show J n ⊔ I = J n from sup_eq_left.mpr (hI n))
  refine ⟨N, fun n ↦ ?_⟩
  rcases le_total n N with hn | hn
  · exact hJ hn
  · rw [← h n, ← h N, hN n hn]

section Normed

variable {R : Type*} [NormedCommRing R] [NormedAlgebra K R]
    [IsUltrametricDist R] [CompleteSpace R]

private def smallOff (hR : IsAffinoidAlgebra K R) (W : Set (MaximalSpectrum R)) :
    Ideal (powerBoundedSubring R) where
  carrier := {f | ∀ x, x ∉ W → pointNorm K x (f : R) < 1}
  zero_mem' := fun x _ ↦ by simp
  add_mem' := fun {f g} hf hg x hx ↦
    (hR.pointNorm_add_le x f g).trans_lt (max_lt (hf x hx) (hg x hx))
  smul_mem' := by
    intro f g hg x hx
    change pointNorm K x ((f : R) * g) < 1
    rw [hR.pointNorm_mul]
    have hf := hR.isPowerBounded_iff_forall_pointNorm_le_one.mp
      (mem_powerBoundedSubring.mp f.property) x
    exact (mul_le_of_le_one_left (pointNorm_nonneg _) hf).trans_lt (hg x hx)

private theorem stabilise_small (hR : IsAffinoidAlgebra K R)
    (W : ℕ → Set (MaximalSpectrum R)) (hW : Monotone W) :
    ∃ N, ∀ n, smallOff hR (W n) ≤ smallOff hR (W N) := by
  have := hR.isNoetherianRing_canonicalReduction
  refine stabilise_modulo (topologicallyNilpotentIdeal R) (fun n ↦ smallOff hR (W n)) ?_ ?_
  · exact fun _ _ h _ hf x hx ↦ hf x (fun h' ↦ hx (hW h h'))
  · exact fun _ _ hf x _ ↦ hR.isTopologicallyNilpotent_iff_forall_pointNorm_lt_one.mp
      (mem_topologicallyNilpotentIdeal.mp hf) x

end Normed

variable {R : Type*} [CommRing R] [Algebra K R]

/-- There is one index N such that any function strictly below its positive
supremum off some Wₙ is already strictly below that supremum off W_N. -/
theorem stabilise_maxima (hR : IsAffinoidAlgebra K R)
    (W : ℕ → Set (MaximalSpectrum R)) (hW : Monotone W) :
    ∃ N, ∀ (f : R), 0 < supSeminorm K f →
      (∃ n, ∀ x, x ∉ W n → pointNorm K x f < supSeminorm K f) →
      ∀ x, x ∉ W N → pointNorm K x f < supSeminorm K f := by
  let := hR.residueNormedCommRing
  let := hR.residueNormedAlgebra
  have := hR.isUltrametricDist_residueNormedCommRing
  have := hR.completeSpace_residueNormedCommRing
  obtain ⟨N, hN⟩ := stabilise_small hR W hW
  refine ⟨N, ?_⟩
  rintro f hf ⟨n, hn⟩ x hx
  obtain ⟨m, hm, h⟩ := hR.exists_supSeminorm_smul_pow_eq_one
  obtain ⟨c, hc⟩ := h f hf
  let g : powerBoundedSubring R := ⟨(c : K) • f ^ m,
    mem_powerBoundedSubring.mpr (hR.isPowerBounded_iff_supSeminorm_le_one.mpr hc.le)⟩
  have hm0 : m ≠ 0 := by omega
  have iff' (y : MaximalSpectrum R) :
      pointNorm K y (g : R) < 1 ↔ pointNorm K y f < supSeminorm K f := by
    change pointNorm K y ((c : K) • f ^ m) < 1 ↔ _
    rw [← hc, y.pointNorm_smul, y.pointNorm_pow, supSeminorm_smul, supSeminorm_pow _ hm0,
      mul_lt_mul_iff_right₀ (norm_pos_iff.mpr c.ne_zero),
      pow_lt_pow_iff_left₀ (pointNorm_nonneg _) hf.le hm0]
  exact (iff' x).mp (hN n (show g ∈ smallOff hR (W n) from
    fun y hy ↦ (iff' y).mpr (hn y hy)) x hx)

end ScottishEleven
