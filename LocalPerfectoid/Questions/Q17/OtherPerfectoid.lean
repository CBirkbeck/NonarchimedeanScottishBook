module

public import LocalPerfectoid.Questions.Q17.OtherContraction
public import LocalPerfectoid.Shared.ScalarField
public import TauCeti.RingTheory.Perfectoid.PerfectRing

/-!
# Negative answer to Problem 17 for perfectoid rings

Use rational exponents and the coefficient ring K° of a perfect nontrivially
valued field K of characteristic p. A monomial has a p-th root, and the range
of Frobenius is closed for the multiplicative norm. Completion thus gives a
perfect Tate ring. Inverting a nonzero nonunit of K° power-boundedly yields
the required chart.
-/

@[expose] public section
namespace LocalPerfectoid.Maximal
noncomputable section
open TauCeti.Huber TauCeti.Perfectoid UniformSpace
set_option maxHeartbeats 1000000

variable {p : ℕ} [hp : Fact p.Prime]

lemma closed_frob (A : Type) [NormedCommRing A] [NormMulClass A] [NormOneClass A]
    [CompleteSpace A] [CharP A p] :
    IsClosed ((frobenius A p).range : Set A) := by
  apply IsSeqClosed.isClosed
  intro v x hv hx
  choose y hy using fun n => RingHom.mem_range.mp (hv n)
  have hc : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε^p) (pow_pos hε _)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [← hy m, ← hy n, dist_eq_norm, ← map_sub, frobenius_def, norm_pow] at h
    rw [dist_eq_norm, ←pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le hp.out.ne_zero]
    exact h
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine RingHom.mem_range.mpr ⟨u, ?_⟩
  have he : v = fun n => y n ^ p := funext fun n => (hy n).symm
  rw [he] at hx
  exact tendsto_nhds_unique (hu.pow p) hx

section
variable {C : Type} [CommRing C] [IsDomain C]

lemma scalar_inj : Function.Injective (scalar ℚ (C := C)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  by_contra hn
  have h := norm_scalar (Γ := ℚ) hn
  rw [hx,norm_zero] at h
  exact zero_ne_one h

variable [CharP C p] [PerfectRing C p]

lemma series_perfect [CharP (Series ℚ C) p] : PerfectRing (Series ℚ C) p := by
  let F := frobenius (Series ℚ C) p
  let g : polys ℚ C →+* Series ℚ C := Completion.coeRingHom
  let R := F.range.comap g
  have h : polys ℚ C ≤ R.map (polys ℚ C).subtype := by
    apply Subring.closure_le.mpr
    rintro _ ⟨i,a,rfl⟩
    refine ⟨term i a,?_,rfl⟩
    obtain ⟨b,hb⟩ := surjective_frobenius C p a
    rw [frobenius_def] at hb
    have hn : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hi : p • (i / p : ℚ) = i := by rw [nsmul_eq_mul, mul_div_cancel₀ _ hn]
    refine ⟨X (i / p) b,?_⟩
    change (Completion.coeRingHom (term (i / p) b)) ^ p = Completion.coeRingHom (term i a)
    rw [←map_pow]
    apply congrArg
    apply Subtype.ext
    change (HahnSeries.single (i / p) b)^p = HahnSeries.single i a
    rw [HahnSeries.single_pow, hi, hb]
  have hs : ∀ x : polys ℚ C, g x ∈ F.range := by
    intro x
    obtain ⟨y, hy, he⟩ := h x.property
    have hyx : y = x := Subtype.ext he
    exact hyx ▸ (show g y ∈ F.range from hy)
  apply PerfectRing.ofSurjective
  intro x
  exact (closed_frob (p := p) (Series ℚ C)).closure_subset_iff.mpr
    (Set.range_subset_iff.mpr hs) (Completion.denseRange_coe x)

theorem series_perfectoid : IsPerfectoidTateRing p (Series ℚ C) := by
  have : CharP (Series ℚ C) p :=
    ((scalar ℚ).charP_iff (scalar_inj (C := C)) p).mp inferInstance
  have := series_perfect (C := C) (p := p)
  exact IsPerfectoidTateRing.of_perfectRing

end

section
variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]

lemma fails_valuation : FailedContraction (Series ℚ (powerBoundedSubring K)) := by
  obtain ⟨t,ht,ht'⟩ := NormedField.exists_norm_lt_one K
  let u : powerBoundedSubring K :=
    ⟨t,mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one ht'.le)⟩
  have hn : u ≠ 0 := fun h => (norm_pos_iff.mp ht) (congrArg Subtype.val h)
  have hu : ¬ IsUnit u := fun h => ht'.ne (powerBoundedSubring.isUnit_iff_norm_eq_one.mp h)
  apply fails ℚ hn hu
  intro a ha
  have hne : (a : K) ≠ 0 := fun e => ha (Subtype.ext e)
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hne) ht'
  refine ⟨n,powerBoundedSubring.dvd_iff_norm_le.mpr ?_⟩
  rw [Subring.coe_pow,norm_pow]
  exact hn.le

variable [CharP K p] [PerfectRing K p]

lemma perfect_coeff : PerfectRing (powerBoundedSubring K) p := by
  have : CharP (powerBoundedSubring K) p :=
    ((powerBoundedSubring K).subtype.charP_iff (powerBoundedSubring K).subtype_injective p).mpr
      inferInstance
  apply PerfectRing.ofSurjective
  intro x
  obtain ⟨y,hy⟩ := surjective_frobenius K p x.val
  rw [frobenius_def] at hy
  have hb : IsPowerBounded y := IsPowerBounded.of_pow hp.out.ne_zero
    (by rw [hy]; exact mem_powerBoundedSubring.mp x.property)
  refine ⟨⟨y,mem_powerBoundedSubring.mpr hb⟩,Subtype.ext ?_⟩
  rw [frobenius_def,Subring.coe_pow]
  exact hy

end

/-- **Scottish Book 17, perfectoid variant.** In every prime characteristic
there exists a perfectoid Banach Tate domain with a rational localization on
which a maximal ideal contracts to the nonmaximal zero ideal. -/
theorem problem17_perfectoid (p : ℕ) [Fact p.Prime] :
    ∃ (A : Type) (_ : NormedCommRing A) (_ : IsDomain A) (_ : NormMulClass A)
      (_ : IsUltrametricDist A) (_ : CompleteSpace A) (_ : IsTateRing A)
      (_ : CharP A p) (_ : IsPerfectoidTateRing p A), FailedContraction A := by
  obtain ⟨K, _, _, _, _⟩ := Sparse.exists_scalar_field p
  let C := powerBoundedSubring K
  have : CharP C p := (C.subtype.charP_iff C.subtype_injective p).mpr inferInstance
  have : PerfectRing C p := perfect_coeff (p := p) K
  have : CharP (Series ℚ C) p :=
    ((scalar ℚ).charP_iff (scalar_inj (C := C)) p).mp inferInstance
  exact ⟨Series ℚ C,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,inferInstance,series_perfectoid,fails_valuation K⟩

end
end LocalPerfectoid.Maximal
