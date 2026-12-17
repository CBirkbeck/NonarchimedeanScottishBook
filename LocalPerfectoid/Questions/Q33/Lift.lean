module
public import LocalPerfectoid.Questions.Q33.Chart

/-! # Lifting a rational cover with control on all numerators

Choose a cutoff exponent large enough to absorb each numerator ideal, then
increase the exponents on the covering pieces to ensure covering upstairs.
Products with the initial chart preserve control.
-/

@[expose] public section
namespace ScottishThirtyThree
open TopologicalSpace TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
open scoped Classical

variable {A C : Type} [CommRing A] [TopologicalSpace A] [CommRing C] [TopologicalSpace C]
  (P : PairOfDefinition A) (Q : PairOfDefinition C) (e : A →+* C)
  {Ap : Subring A} {Cp : Subring C} {t : C}

private theorem cut_control (hQ : t ∈ Q.idealImage 1) {T : Finset A} {n : ℕ}
    (hn : ∀ d ∈ P.idealImage n, d ∈ Ideal.span (T : Set A)) :
    Controlled P Q e T (cutNum e t n T) := by
  have hpow (m : ℕ) : t ^ m ∈ Q.idealImage m := by
    induction m with
    | zero =>
      rw [pow_zero]
      exact (Q.mem_idealImage 0).mpr ⟨1, by simp, rfl⟩
    | succ m ih =>
      rw [pow_succ]
      exact Q.mul_mem_idealImage_add ih hQ
  intro y hy
  rcases Finset.mem_insert.mp hy with rfl | hy
  · exact ⟨n, 1, t ^ n, by simp, hpow n, fun d hd ↦ by simpa using hn d hd⟩
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
  exact ⟨0, a, 1, (one_mul _).symm, by simpa only [pow_zero] using hpow 0,
    fun d _ ↦ Ideal.mul_mem_left _ d (Ideal.subset_span ha)⟩

private theorem late_cuts (ht : IsPseudoUniformizer t) (hQ : t ∈ Q.idealImage 1)
    {T : Finset A} {s : A} (hs : s ∈ T) (hT : IsOpen (Ideal.span (T : Set A) : Set A)) :
    ∃ r : ℕ, ∀ n ≥ r, Nonempty (Chart P Q e (spaBasicOpen Ap T s)
      (spaBasicOpen Cp (cutNum e t n T) (e s))) := by
  obtain ⟨r, -, hr⟩ := P.hasBasis_nhds_zero.mem_iff.mp
    (hT.mem_nhds (Ideal.span (T : Set A)).zero_mem)
  refine ⟨r, fun n hn ↦ ⟨⟨T, cutNum e t n T, s, hT, cut_open e ht n T,
    rfl, rfl, ?_, cut_control P Q e hQ (fun d hd ↦ hr (P.idealImage_anti hn hd)), hs⟩⟩⟩
  exact fun a ha ↦ Finset.mem_insert_of_mem (Finset.mem_image_of_mem e ha)

variable [IsTopologicalRing A] [IsTopologicalRing C]

private theorem with_den {W : Opens (spa Ap)} (hW : W ∈ spaRationalOpens Ap) :
    ∃ T : Finset A, ∃ s ∈ T, IsOpen (Ideal.span (T : Set A) : Set A) ∧
      W = spaBasicOpen Ap T s := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hW
  refine ⟨insert s T, s, Finset.mem_insert_self _ _, ?_, ?_⟩
  · exact AddSubgroup.isOpen_mono
      (H₁ := (Ideal.span (T : Set A)).toAddSubgroup)
      (H₂ := (Ideal.span (↑(insert s T) : Set A)).toAddSubgroup)
      (Ideal.span_mono (by simp)) hT
  · ext y
    simp only [SetLike.mem_coe, mem_spaBasicOpen, rationalSubset_insert_self]

/-- A cover by ambient rational opens lifts to a cover whose members and
covered open all have paired rational presentations with controlled numerators. -/
theorem chart_cover (hc : Continuous e) (hp : ∀ a ∈ Ap, e a ∈ Cp)
    (ht : IsPseudoUniformizer t) (hQ : t ∈ Q.idealImage 1)
    {W : Opens (spa Ap)} {ι : Type*} {U : ι → Opens (spa Ap)}
    (hW : W ∈ spaRationalOpens Ap) (hU : ∀ i, U i ∈ spaRationalOpens Ap)
    (hcov : ⨆ i, U i = W) :
    ∃ (Z : Opens (spa Cp)) (V : ι → Opens (spa Cp)), (⨆ i, V i = Z) ∧
      Nonempty (Chart P Q e W Z) ∧ ∀ i, Nonempty (Chart P Q e (U i) (V i)) := by
  let : IsHuberRing C := ⟨⟨Q⟩⟩
  obtain ⟨T₀, s₀, hs₀, hT₀, rfl⟩ := with_den hW
  choose T s hs hT he using fun i ↦ with_den (hU i)
  obtain rfl : U = fun i ↦ spaBasicOpen Ap (T i) (s i) := funext he
  obtain ⟨r₀, hr₀⟩ := late_cuts (Ap := Ap) (Cp := Cp) P Q e ht hQ hs₀ hT₀
  choose r hr using fun i ↦ late_cuts (Ap := Ap) (Cp := Cp) P Q e ht hQ (hs i) (hT i)
  obtain ⟨n, hn, hZ⟩ := cut_cover_inter hc hp ht T₀ s₀ r₀ T s hcov.ge r
  obtain ⟨c⟩ := hr₀ r₀ le_rfl
  refine ⟨_, _, hZ.symm, ⟨c⟩, fun i ↦ ?_⟩
  obtain ⟨d⟩ := hr i (n i) (hn i)
  have hi : spaBasicOpen Ap (T i) (s i) ≤ spaBasicOpen Ap T₀ s₀ :=
    (le_iSup (fun i ↦ spaBasicOpen Ap (T i) (s i)) i).trans_eq hcov
  simpa only [inf_eq_right.mpr hi] using Nonempty.intro (c.inf d)

end ScottishThirtyThree
