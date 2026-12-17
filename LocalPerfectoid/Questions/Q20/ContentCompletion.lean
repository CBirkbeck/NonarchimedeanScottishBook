module
public import LocalPerfectoid.Questions.Q20.ContentRoot
public import LocalPerfectoid.Questions.Q20.CriticalContent
public import LocalPerfectoid.Questions.Q20.TameSum
public import LocalPerfectoid.Questions.Q20.CompletionCriterion

/-! # A monogenic integral lattice with split derivative -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti TauCeti.Perfectoid TauCeti.Huber Polynomial Function Kummer

variable {p : ℕ} [hp : Fact p.Prime] {S U B : Type} [CommRing S] [Nontrivial S]
    [IsIntegralPerfectoid p S] [CommRing U] [Algebra S U] [CommRing B]
    [Algebra U B] [IsIntegrallyClosedIn U B]
    (D : Separation.Wild.Scale p S) (hB : IsUnit (algebraMap U B (algebraMap S U (D.t 0))))
      (hs : SwanSeminormal U) {F : S[X]}
    (e : AdjoinRoot F ≃ₐ[S] U) (hF : F.Monic) (hdeg : 0 < F.degree)

include hB hs e hF hdeg in
omit [IsIntegrallyClosedIn U B] in
lemma factor_unit {R : Type} [CommRing R] [Algebra S R] (hpR : algebraMap S R (D.t 0) = 0)
    (r : AdjoinRoot F →ₐ[S] R) (a : S) (ha : F.derivative.eval a = 0) :
    IsUnit (r (AdjoinRoot.mk F (X - C a))) := by
  have hv : IsUnit (algebraMap S R (F.eval a)) := by
    by_contra h
    obtain ⟨q, hq, hq'⟩ := Ideal.exists_le_maximal _ (mt Ideal.span_singleton_eq_top.mp h)
    have he : D.t 0 ∈ q.comap (algebraMap S R) := by
      rw [Ideal.mem_comap, hpR]
      exact q.zero_mem
    exact critical D hB hs e hF hdeg a (by rw [ha]; exact Ideal.zero_mem _) _ he
      (hq' (Ideal.mem_span_singleton_self _))
  have he := congrArg (AdjoinRoot.mk F) (X_sub_C_mul_divByMonic_eq_sub_modByMonic F a)
  rw [map_mul, map_sub (AdjoinRoot.mk F) F _, AdjoinRoot.mk_self, modByMonic_X_sub_C_eq_C_eval,
    AdjoinRoot.mk_C, zero_sub] at he
  have he' := congrArg r he
  rw [map_mul, map_neg] at he'
  apply isUnit_of_dvd_unit _ hv.neg
  rw [← AlgHom.commutes r]
  exact ⟨_, he'.symm⟩

include hB hs e hF hdeg in
omit [IsIntegrallyClosedIn U B] in
theorem lattice {ι : Type} [Fintype ι] (a : ι → S) (c : S) (hc : IsUnit c)
    (hd : F.derivative = C c * ∏ i, (X - C (a i))) :
    ∀ x : U, ∃ y, algebraMap S U (D.t 0) ∣ x - y ^ p := by
  let I := Ideal.span {algebraMap S U (D.t 0)}
  let f := Ideal.Quotient.mkₐ S I
  let r := f.comp e.toAlgHom
  have hr : Surjective r := (Ideal.Quotient.mkₐ_surjective S I).comp e.surjective
  have ht : algebraMap S (U ⧸ I) (D.t 0) = 0 := by
    rw [← AlgHom.commutes f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  have hz : (p : U ⧸ I) = 0 := by
    have hh := _root_.map_dvd (algebraMap S (U ⧸ I)) D.dvd
    rwa [ht, map_natCast, zero_dvd_iff] at hh
  intro x
  cases subsingleton_or_nontrivial (U ⧸ I) with
  | inl hv => exact ⟨0, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hv.elim _ _))⟩
  | inr hv =>
    have : CharP (U ⧸ I) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
    have hu : IsUnit (r (AdjoinRoot.mk F F.derivative)) := by
      rw [hd, map_mul, map_mul, map_prod, map_prod]
      refine IsUnit.mul ((hc.map (AdjoinRoot.of F)).map r) (IsUnit.prod_univ_iff.mpr fun i ↦ ?_)
      apply factor_unit D hB hs e hF hdeg ht
      rw [hd, eval_mul, eval_prod, Finset.prod_eq_zero (Finset.mem_univ i) (by simp), mul_zero]
    obtain ⟨D⟩ := data_of_integral p S
    obtain ⟨b, hb⟩ := simple_roots r hr hF D.surj hu (f x)
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mkₐ_surjective S I b
    rw [← map_pow] at hb
    exact ⟨y, Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp hb.symm)⟩

section
variable {A : Type} [CommRing A] [Nontrivial A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [IsPerfectoidTateRing p A] [Algebra A B] [Algebra.IsIntegral A B]
local notation "S₀" => powerBoundedSubring A

/-- The ring of integral elements is monogenic with split derivative.
The degree may be arbitrary and no solvability condition occurs. -/
theorem perfectoid (hs : SwanSeminormal B)
    {P : Polynomial (S₀)} (e : AdjoinRoot P ≃ₐ[(S₀)] plus A B) (hP : P.Monic)
    (hdeg : 0 < P.degree) {ι : Type} [Fintype ι] (a : ι → S₀) (c : S₀) (hc : IsUnit c)
    (hd : P.derivative = C c * ∏ i, (X - C (a i)))
    (w : S₀) (hw : IsPseudoUniformizer (w : A)) : PerfectoidCompletion B w p hw := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let D : Separation.Wild.Scale p (S₀) :=
    ⟨π.rootPB, π.rootPB_succ_pow, (dvd_pow_self _ hp.out.ne_zero).trans (π.rootPB_pow_dvd 0)⟩
  have hB : IsUnit (algebraMap (plus A B) B (parameter B (D.t 0))) := by
    change IsUnit (algebraMap A B (π.rootPB 0).val)
    rw [π.coe_rootPB]
    exact π.isPseudoUniformizer_root_zero.isUnit.map _
  apply completion_of_surjective B w hw (π.rootPB 1)
    (by rw [π.coe_rootPB]; exact π.isPseudoUniformizer_root _) (π.rootPB_pow_dvd _)
  rw [parameter, ← map_pow, π.rootPB_succ_pow]
  exact lattice D hB (Tame.swan_plus hs) e hP hdeg a c hc hd
end

end ScottishTwenty.Content
end
