module
public import LocalPerfectoid.Questions.Q39.RadiusIntrinsic
public import TauCeti.RingTheory.Affinoid.FunctionAlgebra

/-! # Detecting nilpotents coefficientwise after strictification

Bounded maps into complete ultrametric fields extend term by term, and
the target Laurent series algebra has a power-multiplicative norm even
when the weights meet the value group. The closed points of a strict
affinoid containing the coefficients then detect nilpotence.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic
open TauCeti TauCeti.Huber ScottishThirtyTwo.Laurent UniformSpace

variable {B : Type} [NormedCommRing B] [IsUltrametricDist B] [CompleteSpace B]
    {I : Submodule ℚ ℝ}

private theorem coeff_extend {D : Type} [NormedCommRing D] [IsUltrametricDist D]
    [CompleteSpace D] {f : B →+* D} (hf : Bdd f) (i : I) (x : Series B I) :
    coeff i (extend I hf x) = f (coeff i x) := by
  have hC : Continuous f :=
    AddMonoidHomClass.continuous_of_bound _ hf.choose hf.choose_spec.2
  have hd : Continuous (coeff (A := D) i) := AddMonoidHom.continuous_extension _ _
  have hb : Continuous (coeff (A := B) i) := AddMonoidHom.continuous_extension _ _
  refine Completion.induction_on x (isClosed_eq (hd.comp (extend_cont I hf)) (hC.comp hb)) ?_
  intro y
  rw [extend,Completion.extensionHom_coe,RingHom.comp_apply,Completion.coeRingHom_apply,
    coeff_coe,coeff_coe]
  rfl

/-- Coefficients of a nilpotent Laurent series vanish at every bounded
homomorphism to a complete ultrametric field. -/
theorem nilpotent_coeff_field {L : Type} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {f : B →+* L} (hf : Bdd f) {x : Series B I} (hx : IsNilpotent x)
    (i : I) : f (coeff i x) = 0 := by
  have hh (i : I) (n : ℕ) (_ : 0 < n) : ‖Z L i ^ n‖ = ‖Z L i‖ ^ n := by
    rw [← (expansion (A := L) I).nsmul]
    simp [Z,norm_term,nsmul_eq_mul,Real.exp_natCast_mul]
  have hpow := ((expansion (A := L) I).norm_and_expansion
    (fun a n _ ↦ norm_pow a n) hh).1
  have hz : extend I hf x = 0 := by
    obtain ⟨n,h⟩ := hx.map (extend I hf)
    have e : ‖extend I hf x ^ n.succ‖ = ‖extend I hf x‖ ^ n.succ :=
      hpow (extend I hf x) (Nat.succ_pos n)
    rw [pow_succ,h,zero_mul,norm_zero] at e
    exact norm_eq_zero.mp (eq_zero_of_pow_eq_zero e.symm)
  rw [←coeff_extend hf,hz,map_zero]

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

private theorem field_zero {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
    (f : B →+* E) (hf : ∀ b, spectralNorm K E (f b) ≤ ‖b‖)
    {x : Series B I} (hx : IsNilpotent x) (i : I) : f (coeff i x) = 0 := by
  let := TauCeti.spectralNormedField K E
  let := TauCeti.spectralNormedAlgebra K E
  have : IsUltrametricDist E := TauCeti.isUltrametricDist_spectralNormedField K E
  have : CompleteSpace E := FiniteDimensional.completeSpace K E
  have hb : Bdd f := by
    refine ⟨1,zero_le_one,fun b ↦ ?_⟩
    rw [one_mul,TauCeti.norm_spectralNormedField]
    exact hf b
  exact nilpotent_coeff_field hb hx i

/-- Nilpotent Laurent series over a ring with an isometric inclusion
into a strict affinoid have nilpotent coefficients. -/
theorem nilpotent_coeff {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] {D : Type} [NormedCommRing D] [IsUltrametricDist D] [CompleteSpace D]
    [NormedAlgebra K D] (hD : IsAffinoidAlgebra K D)
    (g : B →+* D) (hg : ∀ b, ‖g b‖ = ‖b‖) {x : Series B I} (hx : IsNilpotent x)
    (i : I) : IsNilpotent (coeff i x) := by
  suffices H : IsNilpotent (g (coeff i x)) by
    obtain ⟨n,hn⟩ := H
    exact ⟨n, norm_eq_zero.mp (by rw [←hg,map_pow,hn,norm_zero])⟩
  rw [←hD.supSeminorm_eq_zero_iff,hD.supSeminorm_eq_zero_iff_forall_mem]
  intro m
  let E := D ⧸ m.asIdeal
  let := Ideal.Quotient.field m.asIdeal
  have : FiniteDimensional K E := hD.finite_quotient_of_isMaximal m.asIdeal
  let f : B →+* E := (Ideal.Quotient.mk m.asIdeal).comp g
  have hf (b : B) : spectralNorm K E (f b) ≤ ‖b‖ := by
    have he := pointNorm_eq_spectralNorm (ψ := Ideal.Quotient.mkₐ K m.asIdeal) (x := m)
      (fun _ h ↦ RingHom.mem_ker.mpr (Ideal.Quotient.eq_zero_iff_mem.mpr h)) (g b)
    exact he.ge.trans ((hD.pointNorm_le_norm m (g b)).trans_eq (hg b))
  exact Ideal.Quotient.eq_zero_iff_mem.mp (field_zero f hf hx i)

end ScottishThirtyNine.Charts.Intrinsic
end
