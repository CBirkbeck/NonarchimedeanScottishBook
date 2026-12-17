module
public import LocalPerfectoid.Questions.Q20.ScalarContent
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.Polynomial.FieldDivision

/-! # Critical values of a monogenic Swan lattice -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Content
open TauCeti.Perfectoid Polynomial

variable {S : Type} [CommRing S] {F : S[X]}
local notation "T" => AdjoinRoot F
local notation "j" => algebraMap S (AdjoinRoot F)
local notation "u" => AdjoinRoot.root F

private lemma top_coeff [Nontrivial S] (hF : F.Monic) (hdeg : 0 < F.degree) (a : S) :
    ∃ l : T →ₗ[S] S, l (AdjoinRoot.mk F (F /ₘ (X - C a))) = 1 := by
  let P := F /ₘ (X - C a)
  refine ⟨(lcoeff S (F.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hF), ?_⟩
  have hlt : P.degree < F.degree :=
    degree_divByMonic_lt F (X - C a) hF.ne_zero
      (by rw [degree_X_sub_C]; exact zero_lt_one)
  rw [LinearMap.comp_apply, AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hF).mpr hlt,
    lcoeff_apply]
  have hn : 0 < F.natDegree := natDegree_pos_iff_degree_pos.mpr hdeg
  have hz : P.coeff F.natDegree = 0 := coeff_eq_zero_of_degree_lt
    (hlt.trans_le degree_le_natDegree)
  rw [coeff_divByMonic_X_sub_C_rec, Nat.sub_add_cancel hn, hz, mul_zero, add_zero]
  exact hF

private lemma eqs (a : S) :
    (u - j a) * AdjoinRoot.mk F (F /ₘ (X - C a)) = -j (F.eval a) ∧
    AdjoinRoot.mk F (F /ₘ (X - C a)) = j (F.derivative.eval a) +
      (u - j a) * AdjoinRoot.mk F ((F /ₘ (X - C a)) /ₘ (X - C a)) := by
  have hx (P : S[X]) : (u - j a) * AdjoinRoot.mk F (P /ₘ (X - C a)) =
      AdjoinRoot.mk F P - j (P.eval a) := by
    have he := congrArg (AdjoinRoot.mk F) (X_sub_C_mul_divByMonic_eq_sub_modByMonic P a)
    rw [modByMonic_X_sub_C_eq_C_eval, map_mul, map_sub, map_sub, AdjoinRoot.mk_X,
      AdjoinRoot.mk_C, AdjoinRoot.mk_C] at he
    exact he
  refine ⟨by rw [hx, AdjoinRoot.mk_self, zero_sub], ?_⟩
  have h := congrArg (Polynomial.eval a)
    (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative F a)
  rw [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h
  rw [hx, h, add_sub_cancel]

private lemma critical_radical (a : S)
    (ha : F.derivative.eval a ∈ (Ideal.span {F.eval a}).radical) :
    AdjoinRoot.mk F (F /ₘ (X - C a)) ∈ (Ideal.span {j (F.eval a)}).radical := by
  let V := AdjoinRoot.mk F (F /ₘ (X - C a))
  let W := AdjoinRoot.mk F ((F /ₘ (X - C a)) /ₘ (X - C a))
  let I := (Ideal.span {j (F.eval a)}).radical
  obtain ⟨n, hn⟩ := ha
  have hd : j (F.derivative.eval a) ∈ I := by
    refine ⟨n, Ideal.mem_span_singleton.mpr ?_⟩
    rw [← map_pow]
    exact map_dvd j (Ideal.mem_span_singleton.mp hn)
  have h₁ : j (F.eval a) ∈ I := Ideal.le_radical (Ideal.mem_span_singleton_self _)
  have he : V ^ 2 = V * j (F.derivative.eval a) - j (F.eval a) * W := by
    have hv : V = j (F.derivative.eval a) + (u - j a) * W := (eqs a).2
    have hm : (u - j a) * V = -j (F.eval a) := (eqs a).1
    calc
      V ^ 2 = V * (j (F.derivative.eval a) + (u - j a) * W) := by rw [← hv, sq]
      _ = _ := by rw [mul_add, ← mul_assoc V, mul_comm V (u - j a), hm, neg_mul, sub_eq_add_neg]
  apply Ideal.mem_radical_of_pow_mem (m := 2)
  change V ^ 2 ∈ I
  rw [he]
  exact I.sub_mem (I.mul_mem_left _ hd) (I.mul_mem_right _ h₁)

variable {p : ℕ} [hp : Fact p.Prime] [IsIntegralPerfectoid p S]
    {U B : Type} [CommRing U] [Algebra S U] [CommRing B] [Algebra U B] [IsIntegrallyClosedIn U B]
    (D : Separation.Wild.Scale p S) (hB : IsUnit (algebraMap U B (algebraMap S U (D.t 0))))
      (hs : SwanSeminormal U)

omit [IsIntegrallyClosedIn U B] in
include hB hs in
/-- A critical value cannot vanish on the special fibre. -/
theorem critical [Nontrivial S] (e : AdjoinRoot F ≃ₐ[S] U) (hF : F.Monic) (hdeg : 0 < F.degree)
    (a : S)
    (ha : F.derivative.eval a ∈ (Ideal.span {F.eval a}).radical)
    (q : Ideal S) [q.IsPrime] (hpq : D.t 0 ∈ q) : F.eval a ∉ q := by
  obtain ⟨l, hl⟩ := top_coeff hF hdeg a
  intro h
  obtain ⟨n, hn⟩ := critical_radical a ha
  have hh := map_dvd e (Ideal.mem_span_singleton.mp hn)
  rw [map_pow, AlgEquiv.commutes] at hh
  have h' := principal_at D hB hs q hpq (l.comp e.symm.toLinearMap) _ h _
    ⟨n, Ideal.mem_span_singleton.mpr hh⟩
  rw [LinearMap.comp_apply, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply, hl] at h'
  exact (inferInstance : q.IsPrime).ne_top (q.eq_top_iff_one.mpr h')

end ScottishTwenty.Content
end
