module
public import LocalPerfectoid.Questions.Q20.ReducedAction
public import LocalPerfectoid.Questions.Q20.ProductOrbit

/-! # Reduction after quotient base change in the finite invariant case -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function MulSemiringAction

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]

variable [SMulCommClass G A B] [Algebra.IsInvariant A B G] [Module.Finite A B]
    (hi : Injective (algebraMap A B)) (I : Ideal A)
local notation "J" => Ideal.radical (Ideal.map (algebraMap A B) I)
local notation "T" => B ⧸ (J)
local notation "S" => A ⧸ I

include hi in
omit [Fintype G] [Algebra.IsInvariant A B G] [SMulCommClass G A B] in
lemma reduced_injective [IsReduced (S)] (a : A)
    (ha : algebraMap A B a ∈ (J)) : Ideal.Quotient.mk I a = 0 := by
  apply SwanAscent.faithful
  funext Q
  have : Q.val.IsPrime := Q.property
  let L := AlgebraicClosure Q.val.ResidueField
  let k := algebraMap Q.val.ResidueField L
  let ψ := k.comp (algebraMap (S) Q.val.ResidueField)
  let q := Ideal.Quotient.mk I
  obtain ⟨χ, hχ⟩ := (algebraMap A B).exists_ringHom_comp_eq_of_isIntegral
    (ψ.comp q) (fun _ ↦ Algebra.IsIntegral.isIntegral _)
    (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  have hj : I.map (algebraMap A B) ≤ RingHom.ker χ := by
    rw [Ideal.map_le_iff_le_comap]
    intro b hb
    change χ (algebraMap A B b) = 0
    exact (DFunLike.congr_fun hχ b).trans (by rw [RingHom.comp_apply,
      show q b = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero])
  obtain ⟨n, hn⟩ := ha
  have hz : χ (algebraMap A B a) = 0 :=
    eq_zero_of_pow_eq_zero (n := n) (by rw [← map_pow]; exact RingHom.mem_ker.mp (hj hn))
  apply k.injective
  change ψ (q a) = ψ 0
  exact (DFunLike.congr_fun hχ a).symm.trans (hz.trans (map_zero _).symm)

include hi in
theorem reduced_quotient (hs : SwanSeminormal (S))
    (hf : ∀ (q : Ideal (S)) [q.IsPrime], PerfectField q.ResidueField) :
    ∃ (D : Type) (_ : CommRing D) (_ : Algebra (S) D) (_ : Module.Finite (S) D)
      (_ : IsReduced D) (_ : MulSemiringAction G D) (_ : SMulCommClass G (S) D)
      (_ : Algebra.IsInvariant (S) D G), Injective (algebraMap (S) D) ∧
      ∃ j : B →+* D, Surjective j ∧ (∀ g : G, ∀ x, j (g • x) = g • j x) ∧
        (∀ a : A, j (algebraMap A B a) = algebraMap (S) D (Ideal.Quotient.mk I a)) ∧
        RingHom.ker j = (J) := by
  let q := Ideal.Quotient.mk I
  let j := Ideal.Quotient.mk (J)
  have hj : Surjective j := Ideal.Quotient.mk_surjective
  have : IsReduced (S) := reduced_of_swan hs
  have : IsReduced (T) := (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  have hq : I ≤ (J).comap (algebraMap A B) :=
    Ideal.le_comap_of_map_le Ideal.le_radical
  let _ : Algebra (S) (T) := Ideal.Quotient.algebraQuotientOfLEComap hq
  have hc (a : A) : j (algebraMap A B a) = algebraMap (S) (T) (q a) := rfl
  have hi' : Injective (algebraMap (S) (T)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact reduced_injective hi I a (Ideal.Quotient.eq_zero_iff_mem.mp ((hc a).trans hx))
  obtain ⟨act, he⟩ := quotient_action G (B := B) I
  have : SMulCommClass G (S) (T) := action_comm G q j he hc Ideal.Quotient.mk_surjective
  obtain ⟨n, b, hb⟩ := Module.Finite.exists_fin (R := A) (M := B)
  have : Module.Finite (S) (T) := ⟨Submodule.fg_iff_exists_fin_generating_family.mpr
    ⟨n, j ∘ b, span_map q j hc hj hb⟩⟩
  have : Algebra.IsInvariant (S) (T) G := quotient_invariant G q j hj he hc hi' hs hf
  exact ⟨(T), _, _, inferInstance, inferInstance, act, inferInstance, inferInstance, hi', j, hj, he,
    hc,
    Ideal.mk_ker⟩

end ScottishTwenty.Shell
end
