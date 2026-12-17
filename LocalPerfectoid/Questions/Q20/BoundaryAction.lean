module
public import LocalPerfectoid.Questions.Q20.RadicalQuotient

/-! # The action and fixed ring on an arbitrary presentation of the reduced fibre -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell

open Function MulSemiringAction
variable {A B D : Type} [CommRing A] [CommRing B] [CommRing D] [Algebra A B]
    (G : Type) [Group G] [MulSemiringAction G B] [SMulCommClass G A B]
    (I : Ideal A) [Algebra (A ⧸ I) D] (j : B →+* D) (hj : Surjective j)
    (hc : ∀ a : A, j (algebraMap A B a) = algebraMap (A ⧸ I) D (Ideal.Quotient.mk I a))
    (hk : RingHom.ker j = (I.map (algebraMap A B)).radical)

include hj hc hk in
lemma boundary_action : ∃ (_ : MulSemiringAction G D) (_ : SMulCommClass G (A ⧸ I) D),
    ∀ (g : G) (b : B), j (g • b) = g • j b := by
  obtain ⟨act, he⟩ := quotient_action G (B := B) I
  have h (g : G) : RingHom.ker j ≤ RingHom.ker (j.comp (toRingHom G B g)) := by
    intro b hb
    change j (g • b) = 0
    rw [← RingHom.mem_ker, hk, ← Ideal.Quotient.eq_zero_iff_mem, he]
    rw [hk, ← Ideal.Quotient.eq_zero_iff_mem] at hb
    rw [hb, smul_zero]
  let f := fun g ↦ j.liftOfSurjective hj ⟨j.comp (toRingHom G B g), h g⟩
  have hf (g : G) (b : B) : f g (j b) = j (g • b) :=
    j.liftOfSurjective_comp_apply hj ⟨j.comp (toRingHom G B g), h g⟩ b
  have h1 (x : D) : f 1 x = x := by
    obtain ⟨x, rfl⟩ := hj x
    rw [hf, one_smul]
  have hm (g k : G) (x : D) : f (g * k) x = f g (f k x) := by
    obtain ⟨x, rfl⟩ := hj x
    rw [hf, hf, hf, mul_smul]
  obtain ⟨act', he'⟩ := action G f h1 hm
  have hs (g : G) (b : B) : j (g • b) = g • j b := (hf g b).symm.trans (he' g _).symm
  exact ⟨act', action_comm G (Ideal.Quotient.mk I) j hs hc Ideal.Quotient.mk_surjective, hs⟩

include hj hc hk in
theorem closed_action [Fintype G] [Algebra.IsInvariant A B G] [Module.Finite A B]
    [Module.Finite (A ⧸ I) D] (hi : Injective (algebraMap A B))
    (hs : SwanSeminormal (A ⧸ I))
    (hf : ∀ (q : Ideal (A ⧸ I)) [q.IsPrime], PerfectField q.ResidueField) :
    ∃ (_ : MulSemiringAction G D) (_ : SMulCommClass G (A ⧸ I) D)
      (_ : Algebra.IsInvariant (A ⧸ I) D G),
      IsReduced D ∧ Injective (algebraMap (A ⧸ I) D) ∧
      ∀ (g : G) (b : B), j (g • b) = g • j b := by
  have : IsReduced (A ⧸ I) := reduced_of_swan hs
  have hr : IsReduced D := (RingHom.ker_isRadical_iff_reduced_of_surjective hj).mp
    (hk.symm ▸ (Ideal.radical_isRadical _))
  have hi' : Injective (algebraMap (A ⧸ I) D) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    apply reduced_injective hi I a
    rw [← hk]
    exact RingHom.mem_ker.mpr ((hc a).trans hx)
  obtain ⟨act, hm, he⟩ := boundary_action G I j hj hc hk
  exact ⟨act, hm, quotient_invariant G (Ideal.Quotient.mk I) j hj he hc hi' hs hf, hr, hi', he⟩

end ScottishTwenty.Shell
end
