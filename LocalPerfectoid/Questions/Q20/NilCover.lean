module
public import LocalPerfectoid.Questions.Q20.SolvableCover
public import LocalPerfectoid.Questions.Q20.FibreAction

/-! # Lifting an embedding in a solvable algebra through a Swan map -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

open Polynomial
variable {A B D R : Type} [CommRing A] [CommRing B] [CommRing D] [CommRing R]
    [Algebra A B] [Algebra A D] [Algebra A R]

theorem split_of_injection (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    [MulSemiringAction G D] [SMulCommClass G A D] [Algebra.IsInvariant A D G]
    (hi : Injective (algebraMap A D)) (j : B →ₐ[A] D) (hj : Injective j) (b : B) :
    Split (A := A) b := by
  obtain ⟨F, hF⟩ := (mem_lifts _).mp (Algebra.IsInvariant.charpoly_mem_lifts A D G (j b))
  let e := Fintype.equivFin G
  refine ⟨G, _, inferInstance, inferInstance, D, _, _, inferInstance, inferInstance, inferInstance,
    _, fun i ↦ e.symm i • j b,
    F, hi, ?_, ?_⟩
  · apply hj
    rw [map_zero, ← aeval_algHom_apply, aeval_def, ← eval_map, hF,
      MulSemiringAction.eval_charpoly]
  · rw [hF, MulSemiringAction.charpoly_eq]
    exact (Equiv.prod_comp e.symm (fun g : G ↦ (X - C (g • j b)))).symm

/-- A map to a reduced solvable invariant algebra killing only nilpotents suffices
to split every element of the seminormalization. -/
theorem split_of_nil_kernel (G : Type) [Group G] [Fintype G] [Group.IsSolvable G]
    [MulSemiringAction G D] [SMulCommClass G A D] [Algebra.IsInvariant A D G] [IsReduced D]
    (hu : IsUnit (Fintype.card G : A)) (hA : SwanSeminormal A)
    (hi : Injective (algebraMap A D)) (g : R →ₐ[A] D) (hg : ∀ r, g r = 0 → IsNilpotent r)
    (hs : SwanSeminormal B) {j : R →ₐ[A] B} (hj : SwanMap j.toRingHom) (b : B) :
    Split (A := A) b := by
  classical
  let H : Subgroup G := ⊤
  have : Algebra.IsInvariant A D H := ⟨fun x hx ↦ Algebra.IsInvariant.isInvariant
    (A := A) (G := G) x (fun g ↦ hx ⟨g, Subgroup.mem_top _⟩)⟩
  have := Algebra.IsInvariant.isIntegral A D G
  have hu' : IsUnit (Fintype.card H : A) := by
    rw [Fintype.card_eq_nat_card, show Nat.card H = Nat.card G from Nat.card_congr
      (Subgroup.topEquiv.toEquiv), ← Fintype.card_eq_nat_card]
    exact hu
  obtain ⟨E, _, _, _, hc, hInv, i, hk, hE, he⟩ := enlarge (A := A) H hA hi hu'
  have : SMulCommClass G A E := comm_of_fix (fun g a ↦ by
    rw [← i.commutes]
    exact (he g _).trans (congrArg i (smul_algebraMap g a)))
  have : Algebra.IsInvariant A E G := ⟨fun x hx ↦ hInv.isInvariant x (fun g ↦ hx g.val)⟩
  have hi' : Injective (algebraMap A E) :=
    fun a b h ↦ hi (hk (by rw [i.commutes, i.commutes, h]))
  have := reduced_of_swan hs
  obtain ⟨f, hf⟩ := hj.algebra_lift hE (i.comp g)
  have hf' : Injective f := hj.injective f.toRingHom (fun x hx ↦ hg x (hk
    ((hf x).symm.trans (hx.trans (map_zero i).symm))))
  exact split_of_injection G hi' f hf' b

end ScottishTwenty.Solvable
end
