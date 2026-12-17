module
public import Mathlib.GroupTheory.RegularWreathProduct
public import LocalPerfectoid.Questions.Q20.OrbitCompare
public import Mathlib.GroupTheory.Solvable

/-! # Solvable wreath products and simultaneous geometric embeddings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

namespace Wreath

variable {A E D L : Type} [CommRing A] [CommRing E] [CommRing D] [CommRing L]
    [Algebra A E] [Algebra E D] [Algebra A D] [IsScalarTower A E D] [Algebra A L]
    (G H : Type) [Group G] [Group H] [MulSemiringAction G E] [SMulCommClass G A E]
    [MulSemiringAction H D] [SMulCommClass H E D]

local notation "W" => H ≀ᵣ G

theorem solvable [Group.IsSolvable G] [Group.IsSolvable H] : Group.IsSolvable W := by
  have : Group.IsSolvable (G → H) := by
    obtain ⟨n, hn⟩ := Group.IsSolvable.solvable (G := H)
    refine ⟨n, le_bot_iff.mp ?_⟩
    intro v hv
    apply Subgroup.mem_bot.mpr
    funext s
    have h := Subgroup.map_derivedSeries_le_derivedSeries
      (Pi.evalMonoidHom (fun _ : G ↦ H) s) n
    rw [hn] at h
    exact Subgroup.mem_bot.mp (h ⟨_, hv, rfl⟩)
  let i : (G → H) →* W := {
    toFun f := ⟨f, 1⟩
    map_one' := rfl
    map_mul' f g := by ext <;> simp }
  apply Group.isSolvable_of_ker_le_range i RegularWreathProduct.rightHom
  intro g hg
  exact ⟨g.left, RegularWreathProduct.ext rfl (MonoidHom.mem_ker.mp hg).symm⟩

/-- Place all scalar twists of the top algebra in a common reduced ring. -/
theorem simultaneous [IsReduced E] [Algebra.IsIntegral E D]
    (hi : Injective (algebraMap E D)) :
    ∃ (L : Type) (_ : CommRing L) (_ : Algebra A L) (_ : IsReduced L)
      (i : E →ₐ[A] L) (x : G → D →ₐ[A] L),
      Injective i ∧ ∀ t e, x t (algebraMap E D e) = i (t • e) := by
  let K (q : PrimeSpectrum E) := AlgebraicClosure q.asIdeal.ResidueField
  let L := ∀ q, K q
  let ψ (q : PrimeSpectrum E) := (algebraMap q.asIdeal.ResidueField (K q)).comp
    (algebraMap E q.asIdeal.ResidueField)
  let j := RingHom.pi ψ
  let := (j.comp (algebraMap A E)).toAlgebra
  let i : E →ₐ[A] L := {j with commutes' := fun _ ↦ rfl}
  have hj : Injective i := by
    intro a b hab
    apply SwanAscent.faithful
    funext q
    have : q.val.IsPrime := q.property
    let Q : PrimeSpectrum E := ⟨q.val, q.property⟩
    exact (algebraMap Q.asIdeal.ResidueField (K Q)).injective (congrFun hab Q)
  choose f hf using fun t : G ↦ fun q : PrimeSpectrum E ↦
    (algebraMap E D).exists_ringHom_comp_eq_of_isIntegral
      ((ψ q).comp (MulSemiringAction.toRingHom G E t))
      (fun _ ↦ Algebra.IsIntegral.isIntegral _)
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
  let z (t : G) : D →+* L := RingHom.pi (f t)
  have hz (t : G) (e : E) : z t (algebraMap E D e) = i (t • e) :=
    funext fun q ↦ DFunLike.congr_fun (hf t q) e
  have hc (t : G) (a : A) : z t (algebraMap A D a) = algebraMap A L a := by
    rw [IsScalarTower.algebraMap_apply A E D, hz, smul_algebraMap, i.commutes]
  let x (t : G) : D →ₐ[A] L := { z t with commutes' := hc t }
  exact ⟨L, _, inferInstance, inferInstance, i, x, hj, hz⟩

end Wreath
end ScottishTwenty.Solvable
end
