module
public import LocalPerfectoid.Questions.Q20.WreathAlgebra

/-! # Geometric transitivity and invariants of the scalar twists -/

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

variable [Fintype G] [Fintype H] [Algebra.IsInvariant A E G] [Algebra.IsInvariant E D H]

omit [SMulCommClass G A E] [SMulCommClass H E D] in
theorem transport (ρ : G → D →ₐ[A] L)
    (hρ : ∀ t e, ρ t (algebraMap E D e) = ρ 1 (algebraMap E D (t • e)))
    {K : Type} [Field K] (f g : L →+* K)
    (hfg : f.comp (algebraMap A L) = g.comp (algebraMap A L)) :
    ∃ s : W, ∀ (t : G) b,
      f (ρ t b) = g (ρ (s.right * t) (s.left (s.right * t) • b)) := by
  let j : E →ₐ[A] L := (ρ 1).comp (IsScalarTower.toAlgHom A E D)
  obtain ⟨s, hs⟩ := Vertical.conjugate G (A := A) (f.comp j.toRingHom)
    (g.comp j.toRingHom) (RingHom.ext fun a ↦ by
      change f (j (algebraMap A E a)) = g (j (algebraMap A E a))
      rw [j.commutes]; exact DFunLike.congr_fun hfg _)
  choose a ha using fun t : G ↦ Vertical.conjugate H (A := E)
    (f.comp (ρ t).toRingHom) (g.comp (ρ (s * t)).toRingHom) (RingHom.ext fun e ↦ by
      change f (ρ t (algebraMap E D e)) = g (ρ (s * t) (algebraMap E D e))
      rw [hρ t, hρ (s * t), mul_smul]
      exact hs (t • e))
  refine ⟨⟨fun r ↦ a (s⁻¹ * r), s⟩, fun t b ↦ ?_⟩
  change f (ρ t b) = g (ρ (s * t) (a (s⁻¹ * (s * t)) • b))
  rw [inv_mul_cancel_left]
  exact ha t b

variable [SMulCommClass H A D]
    (i : E →ₐ[A] L) (x : G → D →ₐ[A] L)
    (hx : ∀ t e, x t (algebraMap E D e) = i (t • e))
local notation "R" => algebra G H x

include hx in
omit [SMulCommClass G A E] in
theorem invariant [IsReduced L] (hi : Injective i) (hk : Injective (algebraMap A E))
    (hA : SwanSeminormal A) (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField) :
    Injective (algebraMap A (R)) ∧ ∃ (_ : MulSemiringAction W (R)),
      SMulCommClass W A (R) ∧ Algebra.IsInvariant A (R) W := by
  have hI : Injective (algebraMap A (R)) := by
    intro a b hab
    apply hk; apply hi
    rw [i.commutes, i.commutes]
    exact congrArg (fun r : R ↦ r.val 1) hab
  have : Algebra.IsIntegral A E := Algebra.IsInvariant.isIntegral A E G
  have : Algebra.IsIntegral E D := Algebra.IsInvariant.isIntegral E D H
  have : Algebra.IsIntegral A D := Algebra.IsIntegral.trans E
  have : Algebra.IsIntegral A (R) := by
    apply Algebra.IsIntegral.adjoin
    rintro _ ⟨⟨t, d⟩, rfl⟩
    exact (Algebra.IsIntegral.isIntegral d).map (label G H x t)
  have : IsReduced (R) := by
    constructor
    intro z hz
    exact Subtype.ext (IsReduced.eq_zero z.val (hz.map (R).val))
  obtain ⟨act, hc, ha⟩ := action G H x
  refine ⟨hI, act, hc, ⟨?_⟩⟩
  intro b hb
  apply Descent.geometric hI hA hf
  intro K _ _ f g hfg
  obtain ⟨s, hs⟩ := transport G H (E := E) (copy G H x)
    (fun t e ↦ Subtype.ext <| twist G H i x hx t e) f g hfg
  let u := MulSemiringAction.toRingHom W (R) s
  have he : f = g.comp u := by
    let _ := (f.comp (algebraMap A (R))).toAlgebra
    let φ : R →ₐ[A] K := {f with commutes' := fun _ ↦ rfl}
    let ψ : R →ₐ[A] K :=
      { g.comp u with
        commutes' := fun a ↦ by
          change g (s • algebraMap A (R) a) = f (algebraMap A (R) a)
          rw [smul_algebraMap]
          exact DFunLike.congr_fun hfg.symm a }
    have h : φ = ψ := by
      apply AlgHom.adjoin_ext
      rintro _ ⟨⟨t, d⟩, rfl⟩
      change f (copy G H x t d) = g (s • copy G H x t d)
      rw [ha]; exact hs t d
    exact congrArg AlgHom.toRingHom h
  exact (DFunLike.congr_fun he b).trans (congrArg g (hb s))

end Wreath
end ScottishTwenty.Solvable
end
