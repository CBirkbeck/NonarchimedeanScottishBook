module
public import LocalPerfectoid.Questions.Q20.TubePolynomial
public import LocalPerfectoid.Questions.Q20.TubeAssembly
public import LocalPerfectoid.Questions.Q20.TubeFlat
public import LocalPerfectoid.Questions.Q20.ListFromRoot

/-! # A faithfully flat cover modulo all parameter powers splitting a finite family -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity
open Polynomial Function TauCeti Tube
open scoped nonZeroDivisors

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 480000
set_option maxRecDepth 6000

variable (p : ℕ) [hp : Fact p.Prime]

/-- Adjoin one root by shrinking nested rational domains and completing the
union of their integral algebras. The original parameter stays regular. -/
theorem one_root : OneRoot p := by
  intro R _ π hr hd hf u hu hu₀ F hF hdeg
  let M := perfectPoly π
  let t := algebraMap R M π
  let K := Localization.Away t
  let a (i : ℕ) : M := algebraMap R M (u i)
  have h₁ : ∀ n, a (n+1)^p = a n := coefficient_tower (π := π) u hu
  have h₀ : a 0 = t := congrArg (algebraMap R M) hu₀
  obtain ⟨Q,hq,hc,h,ha⟩ := choices hr hd hf hF
  refine put_together (perfectPoly_regular hr) (perfectPoly_dvd hd) (perfectPoly_frob hd hf)
    a h₁ h₀ F (T π) Q hq h ha K ?_
  apply level_flat (perfectPoly_regular hr) a h₁ h₀ F (T π) Q hq h K
    (FlatAt.completePoly π ℚ≥0) hc (T_regular π hF)
  intro E _ _ _ hE
  exact T_nonunit π hF hdeg E hE

/-- Simultaneous splitting after a single cover, allowing arbitrary p-torsion. -/
theorem andre_cover : ListCover p := (one_root p).listCover

end ScottishTwenty.Purity
end
