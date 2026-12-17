module
public import LocalPerfectoid.Questions.Q33.Local

/-! # Compatibility with restriction by density of fractions -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open Topology TopologicalSpace UniformSpace
open LocalPerfectoid.ScottishBook

variable {A C : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T0Space C] [IsHuberRing C]
    {Ap : Subring A} {Cp : Subring C}
    {P : PairOfDefinition A} {Q : PairOfDefinition C} {e : A →+* C} {r : C →+ A}
    {U W : Opens (spa Ap)} {V Z : Opens (spa Cp)}

private theorem unique_on_fractions {D E F : Type}
    [CommRing D] [CommRing E] [CommRing F] [TopologicalSpace E] [TopologicalSpace F]
    [T2Space F] (b : D →+* E) (s : D) (t : F) (ht : IsUnit t)
    (hd : Dense {x : E | ∃ n : ℕ, ∃ a, x * b s ^ n = b a})
    (u v : E → F) (hu : Continuous u) (hv : Continuous v)
    (hb : ∀ a, u (b a) = v (b a))
    (h₁ : ∀ x, u (x*b s) = u x * t) (h₂ : ∀ x, v (x*b s) = v x * t) :
    ∀ x, u x = v x := by
  intro x
  apply (isClosed_eq hu hv).closure_subset_iff.mpr _ (hd x)
  rintro z ⟨n,a,ha⟩
  change u z = v z
  induction n generalizing z with
  | zero => rw [pow_zero,mul_one] at ha;rw [ha,hb]
  | succ n ih =>
    rw [pow_succ',← mul_assoc] at ha
    exact ht.mul_right_cancel (by rw [← h₁,← h₂];exact ih ha)

set_option maxHeartbeats 1000000

theorem push_res (ha : IsRingOfIntegralElements Ap) (hc : IsRingOfIntegralElements Cp)
    (c : Chart P Q e W Z)
    (m : Comparison e r (base P W) (base Q Z))
    (n : Comparison e r (base P U) (base Q V))
    (hu : U ≤ W) (hv : V ≤ Z) :
    ∀ x, res Q hv (m.push x) = n.push (res P hu x) := by
  have h := dense_fractions P ha c.T c.s c.hT
  dsimp only at h
  rw [c.hW] at h
  have ht : IsUnit (base Q V (e c.s)) := by
    have h1 := dense_fractions Q hc c.M (e c.s) c.hM
    dsimp only at h1
    rw [c.hV] at h1
    rw [← res_base Q hv]
    exact h1.1.map _
  refine unique_on_fractions (base P W) c.s _ ht h.2
    (fun x ↦ res Q hv (m.push x)) (fun x ↦ n.push (res P hu x))
    ((presentationLimitMap (P := Q) hv).hom.property.comp m.cpush)
    (n.cpush.comp (presentationLimitMap (P := P) hu).hom.property) ?_ ?_ ?_
  · intro a; rw [m.push_base,res_base,res_base,n.push_base]
  · intro x; rw [m.push_mul,map_mul,res_base]
  · intro x; rw [map_mul,res_base,n.push_mul]

theorem pull_res (ha : IsRingOfIntegralElements Ap) (hc : IsRingOfIntegralElements Cp)
    (c : Chart P Q e W Z)
    (m : Comparison e r (base P W) (base Q Z))
    (n : Comparison e r (base P U) (base Q V))
    (hu : U ≤ W) (hv : V ≤ Z) :
    ∀ x, res P hu (m.pull x) = n.pull (res Q hv x) := by
  have h := dense_fractions Q hc c.M (e c.s) c.hM
  dsimp only at h
  rw [c.hV] at h
  have ht : IsUnit (base P U c.s) := by
    have h1 := dense_fractions P ha c.T c.s c.hT
    dsimp only at h1
    rw [c.hW] at h1
    rw [← res_base P hu]
    exact h1.1.map _
  refine unique_on_fractions (base Q Z) (e c.s) _ ht h.2
    (fun x ↦ res P hu (m.pull x)) (fun x ↦ n.pull (res Q hv x))
    ((presentationLimitMap (P := P) hu).hom.property.comp m.cpull)
    (n.cpull.comp (presentationLimitMap (P := Q) hv).hom.property) ?_ ?_ ?_
  · intro a; rw [m.pull_base,res_base,res_base,n.pull_base]
  · intro x; rw [m.pull_mul,map_mul,res_base]
  · intro x; rw [map_mul,res_base,n.pull_mul]

end ScottishThirtyThree
end
