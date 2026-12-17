module

public import LocalPerfectoid.Questions.Q27.Boundary
public import LocalPerfectoid.Questions.Q27.Sections

/-! # Integral sections as obstructions to bounded first cohomology -/

@[expose] public section
noncomputable section

namespace ScottishTwentySeven

open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
  CategoryTheory TopologicalSpace Opposite ScottishThirtyNine.Charts
  ScottishThirtyNine.Charts.Integral

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [CompleteSpace A] [T0Space A]
  [IsTateRing A] [IsStablyUniform A] (P : PairOfDefinition A)

local notation "R" => powerBoundedSubring A
local notation "X" => spa R
local notation "L" => P.le_powerBoundedSubring

omit [IsStablyUniform A] [CompleteSpace A] [T0Space A] [IsUniformAddGroup A] in
theorem incl_mem (U : Opens X) (z : Plus pb L U) :
    incl pb L U z ∈ plus P U := by
  rw [incl, presentationLimitPlusPresheafι_app]
  exact ((eqToIso (presentationLimitPlusPresheaf_obj pb L (op U))).hom z).property

/-- The class of an integral section on the intersection in derived cohomology. -/
def obstruction (U V : Opens X) (hu : U ⊔ V = ⊤) (z : sec P (U ⊓ V))
    (hz : z ∈ plus P (U ⊓ V)) : H1 P :=
  connecting (plusSheaf pb L (sheaf P)) U V hu (intoPlus pb L _ z hz)

/-- The obstruction vanishes after multiplication by a scalar precisely
when the scaled section admits a difference of integral lifts. -/
theorem obstruction_iff (t : R) (U V : Opens X) (hu : U ⊔ V = ⊤) (z : sec P (U ⊓ V))
    (hz : z ∈ plus P (U ⊓ V)) :
    t • obstruction P U V hu z hz = 0 ↔
      ∃ a ∈ plus P U, ∃ b ∈ plus P V,
        scalar P (U ⊓ V) (t : A) * z = res P inf_le_left a - res P inf_le_right b := by
  let w := intoPlus pb L (U ⊓ V) z hz
  let g := mult pb L (sheaf P) t
  refine (connecting_iff (plusSheaf pb L (sheaf P)) U V hu g w).trans ?_
  have eq (a : Plus pb L U) (b : Plus pb L V) :
      g.hom.app (op (U ⊓ V)) w =
        (presentationLimitPlusPresheaf pb L).map (homOfLE inf_le_left).op a -
        (presentationLimitPlusPresheaf pb L).map (homOfLE inf_le_right).op b ↔
      scalar P (U ⊓ V) (t : A) * z =
        res P inf_le_left (incl pb L U a) - res P inf_le_right (incl pb L V b) := by
    refine (incl_inj pb L (U ⊓ V)).eq_iff.symm.trans ?_
    erw [mult_apply pb L (sheaf P) t _ w, incl_intoPlus]
    exact iff_of_eq (congrArg (fun y : sec P (U ⊓ V) ↦ scalar P (U ⊓ V) (t : A) * z = y)
      ((map_sub (incl pb L (U ⊓ V)) _ _).trans
        (congrArg₂ (· - ·) (incl_res pb L (homOfLE inf_le_left) a)
          (incl_res pb L (homOfLE inf_le_right) b))))
  constructor
  · rintro ⟨a, b, h⟩
    exact ⟨_, incl_mem P U a, _, incl_mem P V b, (eq a b).mp h⟩
  · rintro ⟨a, ha, b, hb, h⟩
    refine ⟨intoPlus pb L U a ha, intoPlus pb L V b hb, (eq _ _).mpr ?_⟩
    rwa [incl_intoPlus, incl_intoPlus]

theorem split (t : R) (hk : ∀ c : H1 P, t • c = 0)
    (U V : Opens X) (hu : U ⊔ V = ⊤) (z : sec P (U ⊓ V)) (hz : z ∈ plus P (U ⊓ V)) :
    ∃ a ∈ plus P U, ∃ b ∈ plus P V,
      scalar P (U ⊓ V) (t : A) * z = res P inf_le_left a - res P inf_le_right b :=
  (obstruction_iff P t U V hu z hz).mp (hk _)

theorem split_pow (π : R) (m : ℕ) (hk : ∀ c : H1 P, π ^ m • c = 0)
    (U V : Opens X) (hu : U ⊔ V = ⊤) (z : sec P (U ⊓ V)) (hz : z ∈ plus P (U ⊓ V)) :
    ∃ a ∈ plus P U, ∃ b ∈ plus P V,
      scalar P (U ⊓ V) (π : A) ^ m * z = res P inf_le_left a - res P inf_le_right b := by
  simpa only [scalar, Subring.coe_pow, map_pow] using split P (π ^ m) hk U V hu z hz

end ScottishTwentySeven
end
