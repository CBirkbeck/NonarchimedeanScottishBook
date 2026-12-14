module

public import LocalPerfectoid.Questions.Q37.ThirtySevenExcellentGeneric
public import LocalPerfectoid.Questions.Q37.ThirtySevenExcellentOpen

/-!
# Excellence over an arbitrary field

The regular locus on a finite type algebra is open by the criterion of
Nagata and generic regularity on each integral closed subscheme. This
proves J-2 even for fields of infinite degree over their p-th powers.
-/

public section

open TauCeti.Excellence

namespace ScottishThirtySeven

/-- Every field is J-2. -/
theorem j2_field (A : Type) [Field A] : IsJ2 A where
  isNoetherianRing := inferInstance
  forall_isOpen_regularLocus B _ _ _ := by
    have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing A B
    exact open_of_quot B fun p _ => genericRegular_over_field A (B ⧸ p)

/-- Every field is excellent, without any assumption on perfection. -/
theorem excellent_field (A : Type) [Field A] : IsExcellentRing A where
  __ : IsGRing A := inferInstance
  __ : IsJ2 A := j2_field A
  __ : IsUniversallyCatenary A := inferInstance

end ScottishThirtySeven
