module

public import LocalPerfectoid.Questions.Q37.ThirtySevenQuestion
public import LocalPerfectoid.Questions.Q37.ThirtySevenExample
public import LocalPerfectoid.Questions.Q37.ThirtySevenFormal
public import LocalPerfectoid.Questions.Q37.ThirtySevenExcellent

/-!
# Problem 37 of the Nonarchimedean Scottish Book

A complete strongly noetherian Tate ring can be excellent while its
one-variable Tate algebra fails to be a G-ring. We construct a witness
whose underlying ring is a field of characteristic two. Its Tate topology
is nonuniform.
-/

public section

open TauCeti.Huber TauCeti.Excellence

namespace LocalPerfectoid.ScottishBook

open ScottishThirtySeven

/-- The excellent base is a field. The one-variable Tate algebra fails
even the G-ring condition, and hence cannot be excellent. -/
theorem problem37 :
    ∃ (A : Type) (_ : Field A) (_ : CharP A 2) (_ : UniformSpace A)
        (_ : IsUniformAddGroup A) (_ : NonarchimedeanRing A) (_ : T2Space A)
        (_ : CompleteSpace A) (_ : IsTateRing A) (_ : IsStronglyNoetherian A),
      ¬IsUniform A ∧ IsExcellentRing A ∧
        ¬IsGRing (restrictedMvPowerSeriesCompletion 1 A) ∧
        ¬IsExcellentRing (restrictedMvPowerSeriesCompletion 1 A) := by
  obtain ⟨A, hA, hchar, hu, hadd, hn, ht, hc, htate, hs, hnu, g, hg, hnot⟩ :=
    exists_field
  have h := not_gring_series A g hg hnot
  exact ⟨A, hA, hchar, hu, hadd, hn, ht, hc, htate, hs, hnu,
    excellent_field A, h, fun _ => h inferInstance⟩

/-- A negative answer with all ring hypotheses discharged by the construction. -/
theorem answer37 : ¬ScottishBookQuestions.Question37 := by
  intro h
  obtain ⟨A, _, _, _, _, _, _, _, _, _, _, he, _, hn⟩ := problem37
  exact hn (h A he)

end LocalPerfectoid.ScottishBook
