module

public import LocalPerfectoid.Questions.Q11.Challenge
public import LocalPerfectoid.Questions.Q11.ElevenMain
public import LocalPerfectoid.Questions.Q11.SheafUnion
public import LocalPerfectoid.Questions.Q11.PastedSheaf
public import LocalPerfectoid.Questions.Q11.AffinoidSections
public import LocalPerfectoid.Questions.Q11.Clopen
public import LocalPerfectoid.Questions.Q11.Approx
public import LocalPerfectoid.Questions.Q11.Refinement
public import LocalPerfectoid.Questions.Q11.RigidScalar
public import LocalPerfectoid.Questions.Q11.RigidExtension
public import LocalPerfectoid.Questions.Q11.RigidAffineBase

@[expose] public section
noncomputable section
universe u

namespace ScottishBook.Question11

/-- Expanding a proposition structure into the conjunction of its fields
changes neither its hypotheses nor its universal mapping property. -/
private theorem baseChange_iff
    (K L : Type u) [NontriviallyNormedField K] [NontriviallyNormedField L]
    [NormedAlgebra K L] {A B : Type u} [CommRing A] [CommRing B]
    [Algebra K A] [Algebra L B] [TopologicalSpace A] [TopologicalSpace B]
    (f : A →+* B) : ScottishEleven.IsBaseChange K L f ↔ BaseChange K L f := by
  constructor
  · intro h
    exact ⟨h.continuous, h.commutes, h.universal⟩
  · rintro ⟨hc, hs, hu⟩
    exact ⟨hc, hs, hu⟩

theorem solution : Statement := by
  unfold Statement
  obtain ⟨K, kf, ku, kc, L, lf, lu, lc, a, C, hK, hC, ho, hs, hL, hBC, hn⟩ :=
    ScottishEleven.problem11
  letI := kf
  letI := ku
  letI := kc
  letI := lf
  letI := lu
  letI := lc
  letI := a
  refine ⟨K, kf, ku, kc, L, lf, lu, lc, a, C, hK, hC, ho, ?_, hL, hBC, hn⟩
  refine ⟨(baseChange_iff K L _).mp hs.1, ?_, ?_⟩
  · intro i
    exact ⟨(baseChange_iff K L _).mp (hs.2.1 i).1, (hs.2.1 i).2⟩
  · intro i j
    obtain ⟨hm, hb, hl, hr⟩ := hs.2.2 i j
    exact ⟨(baseChange_iff K L _).mp hm, hb, hl, hr⟩

end ScottishBook.Question11
end
