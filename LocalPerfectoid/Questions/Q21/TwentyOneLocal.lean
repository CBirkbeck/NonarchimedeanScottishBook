module
public import LocalPerfectoid.Questions.Q21.TwentyOneRamified
public import LocalPerfectoid.Questions.Q30.ThirtyDual

/-!
# Obstruction on every rational neighbourhood of the origin

Even the restriction to a smaller rational neighbourhood cannot factor
continuously through a perfectoid ring. This allows for an intermediate
affinoid neighbourhood that is not itself cut out by rational inequalities.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
  TauCeti.Huber.PairOfDefinition ScottishThirty TrivSqZeroExt

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
    {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    {Ap : Subring A} (hAp : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a)
    (ρ : A →+* K) (hρ : Continuous ρ)
    (f : A →+* TrivSqZeroExt K K) (hc : Continuous f) (hf : ∀ a, (f a).fst = ρ a)

local instance naDual : NonarchimedeanRing (TrivSqZeroExt K K) :=
  ⟨(inferInstance : NonarchimedeanRing (K × K)).is_nonarchimedean⟩

include hc hf in
theorem no_local_factor (t : A) (ht : (f t).snd ≠ 0)
    {P : PairOfDefinition A} (q : Presentation P)
    (hx : point hAp ρ hρ ∈ spaBasicOpen Ap q.num q.den)
    (p : ℕ) [Fact p.Prime]
    {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T2Space D]
    [IsPerfectoidTateRing p D] (u : A →+* D) :
    letI := locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    letI := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
    ∀ v : D →+* UniformSpace.Completion (Localization.Away q.den),
      Continuous v → v.comp u ≠ toCompletionLoc P q.num q.den _ q.hasDenominatorPower := by
  let _ := locUniformSpace P q.num q.den _ q.hasDenominatorPower
  let _ := isUniformAddGroup_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  let _ := isTopologicalRing_locUniformSpace P q.num q.den _ q.hasDenominatorPower
  intro v hv hvu
  let F := dualEval hAp ρ hρ f hc hf
  obtain ⟨g, ⟨hg, hu⟩, _⟩ := F.extend_unique q hx
  have hcont := hg.comp hv
  have hz := derivation_vanishes p (g.comp v) (TrivSqZeroExt.continuous_fst.comp hcont)
    (TrivSqZeroExt.continuous_snd.comp hcont) (u t)
  apply ht
  have he : g (v (u t)) = f t := by
    change (g.comp (v.comp u)) t = F.f t
    rw [hvu, hu]
  rw [← he]
  exact hz

end ScottishTwentyOne
