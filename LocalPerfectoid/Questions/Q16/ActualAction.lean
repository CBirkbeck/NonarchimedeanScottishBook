module
public import LocalPerfectoid.Questions.Q16.ActionExamples
import LocalPerfectoid.Questions.Q15.HahnPerfect
import TauCeti.RingTheory.Perfectoid.Field

/-! # Faithful finite group actions exhibiting both quotient failures

For every prime the acting group is cyclic of order two. The same
geometric involution induces the two actions on the pro-étale and
v-sites of all characteristic-p perfectoid spaces.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space

open CategoryTheory Limits TauCeti TauCeti.Perfectoid ScottishSixteen.Twisted
open Orbit

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 300000

local notation "G" => Multiplicative (ZMod 2)
variable (p : ℕ) [Fact p.Prime]

/-- Realization for every support ideal, with no field hypothesis. -/
theorem actual_action (I : Sys) (hI : SupportIdeal I) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F) (_ : CharP F p) (_ : IsPerfectoidField p F)
      (σ : actionSpace F p I ⟶ actionSpace F p I) (hσ : σ ≫ σ = 𝟙 _),
      Outcomes Diamond (cyclic (pSpace p) σ hσ) (HasTop I) (HasTop (orth I)) ∧
      Outcomes Diamond (cyclic (space p) σ hσ) (HasTop I) (HasTop (orth I)) := by
  obtain ⟨F,_,_,_,_,_,-⟩ := ScottishFifteen.positive_field p
  have := SphericallyCompleteSpace.completeSpace F
  have : IsPerfectoidField p F := isPerfectoidField_iff_perfectRing.mpr inferInstance
  exact ⟨F,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    cyclic_both p F I hI⟩

variable {p} (J : GrothendieckTopology (Aff p))

/-- The ambient quotient fails to be a diamond and the categorical
quotient does not exist. -/
def Nonexistence : Prop :=
  ∃ (X : Sheaf (topology J) (Type 1)) (hX : Diamond X) (ρ : G →* End X),
    Function.Injective ρ ∧ ¬ Diamond (colimit (SingleObj.functor ρ)) ∧
      ¬ HasColimit (SingleObj.functor (restrict (D := Diamond) ρ hX))

/-- A categorical quotient exists although the ambient quotient
fails to be a diamond. -/
def StrictSeparation : Prop :=
  ∃ (X : Sheaf (topology J) (Type 1)) (hX : Diamond X) (ρ : G →* End X),
    Function.Injective ρ ∧ ¬ Diamond (colimit (SingleObj.functor ρ)) ∧
      HasColimit (SingleObj.functor (restrict (D := Diamond) ρ hX))

private theorem faithful_failure
    (hi : ∀ {Y Z : Sheaf (topology J) (Type 1)} (_ : Y ≅ Z), Diamond Z → Diamond Y)
    {X : Sheaf (topology J) (Type 1)} {ρ : G →* End X}
    {a b : Prop} (ho : Outcomes Diamond ρ a b) (ha : ¬ a) :
    (¬ b → Nonexistence J) ∧ (b → StrictSeparation J) := by
  obtain ⟨hX,h,k⟩ := ho
  have hf := mt h.mp ha
  have hi' := cyclic_faithful Diamond (fun e ↦ hi e) hX ρ hf
  exact ⟨fun hn ↦ ⟨X,hX,ρ,hi',hf,mt k.mp hn⟩,fun hb ↦ ⟨X,hX,ρ,hi',hf,k.mpr hb⟩⟩

private theorem both_failures {I : Sys} (hI : SupportIdeal I) (ha : ¬ HasTop I) (p : ℕ)
    [Fact p.Prime] :
    (¬ HasTop (orth I) → Nonexistence (proTopology p) ∧ Nonexistence (vTopology p)) ∧
    (HasTop (orth I) → StrictSeparation (proTopology p) ∧ StrictSeparation (vTopology p)) := by
  obtain ⟨F,_,_,_,_,_,σ,hσ,h,k⟩ := actual_action p I hI
  have hp := faithful_failure _ (fun e hz ↦ (pro_iff _).mpr
    (Etale.diamond_iso ((basisEquiv _).inverse.mapIso e) ((pro_iff _).mp hz))) h ha
  have hv := faithful_failure _ (fun e hz ↦ (v_iff _).mpr
    (diamond_iso ((basisEquiv _).inverse.mapIso e) ((v_iff _).mp hz))) k ha
  exact ⟨fun hn ↦ ⟨hp.1 hn,hv.1 hn⟩, fun hh ↦ ⟨hp.2 hh,hv.2 hh⟩⟩

variable (p)

/-- For every prime, faithful actions of the group of order two without
a categorical quotient in diamonds on both full sites. -/
theorem no_quotient :
    Nonexistence (proTopology p) ∧ Nonexistence (vTopology p) :=
  (both_failures boundedRows_ideal boundedRows_not_top p).1 orth_boundedRows_not_top

/-- For every prime, faithful actions of the group of order two admitting
only the categorical quotient in diamonds on both full sites. -/
theorem categorical_only :
    StrictSeparation (proTopology p) ∧ StrictSeparation (vTopology p) :=
  (both_failures omitted_ideal (fun h ↦ strict_separation.1
    ((realized_iff_top omitted_ideal).mpr h)) p).2
    (least_iff_orth_top.mp ⟨_,strict_separation.2⟩)

end ScottishSixteen.Support.Perf.Space
end
