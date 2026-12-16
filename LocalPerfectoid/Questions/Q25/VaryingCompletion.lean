module
public import LocalPerfectoid.Questions.Q25.Varying
public import LocalPerfectoid.Questions.Q25.VaryingPaths
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.DirectLimit
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph

/-! # The adic spectrum of a varying tower of Tate pairs -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Varying
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology Filter UniformSpace
open Rigid

set_option maxHeartbeats 1800000

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (S : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)]
    (hc : ∀ i j h, Continuous (σ i j h))
    (hp : ∀ i j h, ∀ a ∈ (S i).plus, σ i j h a ∈ (S j).plus)
    {π : A 0} (hπ : IsPseudoUniformizer π)

def colPair : Pair (Col S σ hc hp hπ) := Pair.mk _ (isIntegral S σ hc hp hπ)

def limitPair : Pair (Limit S σ hc hp hπ) := (colPair S σ hc hp hπ).completion

theorem limitPair_plus :
    (limitPair S σ hc hp hπ).plus = completionPlus (lattice S σ hc hp hπ) :=
  Pair.completion_plus _

def stageHom (i : ℕ) : (S i).Hom (limitPair S σ hc hp hπ) where
  toRingHom := inclusion S σ hc hp hπ i
  continuous_toRingHom := Completion.continuous_coeRingHom.comp (level_cont S σ hc hp hπ i)
  map_mem_plus a ha := by
    rw [limitPair_plus]
    exact map_mem_completionPlus (level_mem S σ hc hp hπ i a ha)

def transitionHom (i j : ℕ) (h : i ≤ j) : (S i).Hom (S j) where
  toRingHom := σ i j h
  continuous_toRingHom := hc i j h
  map_mem_plus := hp i j h

theorem stage_comp (i j : ℕ) (h : i ≤ j) :
    (stageHom S σ hc hp hπ j).comp (transitionHom S σ hc hp i j h) =
      stageHom S σ hc hp hπ i := by
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp]
  exact compatible S σ hc hp hπ i j h

abbrev transitions (i j : ℕ) (h : i ≤ j) : spa (S j).plus → spa (S i).plus :=
  spaComap (σ i j h) (hc i j h) _ _ (hp i j h)


/-- The completed plus ring retains the full path condition, including
higher-rank valuations, without injectivity of any of the stage maps. -/
theorem comparison :
    ∃ e : spa (limitPair S σ hc hp hπ).plus ≃ₜ CompatibleFamily (transitions S σ hc hp),
      ∀ x i, (e x).val i = (stageHom S σ hc hp hπ i).spaComap x := by
  let E := spaTateDirectLimitHomeomorph (compat S σ hc hp hπ)
    (repr S σ hc hp hπ) hc (ker S σ hc hp hπ)
    (fun i ↦ (S i).plus) (fun i ↦ (S i).isRingOfIntegralElements.isOpen)
    (level_mem S σ hc hp hπ) (fun x ↦ (lattice_iff S σ hc hp hπ x).mp)
    hπ rfl (basis S σ hc hp hπ) (fun i ↦ (S i).plus)
    (fun i _ ha ↦ (S i).isRingOfIntegralElements.isPowerBounded_of_mem ha) (fun _ ↦ le_rfl)
    hp (lattice S σ hc hp hπ) (level_mem S σ hc hp hπ)
    (fun x ↦ (lattice_iff S σ hc hp hπ x).mp)
  let H := (Homeomorph.setCongr (congrArg spa (limitPair_plus S σ hc hp hπ))).trans
    (spaCompletionHomeomorph (lattice S σ hc hp hπ))
  refine ⟨H.trans E,fun x i ↦ ?_⟩
  apply Subtype.ext
  change ((E (H x)).val i).val = _
  unfold E H
  erw [spaTateDirectLimitHomeomorph_apply_coe,Homeomorph.trans_apply,spaCompletionHomeomorph_apply,
    spaComap_val,spaComap_val,ValuationSpectrum.comap_comap,Pair.Hom.spaComap_val]
  rfl

end ScottishTwentyFive.Eventual.Varying
end
