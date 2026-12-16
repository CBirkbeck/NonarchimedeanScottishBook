module
public import LocalPerfectoid.Questions.Q25.VaryingCompare

/-! # Identifying the completed ring from all projected points -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace UniformSpace
open ScottishBook.Question26 LocalPerfectoid.Sparse LocalPerfectoid.ScottishBook.Step
open Huber.PairOfDefinition Model Local Opposite

set_option maxHeartbeats 1800000

variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    (R : Pair C)
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (S : Pair B)



variable {E : Type} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsTateRing E] {T : Pair E}

omit [T2Space C] [T2Space B] [CompleteSpace C] [CompleteSpace B]
    [IsUniformAddGroup C] [IsUniformAddGroup B] in
theorem projected_plus (f : T.Hom R) (g : T.Hom S)
    (h : Set.range g.spaComap ⊆ Set.range f.spaComap) (a : E)
    (ha : f.toRingHom a ∈ R.plus) : g.toRingHom a ∈ S.plus := by
  apply S.isRingOfIntegralElements.mem_of_forall_vle_one
  intro y hy
  obtain ⟨x,hx⟩ := h (Set.mem_range_self (⟨y,hy⟩ : spa S.plus))
  have he := congrArg Subtype.val hx
  rw [Pair.Hom.spaComap_val,Pair.Hom.spaComap_val] at he
  rw [←map_one g.toRingHom,← comap_vle,←he,comap_vle,map_one]
  exact ((mem_spa_iff _ _).mp x.property).2 _ ha

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, TopologicalSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (P : ∀ i, Pair (A i))
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    (u : ∀ i, (P i).Hom R) (v : ∀ i, (P i).Hom S)

theorem varying_perfect (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p C] [IsUniform B]
    (hu : ∀ i j h, (u j).toRingHom.comp (σ i j h) = (u i).toRingHom)
    (hv : ∀ i j h, (v j).toRingHom.comp (σ i j h) = (v i).toRingHom)
    (du : Dense (⋃ i, Set.range (u i).toRingHom)) (dv : Dense (⋃ i, Set.range (v i).toRingHom))
    (h : ∀ i, Set.range (u i).spaComap = Set.range (v i).spaComap) :
    IsPerfectoidTateRing p B := by
  have : IsUniform C := IsPerfectoidTateRing.isUniform p
  obtain ⟨e,he,he',_⟩ := varying_equiv R S σ (fun i ↦ (u i).toRingHom)
    (fun i ↦ (v i).toRingHom) hu hv (u 0).continuous_toRingHom (v 0).continuous_toRingHom
    du dv (fun i a ↦ ⟨projected_plus R S _ _ (h i).ge a,projected_plus S R _ _ (h i).le a⟩)
  exact IsPerfectoidTateRing.of_ringEquiv e he he'

end ScottishTwentyFive.Eventual.Rigid
end
