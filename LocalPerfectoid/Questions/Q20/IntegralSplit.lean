module
public import LocalPerfectoid.Questions.Q20.CriticalDifference
public import LocalPerfectoid.Questions.Q20.CriticalSeparated

/-! # Recovering integral roots over an extension -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


variable {S R I : Type} [CommRing S] [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] [Fintype I]
local notation "T" => powerBoundedSubring R

theorem split_integral {H : S[X]} (hH : H.Monic) (hs : H.Separable)
    (φ : S →+* T) (x : I → R)
    (hx : H.map ((T).subtype.comp φ) = ∏ i, (X-C (x i))) :
    ∃ a : I → T, (∀ i j, i ≠ j → IsUnit (a i-a j)) ∧
      H.map φ = ∏ i, (X-C (a i)) := by
  have hi (i) : IsIntegral (T) (x i) := by
    refine ⟨H.map φ,hH.map _,?_⟩
    change eval₂ (T).subtype (x i) (H.map φ) = 0
    rw [←eval_map,Polynomial.map_map,hx,eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [eval_sub,eval_X,eval_C,sub_self])
  let a (i : I) : T := ⟨x i,mem_powerBoundedSubring.mpr (isPowerBounded_of_isIntegral (hi i))⟩
  have e : H.map φ = ∏ i, (X-C (a i)) := by
    apply Polynomial.map_injective (T).subtype Subtype.val_injective
    rw [Polynomial.map_map,Polynomial.map_prod,hx]
    exact Finset.prod_congr rfl (fun i _ ↦ by rw [Polynomial.map_sub,map_X,map_C];rfl)
  exact ⟨a,disjoint_roots hs.map e,e⟩

end ScottishTwenty.Critical
end
