module
public import LocalPerfectoid.Questions.Q20.CycloAction

/-! # Power-bounded elements and the cyclotomic module topology -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Cyclo
open Polynomial TauCeti TauCeti.Huber Topology

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [Nontrivial A]
    [TopologicalSpace A] [IsTopologicalRing A]
local notation "E" => Ext p A
local notation "S" => powerBoundedSubring A
local notation "T" => powerBoundedSubring (E)

theorem embedding [TopologicalSpace (E)] [IsModuleTopology A (E)] :
    IsEmbedding (algebraMap A (E)) := by
  have := finite p A
  let r : E →ₗ[A] A := (lcoeff A 0).comp (AdjoinRoot.modByMonicHom (cyclotomic.monic p A))
  have hr : Function.LeftInverse r (algebraMap A (E)) := by
    intro a
    have hd : (C a).degree < (cyclotomic p A).degree := by
      rw [degree_cyclotomic]
      exact degree_C_le.trans_lt (WithBot.coe_pos.mpr (Nat.totient_pos.mpr hp.out.pos))
    rw [AdjoinRoot.algebraMap_eq, ← AdjoinRoot.mk_C]
    unfold r
    rw [LinearMap.comp_apply, lcoeff_apply, AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff (cyclotomic.monic p A)).mpr hd, coeff_C_zero]
  exact hr.isEmbedding (IsModuleTopology.continuous_of_linearMap r) (continuous_algebraMap A (E))

variable [IsTateRing A] [UniformSpace (Ext p A)] [IsTopologicalRing (Ext p A)]
  [IsTateRing (Ext p A)]
    [IsModuleTopology A (Ext p A)] (hu : IsUnit (p : A))

include hu in
theorem bounded_integral :
    ∃ s : S →+* T, (∀ a, (s a : E) = algebraMap A (E) (a : A)) ∧ s.IsIntegral := by
  obtain ⟨act, hc, hi⟩ := conjugation p hu
  exact Descent.pb_cover (ZMod p)ˣ (embedding p)

include hu in
/-- The two integral closures coincide in every algebra over the cyclotomic extension. -/
theorem plus_eq (D : Type) [CommRing D] [Algebra A D]
    [Algebra (E) D] [IsScalarTower A (E) D] :
    (plus A D).toSubring = (plus (E) D).toSubring := by
  obtain ⟨s, hse, hsi⟩ := bounded_integral p hu
  let := s.toAlgebra
  have : Algebra.IsIntegral (S) (T) := ⟨hsi⟩
  have : IsScalarTower (S) (T) D := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply (S) A D,
      IsScalarTower.algebraMap_apply A (E) D, IsScalarTower.algebraMap_apply (T) (E) D]
    exact congrArg (algebraMap (E) D) (hse a).symm
  ext x
  change IsIntegral (S) x ↔ IsIntegral (T) x
  exact ⟨fun h ↦ h.tower_top, fun h ↦ isIntegral_trans x h⟩

include hu in
theorem pb_eq : T = (plus A (E)).toSubring := by
  rw [plus_eq p hu (E)]
  ext x
  change x ∈ T ↔ IsIntegral (T) x
  exact ⟨fun h ↦ isIntegral_algebraMap (x := (⟨x, h⟩ : T)),
    fun h ↦ mem_powerBoundedSubring.mpr (isPowerBounded_of_isIntegral h)⟩

end ScottishTwenty.Cyclo
end
