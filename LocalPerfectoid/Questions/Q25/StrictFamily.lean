module

public import LocalPerfectoid.Questions.Q25.PowerRelative
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Submodule

/-! # Passing a strict generating family through an inverse image -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Stable

open Function TauCeti TauCeti.Huber
open _root_.MvPowerSeries

variable {K A : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [CommRing A] [Algebra K A] {n : ℕ} (π : ↥(Disc.Tate (Fin n) K) →ₐ[K] A)

local notation "s" => supSeminorm K
local notation "T" => Disc.Tate (Fin n) K

/-- An integral generating family over a specified Tate algebra. -/
def IntegralGenerators : Prop :=
  ∃ (I : Type) (_ : Fintype I) (v : I → A), (∀ i, s (v i) ≤ 1) ∧
    ∀ x, s x ≤ 1 → ∃ a : I → T, (∀ i, ‖a i‖ ≤ 1) ∧ ∑ i, π (a i) * v i = x

variable {I : Type} [Fintype I]

omit [Fintype I] [CompleteSpace K] [Algebra K A] in
theorem sum_related (R : (I → T) → A → Prop) (h0 : R 0 0)
    (ha : ∀ v w x y, R v x → R w y → R (v + w) (x + y))
    {J : Type} [Fintype J] (a : J → I → T) (b : J → A) (h : ∀ i, R (a i) (b i)) :
    R (∑ i, a i) (∑ i, b i) := by
  classical
  suffices ∀ u : Finset J, R (∑ i ∈ u, a i) (∑ i ∈ u, b i) from this _
  intro u
  induction u using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using h0
  | insert k u hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact ha _ _ _ _ (h k) ih

/-- A linear relation identifies the spectral unit ball with a quotient
of the unit ball in a submodule of a finite free Tate module. -/
theorem pullback (R : (I → T) → A → Prop) (h0 : R 0 0)
    (ha : ∀ v w x y, R v x → R w y → R (v + w) (x + y))
    (hm : ∀ c : T, ∀ v x, R v x → R (c • v) (π c * x))
    (hu : ∀ v x y, R v x → R v y → x = y)
    (hb : ∀ v x, R v x → ‖v‖ ≤ 1 → s x ≤ 1)
    (hs : ∀ x, s x ≤ 1 → ∃ v, R v x ∧ ‖v‖ ≤ 1) :
    IntegralGenerators π := by
  classical
  let S : Submodule T (I → T) := {
    carrier := {v | ∃ x, R v x}
    zero_mem' := ⟨0, h0⟩
    add_mem' := fun ⟨_, hx⟩ ⟨_, hy⟩ ↦ ⟨_, ha _ _ _ _ hx hy⟩
    smul_mem' := fun c _ ⟨_, hx⟩ ↦ ⟨_, hm c _ _ hx⟩ }
  obtain ⟨F, hF, hspan⟩ := S.exists_finset_norm_eq_one_isRestricted_subring
  have hex (i : F) : ∃ x, R i.val x := (hF _ i.property).1
  choose v hv using hex
  refine ⟨F, inferInstance, v, fun i ↦ hb _ _ (hv i) (hF _ i.property).2.le, fun x hx ↦ ?_⟩
  obtain ⟨w, hw, hb'⟩ := hs x hx
  obtain ⟨a, he, ha'⟩ := hspan w ⟨x, hw⟩
  have he' : (∑ i : F, a i • i.val) = w :=
    (Finset.sum_coe_sort F (fun i ↦ a i • i)).trans he.symm
  refine ⟨fun i ↦ a i, fun i ↦ (ha' _ i.property).trans hb', hu w _ _ ?_ hw⟩
  rw [← he']
  exact sum_related R h0 ha _ _ (fun i ↦ hm _ _ _ (hv i))

end ScottishTwentyFive.Eventual.Stable
end
