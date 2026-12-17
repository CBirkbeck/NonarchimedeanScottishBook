module

public import LocalPerfectoid.Questions.Q39.Fibre
public import Mathlib.Topology.Spectral.Prespectral

/-! # Descent of opens along surjective projections

The right adjoint to inverse image makes the groups of sections at a
finite stage functorial in the open of the limit, even before that open
descends. It preserves intersections. For quasi-compact opens, unions
are preserved at every sufficiently fine blowup.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Continuity
open TopologicalSpace Filter

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Largest open of Y whose preimage lies in W. -/
def below (p : X → Y) (W : Opens X) : Opens Y :=
  ⟨interior {y | ∀ x, p x = y → x ∈ W}, isOpen_interior⟩

theorem below_preimage (p : X → Y) (W : Opens X) :
    p ⁻¹' (below p W : Set Y) ⊆ W :=
  fun x hx ↦ (interior_subset (s := {y | ∀ x, p x = y → x ∈ W}) hx) x rfl

theorem le_below_iff (p : X → Y) (W : Opens X) (V : Opens Y) :
    V ≤ below p W ↔ p ⁻¹' (V : Set Y) ⊆ W := by
  constructor
  · exact fun h ↦ (Set.preimage_mono h).trans (below_preimage p W)
  · intro h
    apply interior_maximal _ V.isOpen
    exact fun _ hy x e ↦ h (show p x ∈ V by rw [e]; exact hy)

theorem below_mono (p : X → Y) : Monotone (below p) :=
  fun U _ h ↦ (le_below_iff ..).mpr ((below_preimage p U).trans h)

theorem below_inf (p : X → Y) (U V : Opens X) :
    below p (U ⊓ V) = below p U ⊓ below p V :=
  le_antisymm (le_inf (below_mono p inf_le_left) (below_mono p inf_le_right))
    ((le_below_iff ..).mpr fun _ h ↦ ⟨below_preimage p U h.1, below_preimage p V h.2⟩)

theorem below_top (p : X → Y) : below p ⊤ = ⊤ :=
  top_unique ((le_below_iff ..).mpr (Set.subset_univ _))

theorem below_bot {p : X → Y} (hp : Function.Surjective p) : below p ⊥ = ⊥ := by
  apply bot_unique
  rintro y hy
  obtain ⟨x, rfl⟩ := hp y
  exact below_preimage p ⊥ (a := x) hy

theorem below_factor {p : X → Y} {r : X → Z} (g : Y → Z) (hg : Continuous g)
    (e : ∀ x, g (p x) = r x) (W : Opens X) :
    g ⁻¹' (below r W : Set Z) ⊆ below p W := by
  apply (le_below_iff p W ⟨_, (below r W).isOpen.preimage hg⟩).mpr
  intro x hx
  change g (p x) ∈ below r W at hx
  rw [e] at hx
  exact below_preimage r W hx

def Descends (p : X → Y) (W : Opens X) := p ⁻¹' (below p W : Set Y) = (W : Set X)

theorem descends_of_preimage (p : X → Y) (W : Opens X) (V : Opens Y)
    (h : p ⁻¹' (V : Set Y) = (W : Set X)) : Descends p W :=
  Set.Subset.antisymm (below_preimage ..) (h ▸ Set.preimage_mono ((le_below_iff p W V).mpr h.le))

theorem Descends.factor {p : X → Y} {r : X → Z} {W : Opens X}
    (h : Descends r W) (g : Y → Z) (hg : Continuous g) (e : ∀ x, g (p x) = r x) :
    Descends p W := by
  apply descends_of_preimage p W ⟨_, (below r W).isOpen.preimage hg⟩
  change p ⁻¹' (g ⁻¹' _) = _
  rw [← Set.preimage_comp, show g ∘ p = r from funext e]
  exact h

theorem below_sup {p : X → Y} (hp : Function.Surjective p) (U V : Opens X)
    (hu : Descends p U) (hv : Descends p V) :
    below p (U ⊔ V) = below p U ⊔ below p V := by
  refine le_antisymm ?_ (sup_le (below_mono p le_sup_left) (below_mono p le_sup_right))
  intro y hy
  obtain ⟨x, rfl⟩ := hp y
  rcases below_preimage p (U ⊔ V) (a := x) hy with h | h
  · exact Or.inl (show x ∈ p ⁻¹' (below p U : Set Y) from hu.symm ▸ h)
  · exact Or.inr (show x ∈ p ⁻¹' (below p V : Set Y) from hv.symm ▸ h)

open scoped Classical

/-- Use the entire space until W descends. This convention supplies maps
in the contravariant direction even at those early stages. -/
def stageOpen (p : X → Y) (W : Opens X) : Opens Y :=
  if Descends p W then below p W else ⊤

theorem stageOpen_le (p : X → Y) (W : Opens X) :
    (W : Set X) ⊆ p ⁻¹' (stageOpen p W : Set Y) := by
  rw [stageOpen]
  split
  · exact (show Descends p W by assumption).ge
  · exact Set.subset_univ _

theorem Descends.preimage {p : X → Y} {W : Opens X} (h : Descends p W) :
    p ⁻¹' (stageOpen p W : Set Y) = (W : Set X) := by
  rw [stageOpen, ite_eq_left h]
  exact h

theorem stageOpen_factor {p : X → Y} {r : X → Z} (hp : Function.Surjective p)
    (g : Y → Z) (hg : Continuous g) (e : ∀ x, g (p x) = r x) (W : Opens X) :
    (stageOpen p W : Set Y) ⊆ g ⁻¹' (stageOpen r W : Set Z) := by
  by_cases h : Descends r W
  · intro y hy
    obtain ⟨x, rfl⟩ := hp y
    change g (p x) ∈ stageOpen r W
    rw [e]
    have hx : x ∈ p ⁻¹' (stageOpen p W : Set Y) := hy
    rw [(h.factor g hg e).preimage] at hx
    exact stageOpen_le r W hx
  rw [show stageOpen r W = ⊤ from ite_eq_right h]
  exact Set.subset_univ _

theorem stageOpen_mono {p : X → Y} (hp : Function.Surjective p) {U V : Opens X}
    (hu : Descends p U) (h : U ≤ V) : stageOpen p U ≤ stageOpen p V := by
  intro y hy
  obtain ⟨x, rfl⟩ := hp y
  have hx : x ∈ p ⁻¹' (stageOpen p U : Set Y) := hy
  rw [hu.preimage] at hx
  exact stageOpen_le p V (h hx)

theorem stageOpen_inf {p : X → Y} (U V : Opens X) (hu : Descends p U) (hv : Descends p V) :
    stageOpen p (U ⊓ V) = stageOpen p U ⊓ stageOpen p V := by
  have h : Descends p (U ⊓ V) := by
    unfold Descends
    rw [below_inf]
    exact congrArg₂ (· ∩ ·) (show p ⁻¹' (below p U : Set Y) = (U : Set X) from hu)
      (show p ⁻¹' (below p V : Set Y) = (V : Set X) from hv)
  rw [stageOpen, stageOpen, stageOpen, ite_eq_left h, ite_eq_left hu, ite_eq_left hv, below_inf]

theorem stageOpen_sup {p : X → Y} (hp : Function.Surjective p)
    (U V : Opens X) (hu : Descends p U) (hv : Descends p V) :
    stageOpen p (U ⊔ V) = stageOpen p U ⊔ stageOpen p V := by
  have h : Descends p (U ⊔ V) := by
    unfold Descends
    rw [below_sup hp U V hu hv]
    exact congrArg₂ (· ∪ ·) (show p ⁻¹' (below p U : Set Y) = (U : Set X) from hu)
      (show p ⁻¹' (below p V : Set Y) = (V : Set X) from hv)
  rw [stageOpen, stageOpen, stageOpen, ite_eq_left h, ite_eq_left hu, ite_eq_left hv,
    below_sup hp U V hu hv]

@[simp] theorem stageOpen_top (p : X → Y) : stageOpen p ⊤ = ⊤ := by
  simp [stageOpen, below_top]

theorem stageOpen_bot {p : X → Y} (hp : Function.Surjective p) : stageOpen p ⊥ = ⊥ := by
  have he : Descends p ⊥ := by rw [Descends, below_bot hp]; rfl
  rw [stageOpen, ite_eq_left he, below_bot hp]

end ScottishThirtyNine.Continuity

namespace ScottishThirtyNine.Charts.Center.Fibre
open ScottishThirtyNine.Continuity TauCeti TauCeti.Huber TauCeti.ValuationSpectrum
  Filter TopologicalSpace

variable {B : Type*} [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
  {R : Subring B} {π : R} (hπ : IsPseudoUniformizer (π : B))
  (ho : IsOpen (R : Set B))

omit [IsTopologicalRing B] in
theorem descends (i : Model π) (W : Opens ↥(spa R)) (h : OnStage i.I W) :
    Descends (center hπ i) W := by
  refine Set.Subset.antisymm (below_preimage ..) ?_
  intro x hx
  obtain ⟨d, hd, hdx, hW⟩ := h x hx
  let a : i.I := ⟨d, hd⟩
  let V : Opens (Fibre i) := ⟨principal a 1, open_principal a 1⟩
  have he : center hπ i ⁻¹' (V : Set _) = domain i.I d := preimage_chart hπ a
  have hv : V ≤ below (center hπ i) W :=
    (le_below_iff ..).mpr (he.le.trans hW)
  exact hv (show x ∈ center hπ i ⁻¹' (V : Set _) from he.ge hdx)

include ho in
theorem eventually_descends [IsTateRing B] (W : CompactOpens (spa R)) :
    ∀ᶠ i : Model π in atBot, Descends (center hπ i) W.toOpens := by
  obtain ⟨a, ha⟩ := compact_open_stage ho hπ W.isOpen W.isCompact
  let i : Model π := ⟨a.I, a.fg, a.adm⟩
  filter_upwards [eventually_le_atBot i] with j hj
  exact (descends hπ i W.toOpens ha).factor (transition hπ ho hj)
    (transition_continuous hπ ho hj) (transition_center hπ ho hj)

include ho in
theorem eventually_sup [IsTateRing B] (U V : CompactOpens (spa R)) :
    ∀ᶠ i : Model π in atBot, below (center hπ i) (U.toOpens ⊔ V.toOpens) =
      below (center hπ i) U.toOpens ⊔ below (center hπ i) V.toOpens := by
  filter_upwards [eventually_descends hπ ho U, eventually_descends hπ ho V] with i hu hv
  exact below_sup (surjective_center hπ ho i) _ _ hu hv

include ho in
theorem below_transition {i j : Model π} (h : i ≤ j) (W : Opens ↥(spa R)) :
    transition hπ ho h ⁻¹' (below (center hπ j) W : Set _) ⊆ below (center hπ i) W :=
  below_factor _ (transition_continuous hπ ho h) (transition_center hπ ho h) W

end ScottishThirtyNine.Charts.Center.Fibre
end
