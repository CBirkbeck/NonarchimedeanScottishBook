module

public import LocalPerfectoid.Questions.Q30.MonicMap
public import LocalPerfectoid.Questions.Q30.Graph

/-!
# Division of the unshifted square-free coefficient family

In a sum of terms `X^|H| v_H f_H` we divide `f_H`, leaving the shift
outside. The face equations hold at the constrained indices only, so the
argument also covers a cut on which some coordinates have become free.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Disc

open Graph Filter Topology ZeroAtInftyContinuousMap

local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩

variable {R : Type} [NormedCommRing R] [IsUltrametricDist R]

/-- The derivative equations on all the unshifted disc coefficients. -/
def Faces (G : Tests R) (I : Set ℕ) (f : Family (Series R)) : Prop :=
  ∀ i ∈ I, ∀ H : Finset ℕ, i ∉ H → ∀ n,
    G.res i (entry n (f (insert i H))) = G.d i (entry n (f H))

/-- Every unshifted polynomial has degree strictly below the bound. -/
def Truncated (d : ℕ) (r : Family (Series R)) : Prop :=
  ∀ H n, d ≤ n → entry n (r H) = 0

namespace IntegralMonic

variable [NormOneClass R] [CompleteSpace R] {P : Polynomial R} (h : IntegralMonic P)

def quotFamily (f : Family (Series R)) : Family (Series R) where
  toFun H := h.quot (f H)
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := h.quot_null (zero_at_infty f)

def remFamily (f : Family (Series R)) : Family (Series R) where
  toFun H := poly (h.rem (f H))
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := h.rem_null (zero_at_infty f)

theorem family_division (f : Family (Series R)) (H : Finset ℕ) :
    poly P * h.quotFamily f H + h.remFamily f H = f H :=
  h.division (f H)

theorem family_norm (f : Family (Series R)) :
    ‖f‖ = max ‖h.quotFamily f‖ ‖h.remFamily f‖ := by
  refine le_antisymm (Graph.bound _ fun H ↦ ?_) (max_le
    (Graph.bound _ fun H ↦ (h.norm_quot_le (f H)).trans (estimate f H))
    (Graph.bound _ fun H ↦ (h.norm_rem_le (f H)).trans (estimate f H)))
  rw [h.norm_eq]
  exact max_le_max (estimate (h.quotFamily f) H) (estimate (h.remFamily f) H)

theorem truncated_rem (f : Family (Series R)) :
    Truncated P.natDegree (h.remFamily f) :=
  fun H _ hn ↦ h.rem_vanishes (f H) hn

theorem family_unique {f q r : Family (Series R)}
    (hr : Truncated P.natDegree r)
    (he : ∀ H, poly P * q H + r H = f H) :
    h.quotFamily f = q ∧ h.remFamily f = r :=
  ⟨ZeroAtInftyContinuousMap.ext fun H ↦ (h.unique (hr H) (he H)).1,
    ZeroAtInftyContinuousMap.ext fun H ↦ (h.unique (hr H) (he H)).2⟩

variable {G : Tests R} {I : Set ℕ}
  [∀ i, IsUltrametricDist (G.S i)] [∀ i, NormOneClass (G.S i)]
  [∀ i, CompleteSpace (G.S i)]
  (he : ∀ i ∈ I, ∀ x, ‖G.res i x‖ ≤ ‖x‖) (hp : ∀ i ∈ I, ∀ n, G.d i (P.coeff n) = 0)

include h he hp in
theorem family_faces {f : Family (Series R)} (hf : Faces G I f) :
    Faces G I (h.quotFamily f) ∧ Faces G I (h.remFamily f) := by
  have H (i : ℕ) (hi : i ∈ I) (s : Finset ℕ) (hs : i ∉ s) :=
    h.derivative (G.res i) (he i hi) (G.cont i) (G.d i) (G.dc i)
      (G.rule i) (hp i hi) (hf i hi s hs)
  refine ⟨fun i hi s hs ↦ (H i hi s hs).1, ?_⟩
  intro i hi s hs n
  change G.res i (entry n (poly (h.rem (f (insert i s))))) =
    G.d i (entry n (poly (h.rem (f s))))
  rw [entry_poly, entry_poly]
  exact (H i hi s hs).2 n

include h he hp in
/-- Bounded division with simultaneous derivative equations and uniqueness
among all null families. The free indices are arbitrary. -/
theorem constrained_division {f : Family (Series R)} (hf : Faces G I f) :
    ∃! qr : Family (Series R) × Family (Series R),
      Faces G I qr.1 ∧ Faces G I qr.2 ∧ Truncated P.natDegree qr.2 ∧
      (∀ H, poly P * qr.1 H + qr.2 H = f H) ∧
      ‖f‖ = max ‖qr.1‖ ‖qr.2‖ := by
  obtain ⟨hq, hr⟩ := h.family_faces he hp hf
  refine ⟨(h.quotFamily f, h.remFamily f),
    ⟨hq, hr, h.truncated_rem f, h.family_division f, h.family_norm f⟩, ?_⟩
  rintro ⟨q, r⟩ ⟨_, _, ht, heq, _⟩
  obtain ⟨e₁, e₂⟩ := h.family_unique ht heq
  exact Prod.ext e₁.symm e₂.symm

include h he hp in
/-- In the principal quotient a nonzero scalar acts injectively. It
suffices to know divisibility componentwise after scalar multiplication.
The common quotient retains all the equations and tends to zero. -/
theorem cancel_scalar [IsDomain R] {f : Family (Series R)} (hf : Faces G I f)
    {a : R} (ha : a ≠ 0) (hd : ∀ H, poly P ∣ C a * f H) :
    ∃ q : Family (Series R), Faces G I q ∧ (∀ H, f H = poly P * q H) ∧ ‖q‖ ≤ ‖f‖ := by
  refine ⟨h.quotFamily f, (h.family_faces he hp hf).1, ?_, (le_max_left _ _).trans_eq
    (h.family_norm f).symm⟩
  intro H
  have e := (h.rem_eq_zero_iff_dvd _).mpr (hd H)
  rw [h.rem_C_mul] at e
  have hz := (mul_eq_zero.mp e).resolve_left (Polynomial.C_ne_zero.mpr ha)
  change f H = poly P * h.quot (f H)
  simpa only [hz, map_zero, add_zero] using (h.division (f H)).symm

end IntegralMonic
end ScottishThirty.Disc
end
