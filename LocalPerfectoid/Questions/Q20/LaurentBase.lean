module
public import LocalPerfectoid.Questions.Q20.LaurentTransfer
public import LocalPerfectoid.Questions.Q20.ShellPrefix

/-! # Constructing the data for descent of invariant sections from Laurent cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open ScottishNine.Laurent Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Polynomial

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000



variable {E F U V : ℕ → Type}
    [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    {L : ∀ i, E i →+* F i} {R : ∀ i, E (i+1) →+* F i}

/-- Glue the next inner shell to the previous outside. -/
def prefixMaps (part : ∀ i j, j ≤ i → U i →+* E j)
    (start : Surjective (part 0 0 le_rfl))
    (prev : ∀ i, U (i+1) →+* U i)
    (compat : ∀ i j (h : j ≤ i) x,
      part (i+1) j (Nat.le_succ_of_le h) x = part i j h (prev i x))
    (H : ∀ i, StrictCut (part (i+1) (i+1) le_rfl) (prev i)
      (R i) ((L i).comp (part i i le_rfl))) : PrefixMaps U L R where
  part := part
  start := start
  step i u x he := by
    obtain ⟨y,hy,hy'⟩ := (H i).glue x u he.symm
    exact ⟨y,fun j h ↦ by rw [compat i j h,hy'],hy⟩

variable {A Z : Type} [NormedCommRing A] [NormedCommRing Z] [IsTateRing A] [CompleteSpace A]
    [∀ i, IsTateRing (U i)] [∀ i, CompleteSpace (U i)]
    [∀ i, IsTateRing (V i)] [∀ i, CompleteSpace (V i)]
    [∀ i, IsTateRing (F i)] [∀ i, CompleteSpace (F i)]
    {a : ∀ i, A →+* E i} {z : A →+* Z} {c : ℝ}

/-- All gluing and splitting fields of the base descent argument follow
from ordinary two-member Laurent cuts and compatible restrictions. -/
def baseCuts (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (P : PrefixMaps U L R) (tail : ∀ i j, i < j → V i →+* E j)
    (boundary : ∀ i, V i →+* Z) (edge : ∀ i, V i →+* F i)
    (part_le : ∀ i j h u, ‖P.part i j h u‖ ≤ ‖u‖)
    (tail_le : ∀ i j h v, ‖tail i j h v‖ ≤ ‖v‖)
    (boundary_le : ∀ i v, ‖boundary i v‖ ≤ ‖v‖)
    (edge_le : ∀ i x, ‖L i x‖ ≤ ‖x‖)
    (l : ∀ i, A →+* V i) (r : ∀ i, A →+* U i)
    (ht : ∀ i j (h : i < j) x, a j x = tail i j h (l i x))
    (hb : ∀ i x, z x = boundary i (l i x))
    (hu : ∀ i j (h : j ≤ i) x, a j x = P.part i j h (r i x))
    (H : ∀ i, StrictCut (l i) (r i) (edge i) ((L i).comp (P.part i i le_rfl)))
    (f : ℕ → A) (hl : ∀ i, IsPowerBounded (l i (f i))) (hr : ∀ i, Outside (r i (f i)))
    (ho : ∀ i, Overlap (f i) ((edge i).comp (l i)))
    (π : A) (hπ : IsTopologicallyNilpotent π)
    (hc : 0 < c) (hc' : c < 1) (u : ∀ i, Scale (U i) c)
    (v : ∀ i, Scale (V i) c) (w : ∀ i, Scale (F i) c)
    (hl' : ∀ i, l i π = ((v i).u:V i)) (hr' : ∀ i, r i π = ((u i).u:U i))
    (hs : ∀ i, edge i ((v i).u:V i) = ((w i).u:F i))
    (hU : ∀ i, IsPowMul (‖·‖ : U i → ℝ)) (hV : ∀ i, IsPowMul (‖·‖ : V i → ℝ))
    (hF : ∀ i, IsPowMul (‖·‖ : F i → ℝ)) :
    BaseCuts U V a z L R (c⁻¹^2) where
  toPrefixMaps := P
  tail := tail
  boundary := boundary
  edge := edge
  part_le := part_le
  tail_le := tail_le
  boundary_le := boundary_le
  edge_le := edge_le
  join i x y he := by
    obtain ⟨b,hb₁,hb₂⟩ := (H i).glue y x he.symm
    refine ⟨b,fun j h ↦ ?_,fun j h ↦ ?_,?_⟩
    · rw [hu i j h,hb₂]
    · rw [ht i j h,hb₁]
    · rw [hb i,hb₁]
  split i y := by
    obtain ⟨t,x,he,ht',hx⟩ := norm_cut (p := p) (H i) (f i) (hl i) (hr i) (ho i)
      π hπ hc hc' (v i) (u i) (w i) (hl' i) (hr' i) (hs i) (hV i) (hU i) (hF i) (-y)
    rw [norm_neg] at ht' hx
    refine ⟨x,t,?_,hx,ht'⟩
    exact neg_injective (by rw [neg_sub];exact he)

end ScottishTwenty.Shell
end
