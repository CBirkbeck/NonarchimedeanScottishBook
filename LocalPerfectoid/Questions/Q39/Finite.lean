module

public import LocalPerfectoid.Questions.Q39.Refinement
public import TauCeti.RingTheory.Coherent.Basic

/-! # Coherence of the finite denominator complexes -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
open IsLocalization
variable {R α β : Type*} [CommRing R] {k m n : ℕ} (f : α → R)

abbrev Pairs (α : Type*) (k : ℕ) :=
  {p : (Fin k → α) × (Fin k → α) // Adj p.1 p.2}
abbrev Diags (α : Type*) (k : ℕ) := {t : Fin k → α // Adj t t}

def swaps (R α : Type*) [CommRing R] (k : ℕ) :
    Cochains R α k →ₗ[R] (Pairs α k → R) where
  toFun x p := x p.val.1 + x p.val.2
  map_add' _ _ := by funext p; exact add_add_add_comm _ _ _ _
  map_smul' c x := by funext p; exact (smul_add c (x p.val.1) (x p.val.2)).symm

def repeats (R α : Type*) [CommRing R] (k : ℕ) :
    Cochains R α k →ₗ[R] (Diags α k → R) where
  toFun x t := x t.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def inclusion (m k : ℕ) :
    ((Fin k → α) → ↥(ideal f ^ (k * m))) →ₗ[R] Cochains R α k where
  toFun x t := (x t).val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem terms_eq (m k : ℕ) :
    terms f m k = (LinearMap.ker (swaps R α k) ⊓ LinearMap.ker (repeats R α k)) ⊓
      LinearMap.range (inclusion f m k) := by
  ext x
  constructor
  · intro hx
    have ha := (adj_iff x).mp hx.1
    refine ⟨⟨?_, ?_⟩, ⟨fun t ↦ ⟨x t, hx.2 t⟩, rfl⟩⟩
    · apply LinearMap.mem_ker.mpr
      funext p
      exact eq_neg_iff_add_eq_zero.mp (ha _ _ p.property).2
    · apply LinearMap.mem_ker.mpr
      funext p
      exact (ha _ _ p.property).1 rfl
  rintro ⟨⟨hs, hd⟩, ⟨y, hy⟩⟩
  refine ⟨(adj_iff x).mpr ?_, ?_⟩
  · intro t u h
    constructor
    · rintro rfl
      exact congrFun (LinearMap.mem_ker.mp hd) ⟨t, h⟩
    exact eq_neg_iff_add_eq_zero.mpr (congrFun (LinearMap.mem_ker.mp hs) ⟨(t, u), h⟩)
  · subst x
    exact fun t ↦ (y t).property

variable [TauCeti.IsCoherentRing R] [Finite α]

theorem terms_coherent (m k : ℕ) : Module.IsCoherent R (terms f m k) := by
  have hI : (ideal f ^ (k * m)).FG := by
    rw [← span_words]
    exact Submodule.fg_span (Set.finite_range _)
  have : Module.IsCoherent R ↥(ideal f ^ (k * m)) := Module.IsCoherent.of_fg_submodule hI
  rw [terms_eq]
  infer_instance

theorem cycles_coherent (m k : ℕ) : Module.IsCoherent R (cycles f m k) := by
  have := terms_coherent f m k
  unfold cycles
  infer_instance

/-- Every finite level has finitely presented cohomology, even over
nonnoetherian coherent rings. -/
theorem level_coherent (k m : ℕ) : Module.IsCoherent R (Level f k m) := by
  have := terms_coherent f m k
  have := cycles_coherent f m (k + 1)
  exact Module.IsCoherent.coker (boundaries f m k)

theorem level_finitePresentation (k m : ℕ) : Module.FinitePresentation R (Level f k m) := by
  have := level_coherent f k m
  infer_instance

end ScottishThirtyNine.Charts
end
