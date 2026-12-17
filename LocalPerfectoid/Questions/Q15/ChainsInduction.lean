module

public import LocalPerfectoid.Questions.Q15.BoundedIdeals
public import Mathlib.RingTheory.Valuation.ValuationRing
import TauCeti.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Abel

/-! # From bounded chains of ideals to bounded chains of lattices

After projecting onto one coordinate, solve the remaining cosets in the
kernel while keeping the chosen coordinate fixed. For the zero cosets this
also proves that projection commutes with the intersection of the chain.
-/

@[expose] public section
namespace ScottishFifteen

variable {V M N : Type} [CommRing V] [AddCommGroup M] [Module V M]
  [AddCommGroup N] [Module V N]

/-- Lift any prescribed coordinate that solves the projected congruences. -/
private lemma lift_cosets (p : M →ₗ[V] V) (f : N →ₗ[V] M)
    (he : LinearMap.range f = LinearMap.ker p)
    (L : ℕ → Submodule V M) (hl : Antitone L)
    (hk : ∀ b : ℕ → N, (∀ i j, i ≤ j → b j - b i ∈ (L i).comap f) →
      ∃ y : N, ∀ i, y - b i ∈ (L i).comap f)
    (a : ℕ → M) (ha : ∀ i j, i ≤ j → a j - a i ∈ L i)
    (c : V) (hc : ∀ i, c - p (a i) ∈ (L i).map p) :
    ∃ x : M, p x = c ∧ ∀ i, x - a i ∈ L i := by
  choose u hu hpu using fun i ↦ Submodule.mem_map.mp (hc i)
  have hcoord (i : ℕ) : p (a i + u i) = c := by rw [map_add, hpu, add_sub_cancel]
  let w := a 0 + u 0
  have hw : p w = c := hcoord 0
  have hmem (i : ℕ) : a i + u i - w ∈ LinearMap.range f := by
    rw [he, LinearMap.mem_ker, map_sub, hcoord, hw, sub_self]
  choose b hb using fun i ↦ LinearMap.mem_range.mp (hmem i)
  obtain ⟨y, hy⟩ := hk b (by
    intro i j hij
    rw [Submodule.mem_comap, map_sub, hb, hb,
      show a j + u j - w - (a i + u i - w) = (a j - a i) + (u j - u i) by abel]
    exact (L i).add_mem (ha i j hij) ((L i).sub_mem (hl hij (hu j)) (hu i)))
  have hz : p (f y) = 0 := LinearMap.mem_ker.mp (he ▸ LinearMap.mem_range_self f y)
  refine ⟨f y + w, by rw [map_add, hz, hw, zero_add], fun i ↦ ?_⟩
  have hi := Submodule.mem_comap.mp (hy i)
  rw [map_sub, hb] at hi
  rw [show f y + w - a i = (f y - (a i + u i - w)) + u i by abel]
  exact (L i).add_mem hi (hu i)

/-- The image ideal is principal, hence finitely presented, so restricting
to the zero-coordinate slice preserves finite generation. -/
private lemma fg_slice [IsDomain V] [IsBezout V] (p : M →ₗ[V] V)
    {L : Submodule V M} (hL : L.FG) : (L ⊓ LinearMap.ker p).FG := by
  have : Module.Finite V L := Module.Finite.of_fg hL
  have : Module.FinitePresentation V (LinearMap.range (p.comp L.subtype)) := by
    obtain ⟨d, hd⟩ :=
      (IsBezout.isPrincipal_of_FG _ (Submodule.fg_range (p.comp L.subtype))).principal
    rw [hd]
    by_cases h : d = 0
    · rw [h, Submodule.span_zero_singleton]
      infer_instance
    · exact .of_equiv (LinearEquiv.toSpanNonzeroSingleton V V d h)
  have h := (Module.FinitePresentation.fg_ker_of_range (p.comp L.subtype)).map L.subtype
  rwa [LinearMap.ker_comp, Submodule.map_comap_subtype] at h

/-- The one-coordinate condition suffices in any finite rank. -/
theorem boundedChains_of_ideals [IsDomain V] [IsBezout V] (h : BoundedIdeals V) :
    BoundedChains V := by
  intro n
  induction n with
  | zero =>
    intro L _ _ d _ _
    refine ⟨?_, fun a _ ↦ ⟨0, fun i ↦ ?_⟩⟩
    · rw [Subsingleton.elim (⨅ i, L i) ⊥]
      exact Submodule.fg_bot
    · rw [Subsingleton.elim (0 - a i) 0]
      exact (L i).zero_mem
  | succ n ih =>
    intro L hl hfg d hd hbound
    let p : (Fin (n + 1) → V) →ₗ[V] V := LinearMap.proj 0
    let f : (Fin n → V) →ₗ[V] (Fin (n + 1) → V) := LinearMap.vecCons 0 LinearMap.id
    have fzero (y : Fin n → V) : f y 0 = 0 := rfl
    have fsucc (y : Fin n → V) (i : Fin n) : f y i.succ = y i := by
      simp [f, LinearMap.vecCons_apply]
    have hi : Function.Injective f := by
      intro x y hxy
      exact funext fun i ↦ (fsucc x i).symm.trans ((congrFun hxy i.succ).trans (fsucc y i))
    have he : LinearMap.range f = LinearMap.ker p := by
      ext x
      rw [LinearMap.mem_range, LinearMap.mem_ker]
      constructor
      · rintro ⟨y, rfl⟩
        exact fzero y
      · intro hx
        refine ⟨fun i ↦ x i.succ, funext <| Fin.cases ?_ ?_⟩
        · exact (fzero _).trans hx.symm
        · exact fun i ↦ fsucc _ i
    obtain ⟨hK, hk⟩ := ih (fun i ↦ (L i).comap f)
      (fun _ _ hij ↦ Submodule.comap_mono (hl hij)) (fun i ↦ by
        apply Submodule.fg_of_fg_map_injective f hi
        rw [Submodule.map_comap_eq, he, inf_comm]
        exact fg_slice p (hfg i)) d hd (fun i y hy ↦ by
          rw [Submodule.mem_comap, map_smul]
          exact hbound i (f y) hy)
    obtain ⟨hI, hc⟩ := h (fun i ↦ (L i).map p)
      (fun _ _ hij ↦ Submodule.map_mono (hl hij)) (fun i ↦ (hfg i).map p) d hd (by
        rintro i _ ⟨y, hy, rfl⟩
        exact ⟨d • y, hbound i y hy, map_smul p d y⟩)
    constructor
    · apply Submodule.fg_of_fg_map_of_fg_inf_ker p
      · have him : (⨅ i, L i).map p = ⨅ i, (L i).map p := by
          refine le_antisymm (le_iInf fun i ↦ Submodule.map_mono (iInf_le L i)) ?_
          intro c hcin
          obtain ⟨x, hx, hmem⟩ := lift_cosets p f he L hl hk (fun _ ↦ 0)
            (fun _ _ _ ↦ by simp) c
            (fun i ↦ by simpa using (Submodule.mem_iInf _ |>.mp hcin i))
          exact ⟨x, (Submodule.mem_iInf _).mpr (fun i ↦ by simpa using hmem i), hx⟩
        rw [him]
        exact hI
      · rw [← he, inf_comm, ← Submodule.map_comap_eq, Submodule.comap_iInf]
        exact hK.map f
    · intro a ha
      obtain ⟨c, hc⟩ := hc (fun i ↦ p (a i)) (fun i j hij ↦
        ⟨a j - a i, ha i j hij, map_sub p _ _⟩)
      obtain ⟨x, _, hx⟩ := lift_cosets p f he L hl hk a ha c hc
      exact ⟨x, hx⟩

end ScottishFifteen
