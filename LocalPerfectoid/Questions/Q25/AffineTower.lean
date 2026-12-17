module
public import LocalPerfectoid.Questions.Q25.AffineCofinal
public import LocalPerfectoid.Questions.Q25.Cylinder

/-! # Towers obtained by taking all inverse images of an affinoid -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace

variable {X : PreAdicSpace.{0}} {F : X ⟶ X}

theorem AffinePullback.tower (h : AffinePullback F) (b : AffineOpen X) :
    ∃ a : ℕ → AffineOpen X, a 0 = b ∧
      ∀ n, Set.range (a n).j.base = {x | (F.base)^[n] x ∈ b.U} := by
  choose f hf using h
  refine ⟨fun n ↦ f^[n] b, rfl, ?_⟩
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    refine (congrArg (fun a : AffineOpen X ↦ Set.range a.j.base)
      (Function.iterate_succ_apply' f n b)).trans ?_
    exact (hf _).trans (congrArg (Set.preimage F.base) ih)

theorem affine_preimages_iff (F : X ⟶ X) (V : Opens X) :
    AffinePreimages F V ↔ ∃ a : ℕ → AffineOpen X,
      ∀ n, Set.range (a n).j.base = {x | (F.base)^[n] x ∈ V} := by
  constructor
  · intro h
    have hx (n : ℕ) : ∃ a : AffineOpen X, Set.range a.j.base = {x | (F.base)^[n] x ∈ V} := by
      obtain ⟨B, _, _, _, _, _, _, _, S, hS, Q, hQ, j, hj, he⟩ := h n
      exact ⟨{ B := B, S := S, hS := hS, Q := Q, hQ := hQ, j := j, hj := hj }, he⟩
    exact Classical.axiomOfChoice hx
  rintro ⟨a, ha⟩ n
  exact ⟨(a n).B, (a n).ring, (a n).uniform, (a n).add, (a n).top, (a n).tate,
    (a n).complete, (a n).t2, (a n).S, (a n).hS, (a n).Q, (a n).hQ, (a n).j, (a n).hj, ha n⟩

theorem AffinePullback.preimages (h : AffinePullback F) (b : AffineOpen X) :
    AffinePreimages F b.U := by
  obtain ⟨a, _, ha⟩ := h.tower b
  exact (affine_preimages_iff F b.U).mpr ⟨a, ha⟩

theorem affine_pullback_iff (F : X ⟶ X) :
    AffinePullback F ↔ ∀ b : AffineOpen X, AffinePreimages F b.U := by
  refine ⟨fun h ↦ h.preimages, fun h b ↦ ?_⟩
  obtain ⟨a, ha⟩ := (affine_preimages_iff _ _).mp (h b)
  exact ⟨a 1, ha 1⟩

end ScottishTwentyFive.Eventual.Rigid
end
