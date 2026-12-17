module

public import LocalPerfectoid.Questions.Q09.Steps

/-!
# Iterating binary descent for graph equations

After each principal relation the strict cut passes to actual algebraic quotients,
which carry their quotient topologies and are complete and separated. The new
coefficient maps from the original base commute with restriction. Thus the same
argument applies to the tail of an arbitrary finite list.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Laurent

open TauCeti.Huber Topology

section Compatible

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [T2Space D] [IsTateRing A]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

/-- Principal descent when the equation on each side has its own chosen expression. -/
theorem StrictCut.compatible_step (H : StrictCut l r p q)
    {a : A} {b : B} {c : C} {d : D}
    (el : l a = b) (er : r a = c) (ep : p b = d) (eq : q c = d)
    (hB : IsClosedEmbedding (fun x ↦ b * x))
    (hC : IsClosedEmbedding (fun x ↦ c * x))
    (hD : IsClosedEmbedding (fun x ↦ d * x))
    (uB : IsUniform (Mod b)) (uC : IsUniform (Mod c)) :
    IsClosedEmbedding (fun x ↦ a * x) ∧ IsUniform (Mod a) ∧
      StrictCut (descend l el) (descend r er) (descend p ep) (descend q eq) := by
  subst b c d
  exact H.step a hB hC hD uB uC

end Compatible

end ScottishNine.Laurent

namespace ScottishNine.Branch

open TauCeti.Huber Topology Laurent

variable {R : Type} [CommRing R]

section Equations

variable {A B : Type} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTateRing A] [IsTateRing B]
    {l : A →+* B} {α : R →+* A} {β : R →+* B}

theorem res_equation (hl : Continuous l) (e : l.comp α = β) (g f : R) :
    res 1 hl (equation α g f) = equation β g f := by
  subst β
  simp [equation, c, t, res]

theorem descend_nextMap (hl : Continuous l) (e : l.comp α = β) (g f : R) :
    (descend (res 1 hl) (res_equation hl e g f)).comp (nextMap α g f) = nextMap β g f := by
  subst β
  apply RingHom.ext
  intro x
  rw [nextMap, nextMap, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
    descend_π]
  simp [res, c]

end Equations

section Descent

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
    [T0Space B] [T0Space C] [T0Space D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

/-- Descend a finite sequence, allowing the four scalar maps to be given separately. -/
theorem Steps.descend (g : R) (fs : List R) (H : StrictCut l r p q)
    (α : R →+* A) (β : R →+* B) (γ : R →+* C) (δ : R →+* D)
    (el : l.comp α = β) (er : r.comp α = γ) (ep : p.comp β = δ) (eq : q.comp γ = δ)
    (hb : Steps g fs β) (hc : Steps g fs γ) (hd : Steps g fs δ) :
    Steps g fs α := by
  induction fs generalizing A B C D with
  | nil => trivial
  | cons f fs ih =>
    rw [Steps] at hb hc hd ⊢
    obtain ⟨hB, uB, hb⟩ := hb
    obtain ⟨hC, uC, hc⟩ := hc
    obtain ⟨hD, _, hd⟩ := hd
    obtain ⟨hA, uA, H'⟩ := (H.series 1).compatible_step
      (res_equation H.cl el g f) (res_equation H.cr er g f)
      (res_equation H.cp ep g f) (res_equation H.cq eq g f) hB hC hD uB uC
    refine ⟨hA, uA, ?_⟩
    let _ : UniformSpace (Mod (equation α g f)) := IsTopologicalAddGroup.rightUniformSpace _
    let _ : UniformSpace (Mod (equation β g f)) := IsTopologicalAddGroup.rightUniformSpace _
    let _ : UniformSpace (Mod (equation γ g f)) := IsTopologicalAddGroup.rightUniformSpace _
    let _ : UniformSpace (Mod (equation δ g f)) := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup (Mod (equation α g f)) := isUniformAddGroup_of_addCommGroup
    have : IsUniformAddGroup (Mod (equation β g f)) := isUniformAddGroup_of_addCommGroup
    have : IsUniformAddGroup (Mod (equation γ g f)) := isUniformAddGroup_of_addCommGroup
    have : IsUniformAddGroup (Mod (equation δ g f)) := isUniformAddGroup_of_addCommGroup
    obtain ⟨_, _⟩ := complete_mod hA
    obtain ⟨_, _⟩ := complete_mod hB
    obtain ⟨_, _⟩ := complete_mod hC
    obtain ⟨_, _⟩ := complete_mod hD
    exact ih H' _ _ _ _
      (descend_nextMap H.cl el g f) (descend_nextMap H.cr er g f)
      (descend_nextMap H.cp ep g f) (descend_nextMap H.cq eq g f) hb hc hd

/-- Binary descent of every stage of the graph construction. -/
theorem Steps.binary (H : StrictCut l r p q) (g : R) (fs : List R) (φ : R →+* A)
    (hb : Steps g fs (l.comp φ)) (hc : Steps g fs (r.comp φ))
    (hd : Steps g fs (p.comp (l.comp φ))) : Steps g fs φ :=
  Steps.descend g fs H φ _ _ _ rfl rfl rfl
    (RingHom.ext fun x ↦ (H.comm (φ x)).symm) hb hc hd

end Descent
end ScottishNine.Branch
end
