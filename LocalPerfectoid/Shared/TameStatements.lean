module

public import LocalPerfectoid.Shared.TameMain
public import LocalPerfectoid.Shared.TameSeparable
public import LocalPerfectoid.Shared.FieldQuestions

@[expose] public section

/-!
# Direct statement checks for Problems 23 and 36

Here the tame field is specified by the relative index of value groups.
All conclusions use the very same subfield. No endomorphism or subfield
satisfying a special property is required as an input.
-/

namespace LocalPerfectoid.ScottishBook
open ScottishBookTame
open scoped ScottishBookTame.Model
open ScottishBookTame.Model (K t completedTame baseMap)

variable (p : ℕ) [Fact p.Prime]

/-- The isomorphism in the positive direction is bicontinuous. -/
theorem problem36_topological (f : K p →+* K p) (hf : Continuous f)
    (ha : IsAlgebraic (completedTame p) (f (t p))) :
    ∃ e : K p ≃+* K p, e.toRingHom = f ∧ Continuous e ∧ Continuous e.symm := by
  let e := RingEquiv.ofBijective f (problem36 p f hf ha)
  refine ⟨e, rfl, hf, ?_⟩
  apply (uniformEmbedding_of_parameter f hf (Model.t_pos p) (Model.t_lt p)).isEmbedding.continuous_iff.mpr
  have h : f ∘ e.symm = id := funext e.apply_symm_apply
  rw [h]
  exact continuous_id

/-- For abstract maps it suffices to check algebraic generation by the image
of any algebraically generating set, for instance a transcendence basis.
No continuity assumption is used in either direction. -/
theorem problem36_abstract_criterion (f : K p →+* K p) (S : Set (K p))
    (hs : ∀ x : K p, IsAlgebraic (Subfield.closure S) x) :
    Function.Bijective f ↔ ∀ x : K p, IsAlgebraic (Subfield.closure (f '' S)) x := by
  constructor
  · intro hf x
    obtain ⟨y, rfl⟩ := hf.2 x
    let A := Subfield.closure S
    let B := Subfield.closure (f '' S)
    have hle : A ≤ B.comap f := Subfield.closure_le.mpr
      (fun s h => Subfield.subset_closure (Set.mem_image_of_mem f h))
    let j : A →+* B := (f.comp A.subtype).codRestrict B (fun a => hle a.property)
    exact (hs y).ringHom_of_comp_eq j f j.injective rfl
  · intro h
    have := range_algClosed f
    exact ⟨f.injective, fun x => mem_of_alg f.fieldRange
      (Subfield.closure_le.mpr (by
        rintro _ ⟨y, _, rfl⟩
        exact f.mem_fieldRange_self y)) (h x)⟩

/-- One statement with the ramification condition written out. The first
endomorphism falsifies 23 and necessity in 36. The next clause proves
sufficiency under continuity. The final clause refutes unrestricted
sufficiency even if the endomorphism fixes the parameter. -/
theorem problems23_36 :
    ∃ E : Subfield (K p),
      (E : Set (K p)) = closure
        {x | ∃ L : IntermediateField (baseMap p).fieldRange (K p),
          FiniteDimensional (baseMap p).fieldRange L ∧
          Algebra.IsSeparable (baseMap p).fieldRange L ∧ x ∈ L ∧
          ((normGroup (baseMap p).fieldRange).relIndex (normGroup L.toSubfield)).Coprime p} ∧
      (∃ f : K p →+* K p, Continuous f ∧ ¬ IsIntegral E (f (t p)) ∧
        ¬ IsAlgebraic E (f (t p)) ∧ Function.Surjective f) ∧
      (∀ f : K p →+* K p, Continuous f → IsAlgebraic E (f (t p)) →
        ∃ e : K p ≃+* K p, e.toRingHom = f ∧ Continuous e ∧ Continuous e.symm) ∧
      (∃ f : K p →+* K p, f (t p) = t p ∧ IsAlgebraic E (f (t p)) ∧
        ¬ Function.Surjective f ∧ ¬ Continuous f) := by
  refine ⟨completedTame p, Model.completedTame_eq_closure_separable p, ?_,
    problem36_topological p, problem36_abstract p⟩
  obtain ⟨f, hf, ha, hs⟩ := problem23_endomorphism p
  exact ⟨f, hf, ha, fun h => ha h.isIntegral, hs⟩

/-- The identity and a proper self-embedding with the same value at t
exclude every criterion depending on the parameter image alone. -/
theorem problem36_no_parameter_criterion :
    ¬ ∃ P : K p → Prop, ∀ f : K p →+* K p, Function.Bijective f ↔ P (f (t p)) := by
  rintro ⟨P, h⟩
  obtain ⟨f, he, _, hn, _⟩ := problem36_abstract p
  have hP : P (t p) := (h (RingHom.id _)).mp Function.bijective_id
  exact hn ((h f).mpr (he.symm ▸ hP)).2

open ScottishBookQuestions

/-- Direct answer to the independently stated questions. In particular the
completed field in the comparison exists and is unique. -/
theorem answers23_36 :
    (∃! E, IsCompletedTame p E) ∧
    ∀ E, IsCompletedTame p E →
      ¬ Question23 p E ∧ ¬ Necessary36 p E ∧ ContinuousSufficiency36 p E ∧
      ¬ AbstractSufficiency36 p E := by
  obtain ⟨E, hE, ⟨f, hf, hi, ha, hs⟩, he, ⟨g, _, hg, hns, _⟩⟩ := problems23_36 p
  have hv (L : Subfield (K p)) : values L = normGroup L :=
    Subgroup.closure_eq (normGroup L)
  have hc : IsCompletedTame p E := by
    unfold IsCompletedTame
    simp only [hv]
    exact hE
  have hu (D) (hd : IsCompletedTame p D) : D = E :=
    Subfield.ext (Set.ext_iff.mp (hd.trans hc.symm))
  refine ⟨⟨E, hc, hu⟩, ?_⟩
  intro D hd
  rw [hu D hd]
  exact ⟨fun q => q f hf hi hs, fun q => ha (q f hf ⟨f.injective, hs⟩), he,
    fun q => hns (q g hg).2⟩

end LocalPerfectoid.ScottishBook
