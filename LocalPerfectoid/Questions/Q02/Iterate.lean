module

public import LocalPerfectoid.Questions.Q02.Presentation

/-!
# Iterating Laurent steps

The exact presentation is inherited by both kinds of Laurent quotient.
The proof works on the original completed localisations. In particular
the next parameter may be an arbitrary element of the new ring.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Graph

open TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.Sparse
open Square
open scoped Classical

variable {p : ℕ} [Fact p.Prime]

section Normed
variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B]
  [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A]
  [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [IsTateRing A] [IsTateRing B] [IsTateRing C] [IsTateRing D]
  [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p C] [IsPerfectoidTateRing p D]

private theorem perfectoid_mod (hB : IsPowMul (norm : B → ℝ))
    (b : Restricted B) (t s : B) (h : t = 1 ∨ s = 1) (hb : b = relation t s)
    (hc : IsClosed (Ideal.span {b} : Set (Restricted B))) :
    letI : IsTateRing (Mod b) := IsTateRing.quotient (Ideal.span {b})
    letI : UniformSpace (Mod b) := IsTopologicalAddGroup.rightUniformSpace _
    letI : IsUniformAddGroup (Mod b) := isUniformAddGroup_of_addCommGroup
    letI : CompleteSpace (Mod b) := QuotientAddGroup.completeSpace_right _ _
    IsPerfectoidTateRing p (Mod b) := by
  subst b
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B)
  obtain ⟨e,he,he'⟩ := laurent_presentation P hB t s h
  let c : RationalChart B := ⟨s,{t,s},span_pair _ _ h⟩
  have : IsPerfectoidTateRing p (Laurent P t s h) :=
    LocalPerfectoid.ScottishBook.Step.rational p c P
  let b := relation t s
  have : IsTateRing (Mod b) := IsTateRing.quotient (Ideal.span {b})
  let : UniformSpace (Mod b) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Mod b) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Mod b) := QuotientAddGroup.completeSpace_right _ _
  exact IsPerfectoidTateRing.of_ringEquiv (p := p) e.symm he' he

set_option maxHeartbeats 1600000 in
theorem Square.Strict.presented_laurent {S : Square A B C D} (H : S.Strict)
    (hA : IsPowMul (norm : A → ℝ)) (hB : IsPowMul (norm : B → ℝ))
    (hC : IsPowMul (norm : C → ℝ)) (hD : IsPowMul (norm : D → ℝ))
    (P : PairOfDefinition A) (t s : A) (h : t = 1 ∨ s = 1) :
    Presented p (Laurent P t s h) := by
  obtain ⟨e,-,he⟩ := laurent_presentation P hA t s h
  apply Presented.of_equiv (e := e.symm) (he := he)
  obtain ⟨-,hb,hc,hd⟩ := H.closed_ideals hA hB hC hD t s h
  let a := relation t s
  let b := H.adjoin.l a
  let c := H.adjoin.r a
  let d := H.adjoin.f b
  have : IsTateRing (Mod b) := IsTateRing.quotient (Ideal.span {b})
  have : IsTateRing (Mod c) := IsTateRing.quotient (Ideal.span {c})
  have : IsTateRing (Mod d) := IsTateRing.quotient (Ideal.span {d})
  let : UniformSpace (Mod b) := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace (Mod c) := IsTopologicalAddGroup.rightUniformSpace _
  let : UniformSpace (Mod d) := IsTopologicalAddGroup.rightUniformSpace _
  have : IsUniformAddGroup (Mod b) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup (Mod c) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup (Mod d) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (Mod b) := QuotientAddGroup.completeSpace_right _ _
  have : CompleteSpace (Mod c) := QuotientAddGroup.completeSpace_right _ _
  have : CompleteSpace (Mod d) := QuotientAddGroup.completeSpace_right _ _
  have : IsPerfectoidTateRing p (Mod b) :=
    perfectoid_mod hB b (S.l t) (S.l s) (by rcases h with rfl|rfl <;> simp)
      (extend_relation H.cl _ _) hb
  have : IsPerfectoidTateRing p (Mod c) :=
    perfectoid_mod hC c (S.r t) (S.r s) (by rcases h with rfl|rfl <;> simp)
      (extend_relation H.cr _ _) hc
  have : IsPerfectoidTateRing p (Mod d) :=
    perfectoid_mod hD d (S.f (S.l t)) (S.f (S.l s)) (by rcases h with rfl|rfl <;> simp)
      (by change extend H.cf (extend H.cl (relation t s)) = _
          rw [extend_relation, extend_relation]) hd
  exact ⟨H.adjoin.modOut a, H.exact_graph (fun x => hD x (by decide)) t s h,
    continuous_reduce (continuous_extend H.cl) rfl,
    continuous_reduce (continuous_extend H.cr) rfl,
    continuous_reduce (continuous_extend H.cf) rfl,
    continuous_reduce (continuous_extend H.cg) (H.adjoin.comm a).symm⟩

end Normed

/-- A chart for one Laurent inequality over an abstract Tate ring. -/
def cut {R : Type} [CommRing R] (t s : R) (h : t = 1 ∨ s = 1) : RationalChart R :=
  ⟨s,{t,s}, by
    rw [Ideal.eq_top_iff_one]
    apply Ideal.subset_span
    rcases h with rfl|rfl <;> simp⟩

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

set_option maxHeartbeats 1600000 in
theorem Presented.laurent (H : Presented p A) (P : PairOfDefinition A) (t s : A)
    (h : t = 1 ∨ s = 1) : Presented p ((cut t s h).model P) := by
  have : IsUniform A := H.uniform
  obtain ⟨S,he,hl,hr,hf,hg⟩ := H
  rename_i B C D _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  have : IsUniform B := IsPerfectoidTateRing.isUniform p
  have : IsUniform C := IsPerfectoidTateRing.isUniform p
  have : IsUniform D := IsPerfectoidTateRing.isUniform p
  obtain ⟨a⟩ := (inferInstance : Nonempty (TateNormDatum A))
  obtain ⟨b⟩ := (inferInstance : Nonempty (TateNormDatum B))
  obtain ⟨c⟩ := (inferInstance : Nonempty (TateNormDatum C))
  obtain ⟨d⟩ := (inferInstance : Nonempty (TateNormDatum D))
  let := spectralModel a
  let := spectralModel b
  let := spectralModel c
  let := spectralModel d
  have := ultra_spectral a
  have := ultra_spectral b
  have := ultra_spectral c
  have := ultra_spectral d
  exact (he.strict hl hr hf hg).presented_laurent
    (pow_spectral a) (pow_spectral b) (pow_spectral c) (pow_spectral d) P t s h

end ScottishBook.Question02.Graph
end
end
