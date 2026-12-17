module

public import LocalPerfectoid.Questions.Q09.AnalyticImages
public import LocalPerfectoid.Questions.Q09.AnalyticCut
public import LocalPerfectoid.Questions.Q09.AnalyticTensor

/-!
# Descent of graph quotients on analytic rings

Impose all the graph equations simultaneously, so no choice of a
single topologically nilpotent unit on the base is necessary.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open TauCeti.Huber Topology ScottishNine.Laurent

section Equations

variable {A B : Type} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
    [CommRing B] [TopologicalSpace B] [NonarchimedeanRing B] {n : ℕ}

/-- Clearing the denominator in the graph equations. -/
abbrev equations (g : A) (f : Fin n → A) (i : Fin n) : Series n A :=
  weightedC _ isWeightFamily_one_weight g * weightedX _ isWeightFamily_one_weight i -
    weightedC _ isWeightFamily_one_weight (f i)

/-- Closedness of the graph ideal and uniformity of the algebraic quotient
with its quotient ring topology. -/
def graph_good (g : A) (f : Fin n → A) : Prop :=
  IsClosed (Ideal.span (Set.range (equations g f)) : Set (Series n A)) ∧
    IsUniform (relQuot (equations g f))

theorem res_equations {l : A →+* B} (hl : Continuous l) (g : A) (f : Fin n → A)
    (i : Fin n) :
    res n hl (equations g f i) = equations (l g) (l ∘ f) i := by
  simp [res, equations]

end Equations

theorem span_series {A : Type} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A]
    (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤) (n : ℕ) :
    Ideal.span {x : Series n A | IsTopologicallyNilpotent x} = ⊤ :=
  span_map hA (continuous_weightedC isWeightFamily_one_weight)

section Descent

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsHuberRing A] [IsHuberRing B] [IsHuberRing C] [IsHuberRing D]
    [T0Space B] [T0Space C] [T0Space D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

/-- Restricted series preserve strict binary cuts of analytic Huber rings. -/
theorem strict_series (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (H : StrictCut l r p q) (n : ℕ) :
    StrictCut (res n H.cl) (res n H.cr) (res n H.cp) (res n H.cq) :=
  strict_of_complete (span_series hA n) (H.series_cut n) (res_cont n H.cl)
    (res_cont n H.cr) (res_cont n H.cp) (res_cont n H.cq)

set_option maxHeartbeats 1800000 in
/-- A binary cut descends simultaneous graph equations once first Koszul
exactness and closedness are known on the overlap. -/
theorem graph_good.descend (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (H : StrictCut l r p q) {n : ℕ} (g : A) (f : Fin n → A)
    (hb : graph_good (l g) (l ∘ f)) (hc : graph_good (r g) (r ∘ f))
    (he : IsClosed (Ideal.span (Set.range (equations (p (l g)) (p ∘ l ∘ f))) :
      Set (Series n D))) (hd : Syzygy (equations (p (l g)) (p ∘ l ∘ f))) :
    graph_good g f := by
  have el := res_equations H.cl g f
  have er := res_equations H.cr g f
  have ep := res_equations H.cp (l g) (l ∘ f)
  have eq (i : Fin n) : res n H.cq (equations (r g) (r ∘ f) i) =
      equations (p (l g)) (p ∘ l ∘ f) i := by
    rw [res_equations]
    simp only [equations,Function.comp_apply,H.comm]
  have hs := strict_series hA H n
  have hq := strict_quotient (span_series hA n) hs el er ep eq hd hb.1 hc.1 he
  refine ⟨closed_span hs.toCut hs.cl hs.cr el er ep eq hd hb.1 hc.1,?_⟩
  have hu := hb.2
  have hv := hc.2
  have hm := (QuotientRing.isOpenQuotientMap_mk
    (Ideal.span (Set.range (equations g f)))).continuous
  exact uniform_of_inducing (span_map (span_series hA n) hm) _ hq.diagonal.isInducing

end Descent

end ScottishNine.Analytic

end
