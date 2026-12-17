module

public import LocalPerfectoid.Questions.Q09.AnalyticKoszul
public import LocalPerfectoid.Questions.Q09.AnalyticStrict

/-!
# Quotient cuts for a finite family of equations

Vanishing of the first Koszul homology on the overlap gives separation.
For exactness and strictness the side relations need not be regular.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open TauCeti.Huber Topology Filter ScottishThirty.Patching ScottishNine.Laurent

variable {ι A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    {a : ι → A} {b : ι → B} {c : ι → C} {d : ι → D}

abbrev relQuot (a : ι → A) := A ⧸ Ideal.span (Set.range a)
abbrev relMk (a : ι → A) : A →+* relQuot a := Ideal.Quotient.mk _

theorem map_mem_span (l : A →+* B) (el : ∀ i, l (a i) = b i) {x : A}
    (hx : x ∈ Ideal.span (Set.range a)) : l x ∈ Ideal.span (Set.range b) := by
  change x ∈ Ideal.comap l (Ideal.span (Set.range b))
  refine (Ideal.span_le.mpr ?_) hx
  rintro _ ⟨i, rfl⟩
  exact Ideal.subset_span (show l (a i) ∈ Set.range b from ⟨i, (el i).symm⟩)

def relMap (l : A →+* B) (el : ∀ i, l (a i) = b i) : relQuot a →+* relQuot b :=
  Ideal.Quotient.lift _ ((relMk b).comp l) fun _ hx ↦
    Ideal.Quotient.eq_zero_iff_mem.mpr (map_mem_span l el hx)

@[simp] theorem relMap_mk (l : A →+* B) (el : ∀ i, l (a i) = b i) (x : A) :
    relMap l el (relMk a x) = relMk b (l x) := rfl

theorem relMap_cont [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalRing A] [IsTopologicalRing B]
    (hl : Continuous l) (el : ∀ i, l (a i) = b i) : Continuous (relMap l el) :=
  (QuotientRing.isOpenQuotientMap_mk _).isQuotientMap.continuous_iff.mpr
    ((QuotientRing.isOpenQuotientMap_mk _).continuous.comp hl)

variable [Fintype ι]

theorem quotient_cut (H : Cut l r p q) (el : ∀ i, l (a i) = b i)
    (er : ∀ i, r (a i) = c i) (ep : ∀ i, p (b i) = d i)
    (eq : ∀ i, q (c i) = d i) (hd : Syzygy d) :
    Cut (relMap l el) (relMap r er) (relMap p ep) (relMap q eq) where
  comm x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (relMk d) (H.comm x)
  sep x y hl hr := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    apply Ideal.Quotient.eq.mpr
    apply glued_span H el er ep eq hd
    · rw [map_sub]
      exact Ideal.Quotient.eq.mp hl
    · rw [map_sub]
      exact Ideal.Quotient.eq.mp hr
  glue x y he := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨u, hu⟩ := (span_iff d (p x - q y)).mp (Ideal.Quotient.eq.mp he)
    choose v w hvw using fun i ↦ H.diff (u i)
    have he' : p (x - ∑ i, b i * v i) = q (y - ∑ i, c i * w i) := by
      rw [map_sub, map_sub, sub_eq_sub_iff_sub_eq_sub, ← hu]
      simp only [map_sum, map_mul, ep, eq, ← Finset.sum_sub_distrib, ← mul_sub, hvw]
    obtain ⟨z, hz, hz'⟩ := H.glue _ _ he'
    refine ⟨relMk a z, ?_, ?_⟩
    · rw [relMap_mk, hz, map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr
        ((span_iff b _).mpr ⟨v, rfl⟩), sub_zero]
    · rw [relMap_mk, hz', map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr
        ((span_iff c _).mpr ⟨w, rfl⟩), sub_zero]
  diff z := by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨x, y, h⟩ := H.diff z
    exact ⟨relMk b x, relMk c y, (map_sub (relMk d) _ _).symm.trans (congrArg (relMk d) h)⟩

section Topology

variable [UniformSpace A] [UniformSpace B] [UniformSpace C] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C] [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsHuberRing A] [IsHuberRing B] [IsHuberRing C] [IsHuberRing D]

omit [UniformSpace D] [IsUniformAddGroup A] [IsUniformAddGroup B] [IsUniformAddGroup C]
  [IsUniformAddGroup D]
    [CompleteSpace A] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsTopologicalRing A] [IsTopologicalRing B] [IsTopologicalRing C] [IsTopologicalRing D]
    [IsHuberRing A] [IsHuberRing B] [IsHuberRing C] [IsHuberRing D] in
/-- Closedness of the global ideal does not require closedness on the overlap. -/
theorem closed_span (H : Cut l r p q) (hl : Continuous l) (hr : Continuous r)
    (el : ∀ i, l (a i) = b i) (er : ∀ i, r (a i) = c i)
    (ep : ∀ i, p (b i) = d i) (eq : ∀ i, q (c i) = d i) (hd : Syzygy d)
    (hb : IsClosed (Ideal.span (Set.range b) : Set B))
    (hc : IsClosed (Ideal.span (Set.range c) : Set C)) :
    IsClosed (Ideal.span (Set.range a) : Set A) := by
  have he : (Ideal.span (Set.range a) : Set A) =
      l ⁻¹' (Ideal.span (Set.range b) : Set B) ∩ r ⁻¹' (Ideal.span (Set.range c) : Set C) :=
    Set.ext fun x ↦ ⟨fun h ↦ ⟨map_mem_span _ el h, map_mem_span _ er h⟩,
      fun h ↦ glued_span H el er ep eq hd x h.1 h.2⟩
  exact he.symm ▸ (hb.preimage hl).inter (hc.preimage hr)

/-- The quotient cut is strict once the three local relation ideals are closed. -/
theorem strict_quotient (hA : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (H : StrictCut l r p q) (el : ∀ i, l (a i) = b i) (er : ∀ i, r (a i) = c i)
    (ep : ∀ i, p (b i) = d i) (eq : ∀ i, q (c i) = d i) (hd : Syzygy d)
    (hb : IsClosed (Ideal.span (Set.range b) : Set B))
    (hc : IsClosed (Ideal.span (Set.range c) : Set C))
    (he : IsClosed (Ideal.span (Set.range d) : Set D)) :
    StrictCut (relMap l el) (relMap r er) (relMap p ep) (relMap q eq) := by
  let := IsTopologicalAddGroup.rightUniformSpace (relQuot a)
  let := IsTopologicalAddGroup.rightUniformSpace (relQuot b)
  let := IsTopologicalAddGroup.rightUniformSpace (relQuot c)
  let := IsTopologicalAddGroup.rightUniformSpace (relQuot d)
  have : IsUniformAddGroup (relQuot a) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup (relQuot b) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup (relQuot c) := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup (relQuot d) := isUniformAddGroup_of_addCommGroup
  have : CompleteSpace (relQuot a) :=
    QuotientAddGroup.completeSpace_right A (Ideal.span (Set.range a)).toAddSubgroup
  have : CompleteSpace (relQuot b) :=
    QuotientAddGroup.completeSpace_right B (Ideal.span (Set.range b)).toAddSubgroup
  have : CompleteSpace (relQuot c) :=
    QuotientAddGroup.completeSpace_right C (Ideal.span (Set.range c)).toAddSubgroup
  have : CompleteSpace (relQuot d) :=
    QuotientAddGroup.completeSpace_right D (Ideal.span (Set.range d)).toAddSubgroup
  have h := span_map hA (QuotientRing.isOpenQuotientMap_mk (Ideal.span (Set.range a))).continuous
  exact strict_of_complete h (quotient_cut H.toCut el er ep eq hd)
    (relMap_cont H.cl el) (relMap_cont H.cr er) (relMap_cont H.cp ep) (relMap_cont H.cq eq)

end Topology

end ScottishNine.Analytic

end
