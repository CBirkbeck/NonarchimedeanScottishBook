module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationDomains
public import LocalPerfectoid.Shared.CompareChar
public import TauCeti.RingTheory.Huber.TensorProduct.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.Topology.Algebra.Ring.Ideal

/-!
# Completed quotients for Problem 32

Right exactness of the Huber completed tensor product and its compatibility
with completed rational localization, retaining the closure in the kernel.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Quot32

open Topology TauCeti.Huber TauCeti.Huber.CompletedTensor LocalPerfectoid.Sparse

variable {T C D : Type} [CommRing T] [CommRing C] [CommRing D]

/-- An open quotient identifies the target with the topological ring quotient. -/
theorem quotient_equiv [TopologicalSpace C] [TopologicalSpace D] [IsTopologicalRing C]
    (q : C →+* D) (hq : IsOpenQuotientMap q) (I : Ideal C) (hk : RingHom.ker q = I) :
    ∃ e : (C ⧸ I) ≃+* D, Continuous e ∧ Continuous e.symm ∧
      e.toRingHom.comp (Ideal.Quotient.mk I) = q := by
  subst I
  let e := RingHom.quotientKerEquivOfSurjective hq.surjective
  have h := QuotientRing.isOpenQuotientMap_mk (RingHom.ker q)
  refine ⟨e, h.isQuotientMap.continuous_iff.mpr hq.continuous,
    hq.isQuotientMap.continuous_iff.mpr ?_, rfl⟩
  change Continuous (e.symm.toRingHom.comp q)
  rw [show e.symm.toRingHom.comp q = Ideal.Quotient.mk (RingHom.ker q)
    from RingHom.quotientKerEquivOfSurjective_symm_comp _]
  exact h.continuous

/-- Right exactness with arbitrary closed or nonclosed relation ideal. -/
theorem tensor_quotient_canonical (K A : Type) [CommRing K] [CommRing A]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing T]
    [IsTateRing K] [Algebra K A] [Algebra K T]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K T)]
    (J : Ideal T) [IsAdicHom (algebraMap K (T ⧸ J))] :
    ∃ q : CompletedTensor K A T →+* CompletedTensor K A (T ⧸ J),
      IsOpenQuotientMap q ∧ RingHom.ker q = (J.map (inr K A T)).closure ∧
      q.comp (inl K A T) = inl K A (T ⧸ J) ∧
      q.comp (inr K A T) = (inr K A (T ⧸ J)).comp (Ideal.Quotient.mk J) := by
  have h : IsOpenQuotientMap (RingHom.id A) := IsOpenQuotientMap.id
  have h' := QuotientRing.isOpenQuotientMap_mk J
  have hi : (RingHom.id A).comp (algebraMap K A) = algebraMap K A := rfl
  have hj : (Ideal.Quotient.mk J).comp (algebraMap K T) = algebraMap K (T ⧸ J) := rfl
  refine ⟨_, isOpenQuotientMap_map hi hj h h', ?_, ?_, map_comp_inr ..⟩
  swap
  · rw [map_comp_inl, RingHom.comp_id]
  have h0 : RingHom.ker (RingHom.id A) = ⊥ := by
    ext x
    rw [RingHom.mem_ker, RingHom.id_apply, Ideal.mem_bot]
  rw [ker_map hi hj h h', h0, Ideal.map_bot, Ideal.mk_ker, bot_sup_eq]

/-- Right exactness with arbitrary closed or nonclosed relation ideal. -/
theorem tensor_quotient (K A : Type) [CommRing K] [CommRing A]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing T]
    [IsTateRing K] [Algebra K A] [Algebra K T]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K T)]
    (J : Ideal T) [IsAdicHom (algebraMap K (T ⧸ J))] :
    ∃ q : CompletedTensor K A T →+* CompletedTensor K A (T ⧸ J),
      IsOpenQuotientMap q ∧ RingHom.ker q = (J.map (inr K A T)).closure := by
  obtain ⟨q, hq, hk, _⟩ := tensor_quotient_canonical K A J
  exact ⟨q, hq, hk⟩

/-- The topological ring isomorphism from the completed tensor quotient,
including compatibility with both coprojections. -/
theorem tensor_quotient_equiv (K A : Type) [CommRing K] [CommRing A]
    [TopologicalSpace K] [TopologicalSpace A] [TopologicalSpace T]
    [IsTopologicalRing K] [IsTopologicalRing A] [IsTopologicalRing T]
    [IsTateRing K] [Algebra K A] [Algebra K T]
    [IsAdicHom (algebraMap K A)] [IsAdicHom (algebraMap K T)]
    (J : Ideal T) [IsAdicHom (algebraMap K (T ⧸ J))] :
    let I := (J.map (inr K A T)).closure
    ∃ e : (CompletedTensor K A T ⧸ I) ≃+* CompletedTensor K A (T ⧸ J),
      Continuous e ∧ Continuous e.symm ∧
      (e.toRingHom.comp (Ideal.Quotient.mk I)).comp (inl K A T) = inl K A (T ⧸ J) ∧
      (e.toRingHom.comp (Ideal.Quotient.mk I)).comp (inr K A T) =
        (inr K A (T ⧸ J)).comp (Ideal.Quotient.mk J) := by
  obtain ⟨q, hq, hk, hl, hr⟩ := tensor_quotient_canonical K A J
  obtain ⟨e, he, hes, heq⟩ := quotient_equiv q hq _ hk
  exact ⟨e, he, hes, by rw [heq, hl], by rw [heq, hr]⟩

/-- Lift a presentation of a rational chart. A single extra generator from
the kernel suffices to arrange the unit ideal condition before quotienting. -/
theorem lift_fractions (q : C →+* D) (hq : Function.Surjective q) (d : RationalChart D) :
    ∃ c : RationalChart C, q c.den = d.den ∧
      (∀ y ∈ d.nums, ∃ x ∈ c.nums, q x = y) ∧
      ∀ x ∈ c.nums, q x ∈ d.nums ∨ q x = 0 := by
  classical
  have hsurj := hq
  choose g hg using hsurj
  let S := d.nums.image g
  have hS : q '' (S : Set C) = (d.nums : Set D) := by
    simp only [S, Finset.coe_image, Set.image_image, hg, Set.image_id']
  have h1 : (1 : C) ∈ Ideal.span (S : Set C) ⊔ Ideal.comap q ⊥ := by
    rw [← Ideal.comap_map_of_surjective q hq, Ideal.map_span, hS, d.span, Ideal.comap_top]
    exact Submodule.mem_top
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
  have hspan : Ideal.span (↑(insert b S) : Set C) = ⊤ := by
    rw [Ideal.eq_top_iff_one, ← hab]
    exact add_mem (Ideal.span_mono (show (S : Set C) ⊆ ↑(insert b S) from
      fun x hx => Finset.mem_insert_of_mem hx) ha) (Ideal.subset_span (Finset.mem_insert_self ..))
  refine ⟨⟨g d.den, insert b S, hspan⟩, hg _, ?_, ?_⟩
  · intro y hy
    exact ⟨g y, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hy), hg _⟩
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · right
      exact Ideal.mem_bot.mp hb
    · left
      exact (show q x ∈ (d.nums : Set D) by rw [← hS]; exact ⟨x, hx, rfl⟩)

variable [TopologicalSpace C] [TopologicalSpace D] [IsTopologicalRing C] [IsTopologicalRing D]

omit [IsTopologicalRing D] in
private theorem ker_closure [T2Space D] (f : C →+* D) (hf : Continuous f)
    (t : T →+* C) (J : Ideal T) (h : ∀ x ∈ J, f (t x) = 0) :
    (J.map t).closure ≤ RingHom.ker f := by
  have hle : J.map t ≤ RingHom.ker f :=
    Ideal.map_le_iff_le_comap.mpr fun x hx => RingHom.mem_ker.mpr (h x hx)
  have hcl : IsClosed (RingHom.ker f : Set C) := by
    rw [RingHom.ker_eq]
    exact isClosed_singleton.preimage hf
  exact fun _ hx => closure_minimal hle hcl hx

private theorem mem_closure (t : T →+* C) (J : Ideal T) (x : T) (hx : x ∈ J) :
    t x ∈ (J.map t).closure := subset_closure (Ideal.mem_map_of_mem t hx : t x ∈ J.map t)

omit [IsTopologicalRing D] in
private theorem quotient_of_inverse (f : C →+* D) (hf : Continuous f)
    (I : Ideal C) (hI : I ≤ RingHom.ker f)
    (r : D →+* C ⧸ I) (hr : Continuous r)
    (he : r.comp f = Ideal.Quotient.mk I)
    (hext : ∀ l : D →+* D, Continuous l → l.comp f = f → l = RingHom.id _) :
    IsOpenQuotientMap f ∧ RingHom.ker f = I := by
  let F := Ideal.Quotient.lift I f (fun a ha => RingHom.mem_ker.mp (hI ha))
  have hF : Continuous F :=
    (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr hf
  have hFr : F.comp r = RingHom.id _ := by
    apply hext _ (hF.comp hr)
    rw [RingHom.comp_assoc, he]
    rfl
  have hl : Function.LeftInverse F r := fun y => RingHom.congr_fun hFr y
  refine ⟨⟨?_, hf, ?_⟩, le_antisymm ?_ hI⟩
  · intro y
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (r y)
    exact ⟨x, hl.injective ((RingHom.congr_fun he x).trans hx)⟩
  · intro s hs
    have ho := ((QuotientRing.isOpenMap_coe I) s hs).preimage hr
    rw [← he, RingHom.coe_comp, Set.image_comp, Set.preimage_image_eq _ hl.injective] at ho
    exact ho
  · intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← he, RingHom.comp_apply, RingHom.mem_ker.mp hx, map_zero]

open Domains

omit [IsTopologicalRing D] in
/-- Compatibility with completed localization, allowing additional numerators
that vanish in the quotient. -/
theorem localizes_quotient
    {X Y : Type} [CommRing X] [CommRing Y] [UniformSpace X] [UniformSpace Y]
    [IsUniformAddGroup X] [IsUniformAddGroup Y] [IsTopologicalRing X] [IsTopologicalRing Y]
    [IsTateRing X] [IsTateRing Y] [CompleteSpace X] [CompleteSpace Y] [T2Space Y]
    (q : C →+* D) (hq : IsOpenQuotientMap q) (t : T →+* C) (J : Ideal T)
    (hk : RingHom.ker q = (J.map t).closure)
    (u : C →+* X) (v : D →+* Y) {S : Finset C} {W : Finset D} {s : C}
    (hu : Localizes S s u) (hv : Localizes W (q s) v)
    (hw : ∀ y ∈ W, ∃ x ∈ S, q x = y)
    (hs : ∀ x ∈ S, q x ∈ W ∨ q x = 0) :
    ∃ f : X →+* Y, IsOpenQuotientMap f ∧ f.comp u = v.comp q ∧
      RingHom.ker f = (J.map (u.comp t)).closure := by
  have hpb (x : C) (hx : x ∈ S) :
      IsPowerBounded (v (q x) * ↑hv.unit.unit⁻¹) := by
    rcases hs x hx with hy | hy
    · exact hv.bounded _ hy
    · rw [hy, map_zero, zero_mul]
      exact isPowerBounded_zero
  obtain ⟨f, ⟨hf, hef⟩, _⟩ :=
    hu.extendsUniquely Y (v.comp q) (hv.cont.comp hq.continuous) hv.unit hpb
  let I := (J.map (u.comp t)).closure
  have hIf : I ≤ RingHom.ker f := by
    apply ker_closure f hf
    intro x hx
    have hm : q (t x) = 0 := RingHom.mem_ker.mp (hk.symm ▸ mem_closure t J x hx)
    rw [RingHom.comp_apply, ← RingHom.comp_apply, hef, RingHom.comp_apply, hm, map_zero]
  let _ : UniformSpace (X ⧸ I) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (X ⧸ I) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (X ⧸ I) := QuotientAddGroup.completeSpace_right _ I.toAddSubgroup
  have _ : T1Space (X ⧸ I) := (Ideal.Quotient.t1Space_iff I).mpr isClosed_closure
  let π := Ideal.Quotient.mk I
  have hπ : Continuous π := (QuotientRing.isOpenQuotientMap_mk I).continuous
  have hker : RingHom.ker q ≤ RingHom.ker (π.comp u) := by
    rw [hk]
    exact ker_closure (π.comp u) (hπ.comp hu.cont) t J (fun x hx =>
      Ideal.Quotient.eq_zero_iff_mem.mpr (mem_closure (u.comp t) J x hx))
  let g := q.liftOfSurjective hq.surjective ⟨π.comp u, hker⟩
  have eg : g.comp q = π.comp u := RingHom.liftOfSurjective_comp ..
  have hg : Continuous g := by
    apply hq.isQuotientMap.continuous_iff.mpr
    change Continuous (g.comp q)
    rw [eg]
    exact hπ.comp hu.cont
  have hbound : ∃ z : IsUnit (g.comp q s),
      ∀ x ∈ S, IsPowerBounded (g.comp q x * ↑z.unit⁻¹) := by
    rw [eg]
    exact ⟨hu.unit.map π, hu.composed_bounded π hπ⟩
  obtain ⟨z, hz⟩ := hbound
  have hbg (y : D) (hy : y ∈ W) : IsPowerBounded (g y * ↑z.unit⁻¹) := by
    obtain ⟨x, hx, rfl⟩ := hw y hy
    exact hz x hx
  obtain ⟨r, ⟨hr, er⟩, _⟩ := hv.extendsUniquely (X ⧸ I) g hg z hbg
  have erf : r.comp f = π := by
    apply hu.ext _ _ (hr.comp hf) hπ
    rw [RingHom.comp_assoc, hef, ← RingHom.comp_assoc, er, eg]
  have hext (l : Y →+* Y) (hl : Continuous l) (el : l.comp f = f) : l = RingHom.id _ := by
    apply hv.ext _ _ hl continuous_id
    rw [RingHom.id_comp]
    apply RingHom.ext
    intro y
    obtain ⟨x, rfl⟩ := hq.surjective y
    change (l.comp (v.comp q)) x = (v.comp q) x
    rw [← hef, ← RingHom.comp_assoc, el]
  have h := quotient_of_inverse f hf I hIf r hr erf hext
  exact ⟨f, h.1, hef, h.2⟩

theorem chart_localizes (P : PairOfDefinition C) (c : RationalChart C) :
    Localizes c.nums c.den (c.ι P) :=
  localizes_concrete P c.nums c.den (Localization.Away c.den) (c.hden P)

variable [IsTateRing C] [IsTateRing D]

/-- Pushing forward a rational chart along an open quotient homomorphism
again induces an open quotient, with the original relations extended and closed. -/
theorem chart_push (q : C →+* D) (hq : IsOpenQuotientMap q) (t : T →+* C)
    (J : Ideal T) (hk : RingHom.ker q = (J.map t).closure)
    (P : PairOfDefinition C) (Q : PairOfDefinition D) (c : RationalChart C) :
    ∃ q' : c.model P →+* (c.push q).model Q, IsOpenQuotientMap q' ∧
      q'.comp (c.ι P) = ((c.push q).ι Q).comp q ∧
      RingHom.ker q' = (J.map ((c.ι P).comp t)).closure :=
  localizes_quotient q hq t J hk _ _ (chart_localizes P c) (chart_localizes Q (c.push q))
    (fun y hy => (c.mem_push_nums q y).mp hy)
    (fun x hx => .inl ((c.mem_push_nums q (q x)).mpr ⟨x, hx, rfl⟩))

/-- Every rational chart downstairs is induced by a rational chart upstairs.
The isomorphism of its completed ring with the quotient is expressed by a
surjective open map and a kernel equality. -/
theorem chart_lift (q : C →+* D) (hq : IsOpenQuotientMap q) (t : T →+* C)
    (J : Ideal T) (hk : RingHom.ker q = (J.map t).closure)
    (P : PairOfDefinition C) (Q : PairOfDefinition D) (d : RationalChart D) :
    ∃ (c : RationalChart C) (q' : c.model P →+* d.model Q), IsOpenQuotientMap q' ∧
      q'.comp (c.ι P) = (d.ι Q).comp q ∧
      RingHom.ker q' = (J.map ((c.ι P).comp t)).closure := by
  obtain ⟨c, hc, hw, hs⟩ := lift_fractions q hq.surjective d
  have hv : Localizes d.nums (q c.den) (d.ι Q) := by
    rw [hc]
    exact chart_localizes Q d
  exact ⟨c, localizes_quotient q hq t J hk _ _ (chart_localizes P c) hv hw hs⟩

end LocalPerfectoid.ScottishBook.Quot32
