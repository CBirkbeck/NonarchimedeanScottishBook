module

public import LocalPerfectoid.Questions.Q09.AnalyticSeries

/-! # Transport of analytic graph equations

Applying a topological ring isomorphism to the coefficients induces an
isomorphism of restricted series rings carrying the equations to the
corresponding equations. Both the quotient topology and the relation
criterion are preserved.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic

open TauCeti.Huber Topology Laurent

section Transport

variable {A B ι : Type} [CommRing A] [CommRing B] {a : ι → A} {b : ι → B}

/-- Transfer first Koszul exactness under an isomorphism of coefficient rings. -/
theorem Syzygy.of_equiv [Fintype ι] (e : A ≃+* B) (h : ∀ i, e (a i) = b i)
    (hb : Syzygy b) : Syzygy a := by
  intro c hc
  have h' : ∑ i, b i * e (c i) = 0 := by
    simpa only [map_sum, map_mul, h, map_zero] using congrArg e hc
  obtain ⟨w, hw⟩ := hb (e ∘ c) h'
  refine ⟨fun i j ↦ e.symm (w i j), fun i ↦ e.injective ?_⟩
  simp only [map_sum, map_mul, map_sub, RingEquiv.apply_symm_apply, h]
  exact hw i

variable [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [IsTopologicalRing B]

/-- Simultaneous transfer of closedness and uniformity for related ideals. -/
theorem quotient_of_equiv (e : A ≃+* B) (he : Continuous e) (he' : Continuous e.symm)
    (h : ∀ i, e (a i) = b i) (hc : IsClosed (Ideal.span (Set.range b) : Set B))
    (hu : IsUniform (relQuot b)) :
    IsClosed (Ideal.span (Set.range a) : Set A) ∧ IsUniform (relQuot a) := by
  have hl (i : ι) : e.toRingHom (a i) = b i := h i
  have hr (i : ι) : e.symm.toRingHom (b i) = a i := e.symm_apply_eq.mpr (h i).symm
  have hpre : (Ideal.span (Set.range a) : Set A) = e ⁻¹' (Ideal.span (Set.range b) : Set B) := by
    ext x
    constructor
    · exact fun hx ↦ map_mem_span _ hl hx
    · intro hx
      have hx' := map_mem_span e.symm.toRingHom hr (x := e x) hx
      change e.symm (e x) ∈ Ideal.span (Set.range a) at hx'
      rwa [RingEquiv.symm_apply_apply] at hx'
  let l := relMap e.toRingHom hl
  let r := relMap e.symm.toRingHom hr
  have hrl : r.comp l = RingHom.id _ := by
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (relMk a) (e.symm_apply_apply x)
  have hlr : l.comp r = RingHom.id _ := by
    apply RingHom.ext
    intro x
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact congrArg (relMk b) (e.apply_symm_apply x)
  exact ⟨hpre.symm ▸ hc.preimage he,
    IsUniform.of_ringEquiv (RingEquiv.ofRingHom r l hrl hlr)
      (relMap_cont (l := e.symm.toRingHom) he' hr) (relMap_cont (l := e.toRingHom) he hl)⟩

end Transport

variable {R S : Type} [CommRing R] [CommRing S] [TopologicalSpace R] [TopologicalSpace S]
  [IsTopologicalRing R] [IsTopologicalRing S] [IsHuberRing R] [IsHuberRing S]
  (e : R ≃+* S) (he : Continuous e) (he' : Continuous e.symm) {n : ℕ}
  (g : R) (f : Fin n → R)

/-- Coefficientwise transport of restricted series. -/
def seriesEquiv (n : ℕ) : Series n R ≃+* Series n S :=
  RingEquiv.ofRingHom (res n (f := e.toRingHom) he) (res n (f := e.symm.toRingHom) he')
    (RingHom.ext fun x ↦ Laurent.ext fun i ↦ by simp)
    (RingHom.ext fun x ↦ Laurent.ext fun i ↦ by simp)

include he he' in
theorem transport : GraphGood (e g) (e ∘ f) → GraphGood g f := by
  intro h
  exact quotient_of_equiv (seriesEquiv e he he' n)
    (res_cont n (f := e.toRingHom) he) (res_cont n (f := e.symm.toRingHom) he')
    (res_equations (l := e.toRingHom) he g f) h.1 h.2

include he he' in
theorem transport_syzygy :
    Syzygy (equations (e g) (e ∘ f)) → Syzygy (equations g f) :=
  Syzygy.of_equiv (seriesEquiv e he he' n) (res_equations (l := e.toRingHom) he g f)

end ScottishNine.Analytic
end
