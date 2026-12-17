module
public import Mathlib.Topology.Algebra.Ring.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Mathlib.RingTheory.Ideal.Operations

/-! # Factoring bounded-section maps through the reduced closed fibre -/

@[expose] public section
namespace ScottishTwenty.Shell
open Function

variable {A B D E F : Type} [CommRing B] [CommRing D] [CommRing E] [CommRing F]

section
variable {j : B →+* D} (hj : Surjective j) {f : B →+* E} {k : D →+* E}
    (h : ∀ b, k (j b) = f b)

include hj h

lemma boundary_unique {l : D →+* E} (hl : ∀ b, l (j b) = f b) : l = k := by
  ext x
  obtain ⟨b, rfl⟩ := hj x
  rw [hl, h]

/-- Compare any two composites by testing them on the original sections. -/
lemma boundary_compare {E' : Type} [CommRing E'] {f' : B →+* E'} {k' : D →+* E'}
    (h' : ∀ b, k' (j b) = f' b) (u : E →+* F) (v : E' →+* F)
    (huv : ∀ b, u (f b) = v (f' b)) : u.comp k = v.comp k' := by
  ext x
  obtain ⟨b, rfl⟩ := hj x
  rw [RingHom.comp_apply, RingHom.comp_apply, h, h', huv]

lemma boundary_agree (u v : E →+* F) (huv : ∀ b, u (f b) = v (f b)) :
    u.comp k = v.comp k :=
  boundary_compare hj h h u v huv

lemma boundary_equivariant {G : Type} [SMul G B] [SMul G D] [SMul G E]
    (hjG : ∀ g : G, ∀ b, j (g • b) = g • j b) (hfG : ∀ g : G, ∀ b, f (g • b) = g • f b)
    (g : G) (x : D) : k (g • x) = g • k x := by
  obtain ⟨b, rfl⟩ := hj x
  rw [← hjG, h, h, hfG]

end

variable [CommRing A] [Algebra A B] [TopologicalSpace A] [IsTopologicalRing A]
    [TopologicalSpace E] [T1Space E] [IsReduced E]

omit [TopologicalSpace A] [IsTopologicalRing A] [TopologicalSpace E] [T1Space E] in
private lemma radical_kernel (g : A →+* E) : (RingHom.ker g).IsRadical := by
  rintro a ⟨n, hn⟩
  exact RingHom.mem_ker.mpr (eq_zero_of_pow_eq_zero (n := n)
    (by rw [← map_pow]; exact RingHom.mem_ker.mp hn))

/-- Only continuity on the scalars is required. -/
lemma boundary_kernel (d : A) (f : B →+* E) (hf : Continuous (f.comp (algebraMap A B)))
    (hd : f (algebraMap A B d) = 0) :
    ((Ideal.span {(d : A)}).radical.closure.map (algebraMap A B)).radical ≤ RingHom.ker f := by
  let g := f.comp (algebraMap A B)
  have hm : (Ideal.span {(d : A)}).radical ≤ RingHom.ker g :=
    (radical_kernel g).radical_le_iff.mpr ((Ideal.span_singleton_le_iff_mem _).mpr
      (RingHom.mem_ker.mpr hd))
  have hc : IsClosed (RingHom.ker g : Set A) :=
    (isClosed_singleton (x := (0 : E))).preimage hf
  apply (radical_kernel f).radical_le_iff.mpr
  rw [Ideal.map_le_iff_le_comap]
  exact closure_minimal (show ((Ideal.span {(d : A)}).radical : Set A) ⊆ RingHom.ker g from hm) hc

variable (d : A)
local notation "I" => Ideal.closure (Ideal.radical (Ideal.span {(d : A)}))
local notation "R" => A ⧸ (I)
/-- The boundary of a section descends uniquely to the reduced closed fibre,
with continuous scalar map for the quotient topology. -/
theorem boundary [Algebra (R) D] (j : B →+* D) (hj : Surjective j)
    (hc : ∀ a : A, j (algebraMap A B a) = algebraMap (R) D (Ideal.Quotient.mk (I) a))
    (hk : RingHom.ker j = ((I).map (algebraMap A B)).radical)
    (f : B →+* E) (hf : Continuous (f.comp (algebraMap A B)))
    (hd : f (algebraMap A B d) = 0) :
    ∃! k : D →+* E, (∀ b, k (j b) = f b) ∧ Continuous (k.comp (algebraMap (R) D)) := by
  have h : RingHom.ker j ≤ RingHom.ker f := hk.le.trans (boundary_kernel d f hf hd)
  let k := j.liftOfSurjective hj ⟨f, h⟩
  have he (b) : k (j b) = f b := j.liftOfSurjective_comp_apply hj ⟨f, h⟩ b
  refine ⟨k, ⟨he, ?_⟩, fun l hl ↦ boundary_unique hj he hl.1⟩
  apply (QuotientRing.isOpenQuotientMap_mk (I)).isQuotientMap.continuous_iff.mpr
  exact hf.congr fun a ↦ (he (algebraMap A B a)).symm.trans (congrArg k (hc a))

end ScottishTwenty.Shell
