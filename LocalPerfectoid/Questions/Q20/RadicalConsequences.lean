module

public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-! # Maps from rings with idempotent radical ideals to noetherian rings

Every image element in a noetherian ring generates an idempotent
principal ideal. This applies to abstract ring maps and rules out
nonconstant formal arcs with arbitrary residue extensions.
-/

@[expose] public section
namespace ScottishTwenty.Ordinary
open IsLocalRing

variable {A B : Type*} [CommRing A] [CommRing B]
    (h : ∀ J : Ideal A, J.IsRadical → J * J = J)
    (f : A →+* B)

include h

/-- If the extension of the radical of a principal ideal to the target
is finitely generated, it is already the extended principal ideal. -/
theorem mapped_radical_eq (x : A)
    (hfg : ((Ideal.span {x}).radical.map f).FG) :
    (Ideal.span {x}).radical.map f = Ideal.span {f x} := by
  have heq : IsIdempotentElem ((Ideal.span {x}).radical.map f) := by
    unfold IsIdempotentElem
    rw [← Ideal.map_mul, h _ (Ideal.radical_isRadical _)]
  obtain ⟨e, he, he'⟩ := (Ideal.isIdempotentElem_iff_of_fg _ hfg).mp heq
  apply le_antisymm
  · have hem : e ∈ (Ideal.span {x}).radical.map f := by
      rw [he', Ideal.submodule_span_eq]
      exact Ideal.mem_span_singleton_self _
    have hmr := Ideal.map_radical_le f hem
    rw [Ideal.map_span, Set.image_singleton] at hmr
    obtain ⟨n, hn⟩ := hmr
    rw [he']
    apply (Submodule.span_singleton_le_iff_mem _ _).mpr
    rw [← he.pow_succ_eq n, pow_succ]
    exact Ideal.mul_mem_right e _ hn
  · rw [Ideal.span_le, Set.singleton_subset_iff]
    exact Ideal.mem_map_of_mem _ (Ideal.le_radical (Ideal.mem_span_singleton_self _))

variable [IsNoetherianRing B]

/-- The image consists of von Neumann regular elements, even when the
target has nilpotents and the map is neither surjective nor finite. -/
theorem image_regular (x : A) : f x ^ 2 ∣ f x := by
  have heq := mapped_radical_eq h f x (IsNoetherian.noetherian _)
  rw [sq, ← Ideal.mem_span_singleton, ← Ideal.span_singleton_mul_span_singleton,
    ← heq, ← Ideal.map_mul, h _ (Ideal.radical_isRadical _), heq]
  exact Ideal.mem_span_singleton_self _

/-- The conclusion for a DVR holds for every noetherian local target. -/
theorem local_centre [IsLocalRing B] : (maximalIdeal B).comap f = RingHom.ker f := by
  ext x
  rw [Ideal.mem_comap, RingHom.mem_ker]
  constructor
  · intro hx
    obtain ⟨a, ha⟩ := image_regular h f x
    have ha' : f x * (1 - f x * a) = 0 := by
      rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← ha, sub_self]
    have hu := isUnit_or_isUnit_of_add_one (show f x * a + (1 - f x * a) = 1 by simp)
    rcases hu with hu | hu
    · exact False.elim ((mem_maximalIdeal _ |>.mp hx) (isUnit_of_mul_isUnit_left hu))
    · exact hu.mul_right_cancel (ha'.trans (zero_mul _).symm)
  · intro hx
    rw [hx]
    exact Ideal.zero_mem _

omit [IsNoetherianRing B] in
/-- In particular there is no nonconstant abstract DVR arc through its
closed point. There is no assumption on the residue field. -/
theorem no_dvr_arc [IsDomain B] [IsDiscreteValuationRing B]
    (x : A) (hx : f x ∈ maximalIdeal B) : f x = 0 := by
  rw [← RingHom.mem_ker, ← local_centre h f]
  exact hx

/-- Any nilpotent in the image is zero. -/
theorem nilpotent_image_zero (x : A) (hx : IsNilpotent (f x)) : f x = 0 := by
  have hpow (n : ℕ) : f x ^ n ∣ f x := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      apply Dvd.dvd.trans (mul_dvd_mul ih (dvd_refl _))
      rw [← sq]
      exact image_regular h f x
  obtain ⟨n, hn⟩ := hx
  have hh := hpow n
  rwa [hn, zero_dvd_iff] at hh

/-- No reducedness hypothesis is required on a noetherian quotient. -/
theorem noetherian_reduced (hf : Function.Surjective f) : IsReduced B where
  eq_zero b hb := by
    obtain ⟨x, rfl⟩ := hf b
    exact nilpotent_image_zero h f x hb

theorem noetherian_artinian (hf : Function.Surjective f) : IsArtinianRing B := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
  intro P hP
  refine Ideal.isMaximal_iff.mpr ⟨hP.one_notMem, fun J b hPJ hb hb' ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hf b
  obtain ⟨a, ha⟩ := image_regular h f x
  have ha' : f x * (1 - f x * a) = 0 := by rw [mul_sub, mul_one, ← mul_assoc, ← sq, ← ha, sub_self]
  have h1 := (hP.mem_or_mem (ha'.symm ▸ P.zero_mem)).resolve_left hb
  simpa using J.add_mem (hPJ h1) (J.mul_mem_right a hb')

/-- Every noetherian quotient is the finite product of its residue fields. -/
theorem noetherian_product (hf : Function.Surjective f) :
    Finite (MaximalSpectrum B) ∧
    Nonempty (B ≃+* ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal) := by
  have := noetherian_reduced h f hf
  have := noetherian_artinian h f hf
  exact ⟨inferInstance, ⟨(IsArtinianRing.equivPi B).toRingEquiv⟩⟩

/-- Equivalent formulation directly for quotient rings. -/
theorem noetherian_quotient (I : Ideal A) [IsNoetherianRing (A ⧸ I)] :
    Finite (MaximalSpectrum (A ⧸ I)) ∧
    Nonempty ((A ⧸ I) ≃+* ∀ m : MaximalSpectrum (A ⧸ I), (A ⧸ I) ⧸ m.asIdeal) :=
  noetherian_product h _ (Ideal.Quotient.mk_surjective (I := I))

end ScottishTwenty.Ordinary
