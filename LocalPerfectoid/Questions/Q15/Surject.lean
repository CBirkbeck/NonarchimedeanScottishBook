module
public import LocalPerfectoid.Questions.Q15.Chains
public import TauCeti.RingTheory.AdicCompletion.Pi
public import Mathlib.RingTheory.AdicCompletion.Functoriality

/-! # Adic lifting onto a submodule

The submodule may have the intrinsic adic topology. Only its separatedness
is used, which follows directly from separatedness of the ambient module.
-/

@[expose] public section
namespace ScottishFifteen

variable {A M : Type} [CommRing A] [AddCommGroup M] [Module A M] (π : A)

private theorem sep_sub [IsHausdorff (Ideal.span {π}) M] (L : Submodule A M) :
    IsHausdorff (Ideal.span {π}) L := by
  refine ⟨fun x hx ↦ Subtype.ext (IsHausdorff.haus (I := Ideal.span {π}) inferInstance x.val ?_)⟩
  intro i
  specialize hx i
  rw [SModEq.sub_mem, sub_zero, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hx ⊢
  obtain ⟨y, _, rfl⟩ := hx
  exact ⟨y.val, Submodule.mem_top, rfl⟩

theorem surject_sub [IsAdicComplete (Ideal.span {π}) A] [IsHausdorff (Ideal.span {π}) M]
    {n : ℕ} (L : Submodule A M) (f : (Fin n → A) →ₗ[A] M) (h : ∀ x, f x ∈ L)
    (hs : ∀ a ∈ L, ∃ x, ∃ y ∈ L, a - f x = π • y) : L ≤ f.range := by
  have := sep_sub π L
  let g := f.codRestrict L h
  have hg : Function.Surjective g := by
    apply surjective_of_mkQ_comp_surjective (I := Ideal.span {π})
    intro z
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨x, y, hy, he⟩ := hs a.val a.property
    refine ⟨x, Eq.symm ((Submodule.Quotient.eq _).mpr ?_)⟩
    have hs' : a - g x = π • (⟨y, hy⟩ : L) := Subtype.ext he
    rw [hs']
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) Submodule.mem_top
  intro a ha
  obtain ⟨x, hx⟩ := hg ⟨a, ha⟩
  exact ⟨x, congrArg Subtype.val hx⟩

end ScottishFifteen
