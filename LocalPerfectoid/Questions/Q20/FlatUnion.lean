module
public import LocalPerfectoid.Questions.Q20.FlatCompletion
public import LocalPerfectoid.Questions.Q20.FlatModule
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-! # Directed unions of covers on nilpotent thickenings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.FlatAt
open Function TensorProduct

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    {π : R} (n : ℕ)

local notation "I" => (Ideal.span (singleton π) ^ n)
local notation "Q" => (R ⧸ I)
local notation "ι" => (Algebra.TensorProduct.includeRight : T →ₐ[R] Q ⊗[R] T)

private lemma relation {κ : Type} [Fintype κ] (f : κ → R) (x : κ → T) (a : R) :
    (∑ j, Ideal.Quotient.mk I (f j) • ι (x j)) =
        algebraMap Q (Q ⊗[R] T) (Ideal.Quotient.mk I a) ↔
      ∃ b : T, (∑ j, f j • x j) - algebraMap R T a = π ^ n • b := by
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor T I
  have hi (r : R) : algebraMap Q (Q ⊗[R] T) (Ideal.Quotient.mk I r) =
      ι (algebraMap R T r) :=
    ((IsScalarTower.algebraMap_apply R Q (Q ⊗[R] T) r).symm.trans ((ι).commutes r).symm)
  simp only [Algebra.smul_def, hi, ← map_mul, ← map_sum]
  rw [← sub_eq_zero, ← map_sub]
  have hk (t : T) : ι t = 0 ↔ t ∈ (I).map (algebraMap R T) := by
    change e (Ideal.Quotient.mk _ t) = 0 ↔ _
    rw [map_eq_zero_iff e e.injective, Ideal.Quotient.eq_zero_iff_mem]
  rw [hk, Ideal.span_singleton_pow, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  rfl

variable {J : Type} {S : J → Type} [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
    (u : ∀ i, S i →ₐ[R] T) (hu : ∀ i, Injective (u i))
    (hc : ∀ {α : Type} [Finite α] (x : α → T), ∃ i, ∀ j, x j ∈ Set.range (u i))

include hu hc in
private theorem finite_relation {κ : Type} [Fintype κ] (f : κ → Q)
    (x : κ → Q ⊗[R] T) (a : Q) (h : (∑ j, f j • x j) = algebraMap Q (Q ⊗[R] T) a) :
    ∃ (i : J) (y : κ → Q ⊗[R] S i),
      (∀ j, (u i).toLinearMap.baseChange Q (y j) = x j) ∧
      (∑ j, f j • y j) = algebraMap Q (Q ⊗[R] S i) a := by
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  choose g hg using fun j ↦ Ideal.Quotient.mk_surjective (f j)
  have hs : Surjective ι := Algebra.TensorProduct.includeRight_surjective
    (R := R) (S := Q) T Ideal.Quotient.mk_surjective
  choose v hv using fun j ↦ hs (x j)
  obtain ⟨b, hb⟩ := (relation (π := π) n g v a).mp (by simp only [hg, hv]; exact h)
  obtain ⟨i, hi⟩ := hc (fun j : Option κ ↦ j.elim b v)
  obtain ⟨c, hc'⟩ : b ∈ Set.range (u i) := hi none
  choose w hw using fun j ↦ show v j ∈ Set.range (u i) from hi (some j)
  refine ⟨i, fun j ↦ (1 : Q) ⊗ₜ[R] w j, ?_, ?_⟩
  · intro j
    change (1 : Q) ⊗ₜ[R] (u i (w j)) = _
    rw [hw]
    exact hv j
  · have hwi := (relation (π := π) n g w a).mpr ⟨c, by
      apply hu i
      rw [map_sub, AlgHom.commutes, map_sum, map_smul, hc']
      simp only [map_smul, hw]
      exact hb⟩
    simpa only [hg] using! hwi

include hu hc in
/-- A union of subalgebras with a common stage for every finite subset.
Membership in the kernel modulo π^n descends after adjoining just one
additional witness, without assuming purity of the transition maps. -/
theorem of_union (hf : ∀ i, FlatAt π (S i)) : FlatAt π T := by
  apply of_mod
  intro n
  let Base := R ⧸ (Ideal.span {π}) ^ n
  change Module.FaithfullyFlat Base (Base ⊗[R] T)
  have ff (i) : Module.FaithfullyFlat Base (Base ⊗[R] S i) := by
    apply hf i
    refine ⟨n, ?_⟩
    rw [← map_pow, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.span_singleton_pow]
    exact Ideal.subset_span (Set.mem_singleton _)
  rw [Module.faithfullyFlat_iff]
  constructor
  · apply Module.Flat.of_forall_isTrivialRelation
    intro k f x hx
    obtain ⟨i, y, hy, he⟩ := finite_relation (π := π) n u hu hc f x 0
      (by rw [map_zero]; exact hx)
    rw [map_zero] at he
    obtain ⟨l, b, z, hb, hz⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero he
    refine ⟨l, b, fun j ↦ (u i).toLinearMap.baseChange Base (z j), ?_, hz⟩
    intro j
    rw [← hy j, hb, map_sum]
    simp only [map_smul]
    rfl
  · intro m hm h
    have h1 : (1 : Base ⊗[R] T) ∈ m • Submodule.span Base
        (Set.range (id : Base ⊗[R] T → Base ⊗[R] T)) := by
      rw [Set.range_id, Submodule.span_univ, h]
      trivial
    obtain ⟨a, ha, he⟩ := (Submodule.mem_ideal_smul_span_iff_exists_sum m _ _).mp h1
    obtain ⟨i, y, _, hy⟩ := finite_relation (π := π) n u hu hc
      (fun j : a.support ↦ a j.val) (fun j ↦ j.val) 1 (by
        rw [map_one]
        exact (Finset.sum_attach a.support (fun j ↦ a j • j)).trans he)
    rw [map_one] at hy
    apply Module.FaithfullyFlat.submodule_ne_top (R := Base) (M := Base ⊗[R] S i) hm
    have ht : (1 : Base ⊗[R] S i) ∈ m • (⊤ : Submodule Base (Base ⊗[R] S i)) := by
      rw [← hy]
      exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem_smul (ha j.val) (by trivial)
    rw [Ideal.smul_top_eq_map] at ht ⊢
    rw [(Ideal.eq_top_iff_one _).mpr ht]
    rfl

end ScottishTwenty.Purity.FlatAt
end
