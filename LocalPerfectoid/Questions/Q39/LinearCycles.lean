module
public import LocalPerfectoid.Questions.Q39.Transfer

/-! # Extending and projecting numerator cycles along a ring map -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts
namespace Projection

variable {R S α : Type} [CommRing R] [CommRing S] [Algebra R S]
  {k : ℕ} (f : α → R)

omit [Algebra R S] in
private theorem transfer_alt (φ : R →+ S) (x : Cochains R α k) (hx : Alternates x) :
    Alternates (φ ∘ x) := by
  refine (adj_iff _).mpr fun t u h ↦ ?_
  obtain ⟨hz, he⟩ := (adj_iff x).mp hx t u h
  simp only [Function.comp_apply, he, map_neg]
  exact ⟨fun h' ↦ by subst u; rw [hz rfl, map_zero, neg_zero], trivial⟩

theorem extend (x : cycles f 1 k) :
    algebraMap R S ∘ x.val ∈ cycles (algebraMap R S ∘ f) 1 k := by
  refine ⟨⟨transfer_alt (algebraMap R S).toAddMonoidHom _ x.property.1.1, fun t ↦ ?_⟩,
    LinearMap.mem_ker.mpr ?_⟩
  · have ht := Ideal.mem_map_of_mem (algebraMap R S) (x.property.1.2 t)
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp] at ht
    exact ht
  funext t
  have h := congrArg (algebraMap R S) (congrFun (LinearMap.mem_ker.mp x.property.2) t)
  simpa only [differential_apply, Function.comp_apply, Pi.zero_apply, map_sum, map_mul,
    map_pow, map_neg, map_one, map_zero] using h

private theorem return_mem (L : S →ₗ[R] R) (I : Ideal R) {z : S}
    (h : z ∈ I.map (algebraMap R S)) : L z ∈ I := by
  suffices h' : ∀ a : S, L (z * a) ∈ I by simpa using h' 1
  change z ∈ Submodule.span S (algebraMap R S '' (I : Set R)) at h
  induction h using Submodule.span_induction with
  | mem b hb =>
    obtain ⟨x, hx, rfl⟩ := hb
    intro a
    rw [← Algebra.smul_def, map_smul]
    exact I.mul_mem_right _ hx
  | zero => simp
  | add x y _ _ hx hy =>
    intro a
    rw [add_mul, map_add]
    exact I.add_mem (hx a) (hy a)
  | smul a x _ hx =>
    intro b
    rw [smul_eq_mul, mul_comm a, mul_assoc]
    exact hx _

theorem project_mem (L : S →ₗ[R] R) (x : cycles (algebraMap R S ∘ f) 1 k) :
    L ∘ x.val ∈ cycles f 1 k := by
  refine ⟨⟨transfer_alt L.toAddMonoidHom _ x.property.1.1, fun t ↦ ?_⟩,
    LinearMap.mem_ker.mpr ?_⟩
  · apply return_mem
    rw [Ideal.map_pow, Ideal.map_span, ← Set.range_comp]
    exact x.property.1.2 t
  funext t
  have h := congrArg L (congrFun (LinearMap.mem_ker.mp x.property.2) t)
  have hl (r : R) (s : S) : L (algebraMap R S r * s) = r * L s := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul]
  simp only [differential_apply, map_sum, Pi.zero_apply, map_zero, Function.comp_apply,
    pow_one] at h ⊢
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← hl, map_mul (algebraMap R S), map_pow (algebraMap R S), map_neg (algebraMap R S), map_one]

def project (L : S →ₗ[R] R) :
    cycles (algebraMap R S ∘ f) 1 k →+ cycles f 1 k where
  toFun x := ⟨_, project_mem f L x⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero L)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add L _ _)

end Projection
end ScottishThirtyNine.Charts
end
