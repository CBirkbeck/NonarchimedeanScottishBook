module
public import LocalPerfectoid.Shared.AlmostStep

/-! # Fractions with compatible roots up to integral units -/
@[expose] public section
namespace LocalPerfectoid.ScottishBook.Step
open TauCeti.Huber TauCeti.Perfectoid
variable {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [CommRing B] [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B] {p : ℕ} {a b : A}

omit [IsTateRing A] [IsTopologicalRing A] in
def Good (p : ℕ) (a : A) : Prop :=
  ∃ u : Aˣ, IsPowerBounded (u : A) ∧ IsPowerBounded (↑u⁻¹ : A) ∧
    ∃ r : ℕ → A, r 0 = a * (u : A) ∧ ∀ n, r (n+1)^p = r n

omit [IsTateRing B] in
theorem Good.map (h : Good p a) (f : A →+* B) (hf : Continuous f) : Good p (f a) := by
  obtain ⟨u,hu,hi,r,hr,ht⟩ := h
  exact ⟨Units.map f.toMonoidHom u,hu.map_of_isTateRing hf.continuousAt,
    hi.map_of_isTateRing hf.continuousAt,f ∘ r,by simp [hr],fun n => by
      simp only [Function.comp_apply,← map_pow,ht]⟩

omit [IsTopologicalRing A] [IsTateRing A] in
theorem Good.mul (h : Good p a) (k : Good p b) : Good p (a*b) := by
  obtain ⟨u,hu,hi,r,hr,ht⟩ := h
  obtain ⟨v,hv,hj,s,hs,hs'⟩ := k
  refine ⟨u*v,hu.mul hv,?_,fun n => r n*s n,?_,fun n => by rw [mul_pow,ht,hs']⟩
  · rw [mul_inv_rev,Units.val_mul]
    exact hj.mul hi
  · dsimp only; rw [hr,hs,Units.val_mul,mul_mul_mul_comm]

theorem good_of_roots (r : ℕ → A) (hr : r 0 = a) (ht : ∀ n, r (n+1)^p = r n) :
    Good p a := by
  have h : IsPowerBounded (1:A) := mem_powerBoundedSubring.mp (one_mem _)
  exact ⟨1,h,by simp,r,by simpa using hr,ht⟩

end LocalPerfectoid.ScottishBook.Step
