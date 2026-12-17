module

public import LocalPerfectoid.Questions.Q40.DualFrames
public import Mathlib.RingTheory.GradedAlgebra.Basic

/-! # Perfectoidness by a degree shift on a graded tower

Mathlib's internal graded rings describe Laurent polynomial sections,
including those with nonsplit homogeneous summands. The norm assumption
is coefficientwise power-boundedness, as for a family of Gauss norms.
-/

@[expose] public section
noncomputable section
namespace ScottishForty.GradedTower
open TauCeti TauCeti.Huber TauCeti.Perfectoid DirectSum

variable {R B : Type} [CommRing R] [CommRing B]
    {Γ : Type} [AddCommGroup Γ] [DecidableEq Γ]
    {A : ℕ → Type} [∀ n, CommRing (A n)]
    (G : ∀ n, Γ → AddSubgroup (A n)) [∀ n, GradedRing (G n)]
    (f : ∀ n, A n →+* B) (p : ℕ) (ρ : R →+* B)

private theorem contract
    (h₀ : ∀ n, ∀ x ∈ G n 0, f n x ∈ ρ.range)
    {n : ℕ} {d : Γ} {y v : A n} (hy : y ∈ G n (p • d)) (hv : v ∈ G n (-d)) :
    f n y * f n v ^ p ∈ ρ.range := by
  have h := SetLike.mul_mem_graded hy (SetLike.pow_mem_graded p hv)
  rw [smul_neg,add_neg_cancel] at h
  rw [← map_pow,← map_mul]
  exact h₀ n _ h

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
    [CompleteSpace R] [T2Space R] [Fact p.Prime] [IsPerfectoidTateRing p R]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [CompleteSpace B] [T2Space B] [IsUniform B]

/-- A degree shift by p at each stage suffices. The finite-level degree-zero
elements belong to a common perfectoid coefficient ring, and opposite weights
have dual frames with integral pairings. The grading need only exist on
the dense algebraic stages. -/
theorem perfectoid (hc : Continuous ρ)
    (h₀ : ∀ n, ∀ x ∈ G n 0, f n x ∈ ρ.range)
    (hd : Dense (⋃ n, Set.range (f n)))
    (hb : ∀ n x, IsPowerBounded (f n x) →
      ∀ d, IsPowerBounded (f n (GradedRing.proj (G n) d x)))
    (hs : ∀ n d, ∀ x ∈ G n d, ∃ y ∈ G (n+1) (p • d), f (n+1) y = f n x)
    (hf : ∀ n d, ∃ (m : ℕ) (u v : Fin m → A n),
      (∑ j, u j * v j = 1) ∧ (∀ j, IsPowerBounded (f n (u j * v j))) ∧
      ∀ j, v j ∈ G n (-d)) :
    IsPerfectoidTateRing p B := by
  classical
  apply Monomial.perfectoid_of_dual_frames p ρ hc
  apply (hd.preimage (isOpen_powerBoundedSubring B).isOpenMap_subtypeVal).mono
  intro x hx
  obtain ⟨n,a,ha⟩ := Set.mem_iUnion.mp hx
  let s := (decompose (G n) a).support
  let e := (Fintype.equivFin s).symm
  let X (d : Γ) : powerBoundedSubring B :=
    ⟨_, mem_powerBoundedSubring.mpr (hb n a (ha.symm ▸ mem_powerBoundedSubring.mp x.property) d)⟩
  refine ⟨_,fun i ↦ X (e i),?_,?_⟩
  · rw [Fintype.sum_equiv e (fun i ↦ X (e i)) (fun d : s ↦ X d) (fun _ ↦ rfl)]
    apply Subtype.ext
    change x.val = (powerBoundedSubring B).subtype _
    rw [map_sum,← ha,← sum_support_decompose (G n) a,map_sum]
    exact (Finset.sum_attach s (fun d ↦ f n (GradedRing.proj (G n) d a))).symm
  · intro i
    let d : Γ := e i
    obtain ⟨y,hy,he⟩ := hs n d _ (decompose (G n) a d).property
    obtain ⟨m,u,v,h,hb',hv⟩ := hf (n+1) d
    refine ⟨m,fun j ↦ f (n+1) (u j),fun j ↦ f (n+1) (v j),?_,?_,?_⟩
    · simp only [←map_mul,←map_sum,h,map_one]
    · intro j
      rw [←map_mul]
      exact hb' j
    · intro j
      change f n (decompose (G n) a d) * _ ∈ _
      rw [← he]
      exact contract G f p ρ h₀ hy (hv j)

end ScottishForty.GradedTower
end
