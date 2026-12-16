module
public import LocalPerfectoid.Questions.Q20.TraceRank
public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.RingTheory.Nilpotent.Basic

/-! # Geometric reducedness from the group trace -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Matrix

set_option maxHeartbeats 1200000

variable {K D ι : Type} [Field K] [CommRing D] [Algebra K D]

/-- A unit trace minor whose rows already give a basis forces reducedness
over a field. Nilpotent elements pair to zero under the orbit sum. -/
theorem reduced_of_minor
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G D]
    (t : D →ₗ[K] K) (ht : ∀ x, algebraMap K D (t x) = ∑ g : G, g • x)
    (b : ι → D) {r : ℕ} (u v : Fin r → ι) (h : IsUnit (minor t b u v))
    (a : Module.Basis (Fin r) K D) (ha : ∀ i, a i = b (u i)) :
    IsReduced D := by
  constructor
  intro x hx
  cases subsingleton_or_nontrivial D with
  | inl h => exact Subsingleton.elim _ _
  | inr hD =>
    have hn (y : D) : t (x*y) = 0 := by
      have he : IsNilpotent (algebraMap K D (t (x*y))) := by
        rw [ht]
        apply isNilpotent_sum
        intro g _
        obtain ⟨n,hn⟩ := hx
        refine ⟨n,?_⟩
        change (MulSemiringAction.toRingHom G D g (x*y))^n = 0
        rw [←map_pow,mul_pow,hn,zero_mul,map_zero]
      obtain ⟨n,hn⟩ := he
      have hm : (t (x*y))^n = 0 :=
        (algebraMap K D).injective (by rw [map_pow,hn,map_zero])
      exact eq_zero_of_pow_eq_zero hm
    let M := Matrix.of fun i j ↦ t (b (u i) * b (v j))
    have hm : IsUnit M := (Matrix.isUnit_iff_isUnit_det _).mpr h
    let l : D →ₗ[K] (Fin r → K) := LinearMap.pi fun j ↦
      t.comp (LinearMap.mulRight K (b (v j)))
    have hi : LinearIndependent K (l ∘ a) := by
      rw [show (l ∘ a) = M.row from funext fun i ↦ by rw [Function.comp_apply,ha]; rfl]
      exact Matrix.linearIndependent_rows_of_isUnit hm
    have hl : l x = 0 := funext fun j ↦ hn _
    have hc : ∀ i, a.repr x i = 0 := by
      apply Fintype.linearIndependent_iff.mp hi (fun i ↦ a.repr x i)
      simp only [Function.comp_apply,←map_smul,←map_sum,a.sum_repr,hl]
    rw [←a.sum_repr x]
    simp [hc]

end ScottishTwenty.Shell
end
