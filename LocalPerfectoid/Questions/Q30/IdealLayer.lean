module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Detecting a layer of an ideal by multiplication

The image of `J` in `A / IJ` is a finite module annihilated by `I`.
Thus any layer detected inside it by multiplication is finitely generated
as soon as `A / I` is noetherian. This argument does not require
noetherianity of the ambient ring.
-/

public section
namespace ScottishThirty.Deformation

variable {A : Type*} [CommRing A] {I J : Ideal A}

/-- The module `J / IJ`, realized as a submodule of the quotient of the
ambient ring, is noetherian over the original ring. -/
theorem noetherian_layer (hn : IsNoetherianRing (A ⧸ I)) (hj : J.FG) :
    IsNoetherian A (Submodule.map (I * J).mkQ J) := by
  let N := Submodule.map (I * J).mkQ J
  have ht : Module.IsTorsionBySet A N I := by
    intro x r
    obtain ⟨a,ha,he⟩ := x.property
    apply Subtype.ext
    change r.val • x.val = 0
    rw [← he, ← map_smul]
    exact (Submodule.Quotient.mk_eq_zero (I * J)).mpr (Ideal.mul_mem_mul r.property ha)
  let := ht.module
  have : Module.Finite A N := Module.Finite.of_fg (Submodule.FG.map _ hj)
  have : Module.Finite (A ⧸ I) N :=
    Module.Finite.of_surjective ht.semilinearMap Function.surjective_id
  exact (ht.semilinearMap.isNoetherian_iff_of_bijective Function.bijective_id).mpr inferInstance

/-- A single element carrying `I` into `J` and detecting membership in
`J` modulo `IJ` suffices. -/
theorem fg_layer_of_element (hn : IsNoetherianRing (A ⧸ I)) (hj : J.FG)
    (hle : J ≤ I) {z : A} (hz : z ∈ I)
    (hzj : ∀ x ∈ I, z * x ∈ J)
    (h : ∀ x ∈ I, z * x ∈ I * J → x ∈ J) : I.FG := by
  let f : A →ₗ[A] A ⧸ (I * J) := (I * J).mkQ.comp (LinearMap.mulLeft A z)
  have hk : I ⊓ f.ker = J := by
    ext x
    constructor
    · rintro ⟨hx,hfx⟩
      exact h x hx ((Submodule.Quotient.mk_eq_zero (I * J)).mp (LinearMap.mem_ker.mp hfx))
    · intro hx
      exact ⟨hle hx,LinearMap.mem_ker.mpr
        ((Submodule.Quotient.mk_eq_zero (I * J)).mpr (Ideal.mul_mem_mul hz hx))⟩
  have hi : Submodule.map f I ≤ Submodule.map (I * J).mkQ J := by
    rintro _ ⟨x,hx,rfl⟩
    exact ⟨z * x,hzj x hx,rfl⟩
  have := noetherian_layer hn hj
  exact Submodule.fg_of_fg_map_of_fg_inf_ker f
    (Submodule.FG.of_le_of_isNoetherian hi) (by rw [hk]; exact hj)

/-- When the square of `I` lies in `J`, one can take any nonzero
class modulo `J` whose multiplication detects the layer. -/
theorem fg_layer (hn : IsNoetherianRing (A ⧸ I)) (hj : J.FG) (hle : J ≤ I)
    (hij : I * I ≤ J)
    (h : ∀ z ∈ I, z ∉ J → ∀ x ∈ I, z * x ∈ I * J → x ∈ J) : I.FG := by
  by_cases he : I ≤ J
  · rw [le_antisymm he hle]
    exact hj
  obtain ⟨z,hz,hz'⟩ := not_le_iff_exists_mem_notMem.mp he
  exact fg_layer_of_element hn hj hle hz
    (fun _ hx ↦ hij (Ideal.mul_mem_mul hz hx)) (h z hz hz')

end ScottishThirty.Deformation
