module
public import LocalPerfectoid.Questions.Q32.Desc32Tower
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Algebra.Module.SnakeLemma
import Mathlib.RingTheory.Ideal.Prod
import TauCeti.RingTheory.Huber.OpenMapping
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Descent of Laurent embeddings along a change of coefficients

The algebraic quotient by a coefficient ideal can be computed by tensoring
against the quotient of the coefficient ring. Flatness of the intersection
ensures injectivity of the resulting augmentation. Its range is detected by
membership in the extended ideal on the intersection, so it is closed when
that ideal is closed.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Desc32
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum LocalPerfectoid.Sparse
open Topology TensorProduct

variable {T : Type} [CommRing T]

section Algebra
variable {U V W D E : Type} [CommRing U] [CommRing V] [CommRing W] [CommRing D] [CommRing E]

theorem tmul_eq_iff [Algebra T U] (J : Ideal T) (x y : U) :
    (1 : T ⧸ J) ⊗ₜ[T] x = (1 : T ⧸ J) ⊗ₜ[T] y ↔ x - y ∈ J.map (algebraMap T U) := by
  let I := J.map (algebraMap T U)
  let e := Algebra.TensorProduct.quotIdealMapEquivQuotTensor U J
  change e (Ideal.Quotient.mk I x) = e (Ideal.Quotient.mk I y) ↔ x - y ∈ I
  rw [e.injective.eq_iff, Ideal.Quotient.eq]

theorem tmul_zero_iff [Algebra T U] (J : Ideal T) (x : U) :
    (1 : T ⧸ J) ⊗ₜ[T] x = 0 ↔ x ∈ J.map (algebraMap T U) := by
  simpa using tmul_eq_iff J x 0

theorem tmul_surjective [Algebra T U] (J : Ideal T) :
    Function.Surjective fun x : U => (1 : T ⧸ J) ⊗ₜ[T] x := by
  exact (Algebra.TensorProduct.quotIdealMapEquivQuotTensor U J).surjective.comp
    Ideal.Quotient.mk_surjective

theorem tmul_eq_iff_quot [Algebra T U] (J : Ideal T) (q : U →+* D)
    (hq : RingHom.ker q = J.map (algebraMap T U)) (x y : U) :
    (1 : T ⧸ J) ⊗ₜ[T] x = (1 : T ⧸ J) ⊗ₜ[T] y ↔ q x = q y := by
  rw [tmul_eq_iff, ← hq, RingHom.mem_ker, map_sub, sub_eq_zero]

/-- The exact condition needed on the overlap for injecting the quotient.
This is the snake lemma argument for a flat cokernel, applied to the particular
presentation of the quotient by an ideal in place of a free presentation. -/
theorem injective_quot [Algebra T U] [Algebra T V] [Algebra T W]
    (J : Ideal T) (ht : Function.Injective (J.subtype.rTensor W))
    (f : U →ₗ[T] V) (g : V →ₗ[T] W) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g) :
    Function.Injective (f.lTensor (T ⧸ J)) := by
  have := SnakeLemma.exact_δ'_left (J.subtype.rTensor U) (J.subtype.rTensor V) (J.subtype.rTensor W)
    (f.lTensor J) (g.lTensor J) (lTensor_exact J hex hg) (f.lTensor T) (g.lTensor T)
    (lTensor_exact T hex hg) (by simp) (by simp) (K₃ := Unit) 0 (by simpa using ht)
    (J.mkQ.rTensor U) (rTensor_exact _ (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective)
    (J.mkQ.rTensor V) (rTensor_exact _ (LinearMap.exact_subtype_mkQ J) J.mkQ_surjective)
    (LinearMap.lTensor_surjective J hg) (Module.Flat.lTensor_preserves_injective_linearMap _ hf)
    (f.lTensor (T ⧸ J)) (by simp) (LinearMap.rTensor_surjective _ J.mkQ_surjective)
  rw [Subsingleton.elim (SnakeLemma.δ' ..) 0] at this
  simpa using this

theorem descend [Algebra T U] [Algebra T V] [Algebra T W]
    (J : Ideal T) (f : U →ₗ[T] V) (g : V →ₗ[T] W) (hf : Function.Injective f)
    (hex : Function.Exact f g) (hg : Function.Surjective g)
    (ht : Function.Injective (J.subtype.rTensor W))
    (q : U →+* D) (r : V →+* E) (qs : Function.Surjective q)
    (hq : RingHom.ker q = J.map (algebraMap T U)) (hr : RingHom.ker r = J.map (algebraMap T V))
    (k : D →+* E) (h : ∀ x, r (f x) = k (q x)) :
    Function.Injective k ∧ r ⁻¹' Set.range k = g ⁻¹' (J.map (algebraMap T W) : Set W) := by
  have hinj := injective_quot J ht f g hf hex hg
  have he := lTensor_exact (T ⧸ J) hex hg
  constructor
  · intro x y hxy
    obtain ⟨x, rfl⟩ := qs x
    obtain ⟨y, rfl⟩ := qs y
    apply (tmul_eq_iff_quot J q hq x y).mp
    apply hinj
    rw [LinearMap.lTensor_tmul, LinearMap.lTensor_tmul, tmul_eq_iff_quot J r hr, h, h]
    exact hxy
  · ext v
    change (∃ x, k x = r v) ↔ g v ∈ J.map (algebraMap T W)
    rw [← tmul_zero_iff, ← LinearMap.lTensor_tmul, he]
    constructor
    · rintro ⟨d, hd⟩
      obtain ⟨x, rfl⟩ := qs d
      refine ⟨(1 : T ⧸ J) ⊗ₜ[T] x, ?_⟩
      rw [LinearMap.lTensor_tmul, tmul_eq_iff_quot J r hr, h, hd]
    · rintro ⟨a, ha⟩
      obtain ⟨x, rfl⟩ := tmul_surjective J a
      refine ⟨q x, ?_⟩
      rw [← h, ← tmul_eq_iff_quot J r hr, ← LinearMap.lTensor_tmul]
      exact ha

theorem map_prod (J : Ideal T) (a : T →+* U) (b : T →+* V) :
    J.map (a.prod b) = (J.map a).prod (J.map b) := by
  refine (Ideal.ideal_prod_eq _).trans ?_
  rw [Ideal.map_map, Ideal.map_map]
  rfl

end Algebra

section Strict
variable {D E : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
  [CompleteSpace D] [IsTopologicalRing D] [IsTateRing D] [CommRing E]
  [TopologicalSpace E] [IsTopologicalRing E] [TopologicalSpace.IsCompletelyMetrizableSpace E]

theorem closed_embedding (k : D →+* E) (hk : Continuous k) (hi : Function.Injective k)
    (hc : IsClosed (Set.range k)) : IsClosedEmbedding k := by
  let _ := k.toAlgebra
  have : ContinuousConstSMul D E := ⟨fun d => by
    simp only [Algebra.smul_def]
    exact continuous_const.mul continuous_id⟩
  have hs : IsStrictMap k :=
    (Algebra.linearMap D E).isStrictMap_of_isClosed_range_of_isTateRing hk.continuousAt hc
  exact ⟨isEmbedding_iff_isStrictMap_injective.mpr ⟨hs, hi⟩, hc⟩

end Strict

end LocalPerfectoid.ScottishBook.Desc32
