module

public import LocalPerfectoid.Questions.Q20.TwentyAlgebra
public import Mathlib.RingTheory.Finiteness.Prod
public import Mathlib.RingTheory.Unramified.Basic
import Mathlib.Tactic.LinearCombination
public import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.Tactic.Ring

/-! # Doubling a Swan ring along a finitely generated radical ideal

A non-idempotent ideal of this type in a finite Swan algebra produces a
finite Swan algebra which is ramified. The construction does not require
that two be invertible.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary.Double
variable (A : Type) [CommRing A] {R : Type} [CommRing R] [Algebra A R] (J : Ideal R)

/-- Two copies of the affine scheme glued along the closed subscheme of J. -/
def ring : Subalgebra A (R × R) :=
  AlgHom.equalizer ((Ideal.Quotient.mkₐ A J).comp (AlgHom.fst A R R))
    ((Ideal.Quotient.mkₐ A J).comp (AlgHom.snd A R R))

lemma mem {x : R × R} : x ∈ ring A J ↔ x.1 - x.2 ∈ J :=
  Ideal.Quotient.eq

/-- Finite generation of the patching ideal suffices for module finiteness. -/
theorem finite [Module.Finite A R] (hJ : J.FG) : Module.Finite A (ring A J) := by
  have : Module.Finite R J := Module.Finite.iff_fg.mpr hJ
  have : Module.Finite A J := Module.Finite.trans R _
  let f : (R × J) →ₗ[A] (ring A J) :=
    { toFun := fun p ↦ ⟨(p.1 + p.2.val, p.1), (mem A J).mpr (by
        change p.1 + p.2.val - p.1 ∈ J
        rw [add_sub_cancel_left]
        exact p.2.property)⟩
      map_add' := by
        intro a b
        apply Subtype.ext
        exact Prod.ext (add_add_add_comm _ _ _ _) rfl
      map_smul' := by
        intro a b
        apply Subtype.ext
        exact Prod.ext (smul_add a b.1 b.2.val).symm rfl }
  apply Module.Finite.of_surjective f
  intro p
  refine ⟨(p.val.2, ⟨p.val.1 - p.val.2, (mem A J).mp p.property⟩), ?_⟩
  apply Subtype.ext
  exact Prod.ext (add_sub_cancel _ _) rfl

theorem swan (hs : SwanSeminormal R) (hJ : J.IsRadical) : SwanSeminormal (ring A J) := by
  intro x y h
  obtain ⟨u, hu, hu'⟩ := hs x.val.1 y.val.1 (congrArg (fun z ↦ z.val.1) h)
  obtain ⟨v, hv, hv'⟩ := hs x.val.2 y.val.2 (congrArg (fun z ↦ z.val.2) h)
  have h₂ : u ^ 2 - v ^ 2 ∈ J := by rw [hu, hv]; exact (mem A J).mp x.property
  have h₃ : u ^ 3 - v ^ 3 ∈ J := by rw [hu', hv']; exact (mem A J).mp y.property
  have huv : u - v ∈ J := by
    apply hJ
    refine ⟨3, ?_⟩
    rw [show (u - v) ^ 3 = 4 * (u ^ 3 - v ^ 3) - 3 * (u + v) * (u ^ 2 - v ^ 2) by ring]
    exact J.sub_mem (J.mul_mem_left _ h₃) (J.mul_mem_left _ h₂)
  exact ⟨⟨(u, v), (mem A J).mpr huv⟩, Subtype.ext (Prod.ext hu hv), Subtype.ext (Prod.ext hu' hv')⟩

theorem idempotent [Algebra.FormallyUnramified A (ring A J)] : J ^ 2 = J := by
  let k := Ideal.Quotient.mk (J ^ 2)
  let I := J.map k
  have hI : I ^ 2 = ⊥ := by
    unfold I
    rw [← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker]
    exact fun _ ha ↦ Ideal.Quotient.eq_zero_iff_mem.mpr ha
  let l := (Ideal.Quotient.mkₐ A (J ^ 2)).comp ((AlgHom.fst A R R).comp (ring A J).val)
  let r := (Ideal.Quotient.mkₐ A (J ^ 2)).comp ((AlgHom.snd A R R).comp (ring A J).val)
  have he : l = r := by
    apply Algebra.FormallyUnramified.comp_injective I hI
    refine AlgHom.ext fun x ↦ Ideal.Quotient.eq.mpr ?_
    change k x.val.1 - k x.val.2 ∈ I
    rw [← map_sub]
    exact Ideal.mem_map_of_mem k ((mem A J).mp x.property)
  refine le_antisymm (Ideal.pow_le_self (by decide)) ?_
  intro x hx
  let y : ring A J := ⟨(x, 0), (mem A J).mpr (by simpa)⟩
  have hy : k x = k 0 := DFunLike.congr_fun he y
  exact Ideal.Quotient.eq_zero_iff_mem.mp (hy.trans (map_zero k))

private def diagonal : R →ₐ[A] ring A J where
  toFun r := ⟨(r, r), (mem A J).mpr (by simp)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl
  commutes' _ := rfl

private lemma idempotents {S : Type} [CommRing S] {I : Ideal S} (h : I ^ 2 = ⊥)
    {x y : S} (hx : x * x = x) (hy : y * y = y) (hxy : x - y ∈ I) : x = y := by
  have hs : (x - y) ^ 2 = 0 := by
    have he := Ideal.pow_mem_pow hxy 2
    rw [h] at he
    exact he
  apply sub_eq_zero.mp
  calc
    x - y = (x - y) ^ 3 := by
      linear_combination (3 * y - x - 1) * hx + (y + 1 - 3 * x) * hy
    _ = 0 := by rw [pow_succ, hs, zero_mul]

theorem unramified_iff (hJ : J.FG) :
    Algebra.FormallyUnramified A (ring A J) ↔ Algebra.FormallyUnramified A R ∧ J ^ 2 = J := by
  constructor
  · intro h
    refine ⟨Algebra.FormallyUnramified.of_surjective
      ((AlgHom.fst A R R).comp (ring A J).val) ?_, idempotent A J⟩
    intro r
    exact ⟨diagonal A J r, rfl⟩
  rintro ⟨hR, h⟩
  obtain ⟨e, he, he'⟩ := Submodule.exists_mem_and_smul_eq_self_of_fg_of_le_smul J J hJ
    (by change J ≤ J * J; rw [← pow_two, h])
  let u : ring A J := ⟨(e, 0), (mem A J).mpr (by simpa)⟩
  have hu : u * u = u := Subtype.ext (Prod.ext (he' e he) (zero_mul _))
  rw [Algebra.FormallyUnramified.iff_comp_injective]
  intro S _ _ I hI f g hfg
  have hdiag : f.comp (diagonal A J) = g.comp (diagonal A J) :=
    Algebra.FormallyUnramified.comp_injective I hI
      (AlgHom.ext (fun r ↦ DFunLike.congr_fun hfg (diagonal A J r)))
  have heq (r : R) : f (diagonal A J r) = g (diagonal A J r) := DFunLike.congr_fun hdiag r
  have hu' : f u = g u := idempotents hI (by rw [← map_mul, hu]) (by rw [← map_mul, hu])
    (Ideal.Quotient.eq.mp (DFunLike.congr_fun hfg u))
  refine AlgHom.ext fun z ↦ ?_
  have hz : z = u * diagonal A J (z.val.1 - z.val.2) + diagonal A J z.val.2 := by
    apply Subtype.ext
    refine Prod.ext ?_ ?_
    · change z.val.1 = e * (z.val.1 - z.val.2) + z.val.2
      rw [show e * _ = _ from he' _ ((mem A J).mp z.property), sub_add_cancel]
    · change z.val.2 = 0 * (z.val.1 - z.val.2) + z.val.2
      simp
  rw [hz, map_add, map_add, map_mul, map_mul, hu', heq, heq]

/-- One radical finitely generated ideal suffices to test a proposed
counterexample, over a quotient of the base or any finite Swan algebra. -/
theorem witness [Module.Finite A R] (hs : SwanSeminormal R) (hJ : J.IsRadical)
    (hf : J.FG) (hne : J ^ 2 ≠ J) :
    Module.Finite A (ring A J) ∧ SwanSeminormal (ring A J) ∧
      ¬Algebra.FormallyUnramified A (ring A J) :=
  ⟨finite A J hf, swan A J hs hJ, fun h ↦ hne ((unramified_iff A J hf).mp h).2⟩

end ScottishTwenty.Ordinary.Double
end
