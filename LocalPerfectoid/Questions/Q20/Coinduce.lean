module

public import Mathlib.RingTheory.Invariant.Basic
public import Mathlib.GroupTheory.Coset.Basic

/-! # Coinduced ring actions on products indexed by cosets -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Separation

open Function

namespace Coinduce

variable {G H : Type} [Group G] [Group H] (ρ : G →* H) (hi : Injective ρ)

local notation "I" => H ⧸ ρ.range
local notation "e" => (QuotientGroup.mk (1 : H) : I)

/-- The coset representatives are normalized at the identity. -/
private lemma representatives : ∃ r : I → H, (∀ i, (↑(r i) : I) = i) ∧ r e = 1 := by
  classical
  refine ⟨fun i ↦ if i = e then 1 else i.out, ?_, by simp⟩
  intro i
  dsimp only
  split
  · exact ‹i = e›.symm
  exact QuotientGroup.out_eq' i

include hi in
private lemma cocycle :
    ∃ (t : H → I → G) (r : I → H),
      (∀ i, t 1 i = 1) ∧
      (∀ h k i, t (h * k) i = t h i * t k (h⁻¹ • i)) ∧
      (∀ g, (ρ g)⁻¹ • e = e ∧ t (ρ g) e = g) ∧
      (∀ i, (r i)⁻¹ • i = e ∧ t (r i) i = 1) := by
  obtain ⟨r, hr, hr₀⟩ := representatives ρ
  have hx (h : H) (i : I) : (r i)⁻¹ * (h * r (h⁻¹ • i)) ∈ ρ.range := by
    apply QuotientGroup.eq.mp
    rw [hr]
    change i = h • (↑(r (h⁻¹ • i)) : I)
    rw [hr, smul_inv_smul]
  choose t ht using hx
  refine ⟨t, r, ?_, ?_, ?_, ?_⟩
  · intro i
    apply hi
    simp [ht]
  · intro h k i
    apply hi
    rw [map_mul, ht, ht, ht, mul_inv_rev, mul_smul]
    simp only [mul_assoc, mul_inv_cancel_left]
  · intro g
    have hg : (ρ g)⁻¹ • e = e := by
      change (↑((ρ g)⁻¹ * 1) : I) = e
      apply QuotientGroup.eq.mpr
      simp only [mul_one, inv_inv]
      exact ⟨_, rfl⟩
    exact ⟨hg, hi (by rw [ht, hg, hr₀, inv_one, one_mul, mul_one])⟩
  intro i
  have he : (r i)⁻¹ • i = e := by
    have hri : r i • e = i := by
      change (↑(r i * 1) : I) = i
      rw [mul_one, hr]
    exact inv_smul_eq_iff.mpr hri.symm
  exact ⟨he, hi (by rw [ht, he, hr₀, mul_one, inv_mul_cancel, map_one])⟩

variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] [MulSemiringAction G B]
    [SMulCommClass G A B] [Algebra.IsInvariant A B G]

include hi in
/-- The product over cosets carries an action of H with invariant ring A.
Evaluation at the identity coset intertwines the restriction to G with
the original action on B. -/
theorem product :
    ∃ _ : MulSemiringAction H (I → B),
      SMulCommClass H A (I → B) ∧ Algebra.IsInvariant A (I → B) H ∧
      ∀ (g : G) (x : I → B), (ρ g • x) e = g • x e := by
  obtain ⟨t, r, ht₁, htm, htg, htr⟩ := cocycle ρ hi
  let act : MulSemiringAction H (I → B) :=
    { smul h x i := t h i • x (h⁻¹ • i)
      one_smul x := funext fun i ↦ by
        change t 1 i • x ((1 : H)⁻¹ • i) = _
        simp [ht₁]
      mul_smul h k x := funext fun i ↦ by
        change t (h * k) i • x ((h * k)⁻¹ • i) = t h i • (t k (h⁻¹ • i) • x (k⁻¹ • h⁻¹ • i))
        rw [htm, mul_smul, mul_inv_rev, mul_smul]
      smul_zero h := funext fun i ↦ smul_zero _
      smul_one h := funext fun i ↦ smul_one _
      smul_add h x y := funext fun i ↦ smul_add _ _ _
      smul_mul h x y := funext fun i ↦ smul_mul' _ _ _ }
  have hs (h : H) (x : I → B) (i : I) : (h • x) i = t h i • x (h⁻¹ • i) := rfl
  have he (g : G) (x : I → B) : (ρ g • x) e = g • x e := by
    rw [hs, (htg g).1, (htg g).2]
  refine ⟨act, ⟨fun h a x ↦ funext fun i ↦ smul_comm (t h i) a (x (h⁻¹ • i))⟩, ?_, he⟩
  constructor
  intro x hx
  obtain ⟨a, ha⟩ := Algebra.IsInvariant.isInvariant (A := A) (G := G) (x e)
    (fun g ↦ (he g x).symm.trans (congrFun (hx _) e))
  refine ⟨a, funext fun i ↦ ?_⟩
  change algebraMap A B a = x i
  have hh := congrFun (hx (r i)) i
  rw [hs, (htr i).1, (htr i).2, one_smul] at hh
  exact ha.trans hh

end Coinduce

end ScottishTwenty.Separation
end
