module
public import LocalPerfectoid.Questions.Q39.RadiusBoundary
import TauCeti.RingTheory.Huber.Henselian.Basic
import TauCeti.RingTheory.Henselian.Idempotent

/-! # Detecting units using a finite spectral boundary

An element whose boundary values avoid one cannot cross from below
one to above one while its complement is a unit. Otherwise the inverse
of the complement would yield a nontrivial idempotent by Hensel lifting.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic.Boundary
open TauCeti TauCeti.Huber Filter Topology

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B] [IsDomain B]

private lemma close_idempotent {a : B} (ha : IsPowerBounded a)
    (hd : IsTopologicallyNilpotent (a * a - a)) :
    IsTopologicallyNilpotent a ∨ IsTopologicallyNilpotent (1 - a) := by
  let x : powerBoundedSubring B := ⟨a, mem_powerBoundedSubring.mpr ha⟩
  obtain ⟨e, he, h⟩ := TauCeti.HenselianRing.exists_isIdempotentElem_sub_mem
    (topologicallyNilpotentIdeal B) (a := x) (mem_topologicallyNilpotentIdeal.mpr hd)
  have he' : IsIdempotentElem (e.val : B) := he.map (powerBoundedSubring B).subtype
  have h' : IsTopologicallyNilpotent (e.val - a) := mem_topologicallyNilpotentIdeal.mp h
  rcases he'.eq_zero_or_one with h₀ | h₁
  · left
    simpa [h₀] using h'.neg
  · exact Or.inr (h₁ ▸ h')

private lemma comparison {B : Type} [CommRing B] (v : MulRingSeminorm B)
    (hv : IsNonarchimedean v) {a z : B} (he : a - 1 = z * a) (ha : 0 < v a) (hz : v z ≠ 1) :
    (v a = 1 ∧ v (a - 1) < 1 ∧ v z < 1) ∨ (v a < 1 ∧ v (a - 1) = 1 ∧ 1 < v z) := by
  have h₁ := hv a (-1)
  rw [map_neg_eq_map, map_one, ← sub_eq_add_neg] at h₁
  have h₂ := hv (a - 1) 1
  rw [sub_add_cancel, map_one] at h₂
  have h₃ := hv a (-(a - 1))
  rw [map_neg_eq_map, ← sub_eq_add_neg, sub_sub_cancel, map_one] at h₃
  have h₄ : v (a - 1) = v z * v a := by rw [he, map_mul]
  rcases lt_or_gt_of_ne hz with hl | hg
  · have hlt := h₄.trans_lt (mul_lt_of_lt_one_left ha hl)
    rw [max_eq_left hlt.le] at h₃
    exact Or.inl ⟨le_antisymm ((le_max_iff.mp h₂).resolve_left hlt.not_ge) h₃,
      hlt.trans_le ((le_max_iff.mp h₂).resolve_left hlt.not_ge), hl⟩
  · have hgt := lt_of_lt_of_eq (lt_mul_of_one_lt_left ha hg) h₄.symm
    rw [max_eq_right hgt.le] at h₃
    exact Or.inr ⟨hgt.trans_le ((le_max_iff.mp h₁).resolve_left hgt.not_ge),
      le_antisymm ((le_max_iff.mp h₁).resolve_left hgt.not_ge) h₃, hg⟩

/-- If the boundary avoids the unit circle and meets its exterior, then
invertibility of the complement forces invertibility and strict exteriority
everywhere on the boundary. -/
theorem exterior {ι : Type} (v : ι → MulRingSeminorm B)
    (hna : ∀ i, IsNonarchimedean (v i)) (hreg : ∀ i x, x ≠ 0 → v i x ≠ 0)
    (hpb : ∀ x, IsPowerBounded x ↔ ∀ i, v i x ≤ 1)
    (htn : ∀ x, IsTopologicallyNilpotent x ↔ ∀ i, v i x < 1)
    {z : B} (hu : IsUnit (1 - z)) (hne : ∀ i, v i z ≠ 1)
    (j : ι) (hj : 1 < v j z) : IsUnit z ∧ ∀ i, 1 < v i z := by
  let a := (↑hu.unit⁻¹ : B)
  have ha : (1 - z) * a = 1 := hu.mul_val_inv
  have ha₀ := (isUnit_of_mul_isUnit_right (show IsUnit ((1 - z) * a) from ha.symm ▸
    isUnit_one)).ne_zero
  have he : a - 1 = z * a := by rw [sub_mul, one_mul] at ha; linear_combination ha
  have hc (i : ι) := comparison (v i) (hna i) he
    (lt_of_le_of_ne (apply_nonneg _ _) (hreg i a ha₀).symm) (hne i)
  have hp : IsPowerBounded a := (hpb a).mpr fun i ↦
    (hc i).elim (fun h ↦ h.1.le) (fun h ↦ h.1.le)
  have hd : IsTopologicallyNilpotent (a * a - a) := by
    apply (htn _).mpr
    intro i
    rw [show a * a - a = a * (a - 1) by ring, map_mul]
    rcases hc i with h | h
    · rw [h.1, one_mul]; exact h.2.1
    · rw [h.2.1, mul_one]; exact h.1
  rcases close_idempotent hp hd with h | h
  · refine ⟨?_, fun i ↦ ((hc i).resolve_left fun H ↦ ((htn _).mp h i).ne H.1).2.2⟩
    have h₁ : IsUnit (a - 1) := by simpa only [neg_sub] using h.isUnit_one_sub.neg
    rw [he] at h₁
    exact isUnit_of_mul_isUnit_left h₁
  · have h₁ := ((hc j).resolve_left fun H ↦ hj.not_ge H.2.2.le).2.1
    have h₂ := (htn _).mp h.neg j
    rw [neg_sub, h₁] at h₂
    exact (lt_irrefl _ h₂).elim

/-- A single finite list of positive powers of any small element detects
an exterior value even after multiplication by an arbitrary unit. -/
theorem avoid {B : Type} [CommRing B] [IsDomain B] {ι : Type} [Fintype ι]
    (v : ι → MulRingSeminorm B)
    (hreg : ∀ i x, x ≠ 0 → v i x ≠ 0) (c : B) (hc : c ≠ 0)
    (ht : ∀ i, v i c < 1) (b : Bˣ) {x : B} {j : ι} (hj : 1 < v j x) :
    ∃ i ≤ Fintype.card ι, ∃ m : ℕ, 0 < m ∧
      (∀ k, v k (c ^ (i + 1) * (b.val * x ^ m)) ≠ 1) ∧
      1 < v j (c ^ (i + 1) * (b.val * x ^ m)) := by
  let N := Fintype.card ι
  have hpos (i : ι) {a : B} (ha : a ≠ 0) : 0 < v i a :=
    lt_of_le_of_ne (apply_nonneg _ _) (hreg i a ha).symm
  have hc' := hpos j hc
  have hb' := hpos j b.ne_zero
  have hd : 0 < v j c ^ (N + 1) * v j b.val := mul_pos (pow_pos hc' _) hb'
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (v j c ^ (N + 1) * v j b.val)) hj
  have hm' := (div_lt_iff₀' hd).mp (hm.trans_le (pow_le_pow_right₀ hj.le (Nat.le_succ _)))
  let y := b.val * x ^ (m + 1)
  have hex : ∃ i : Fin (N + 1), ∀ k, v k (c ^ (i.val + 1) * y) ≠ 1 := by
    by_contra! h
    choose f hf using h
    obtain ⟨i, l, hil, hf'⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
    have h₁ := hf i
    have h₂ := hf l
    rw [hf', map_mul, map_pow] at h₁
    rw [map_mul, map_pow] at h₂
    have hy : v (f l) y ≠ 0 := fun h₀ ↦ by simp [h₀] at h₁
    have he := (pow_right_strictAnti₀ (hpos (f l) hc) (ht (f l))).injective
      (mul_right_cancel₀ hy (h₁.trans h₂.symm))
    exact hil (Fin.ext (Nat.succ.inj he))
  obtain ⟨i, hi⟩ := hex
  refine ⟨i.val, Nat.le_of_lt_succ i.isLt, m + 1, Nat.succ_pos _, hi, ?_⟩
  rw [map_mul, map_pow, map_mul, map_pow, ← mul_assoc]
  exact hm'.trans_le (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    ((pow_right_strictAnti₀ hc' (ht j)).antitone (Nat.succ_le_succ (Nat.le_of_lt_succ i.isLt)))
    hb'.le) (pow_nonneg (zero_le_one.trans hj.le) _))

omit [IsDomain B] in
theorem unitBound_of_bounded {x : B} (hx : IsPowerBounded x) : UnitBound x := by
  intro c n
  obtain ⟨t, ht⟩ := IsTateRing.exists_isPseudoUniformizer (A := B)
  have h : ∀ᶠ l : ℕ in atTop, ∀ i : Fin (n + 1), IsTopologicallyNilpotent (c i * t ^ l) := by
    rw [eventually_all]
    intro i
    have he : Tendsto (fun l : ℕ ↦ c i * t ^ l) atTop (𝓝 0) := by
      simpa using (show Tendsto (fun l : ℕ ↦ t ^ l) atTop (𝓝 0) from
        ht.isTopologicallyNilpotent).const_mul (c i)
    exact he.eventually (isOpen_setOf_isTopologicallyNilpotent.eventually_mem
      (show (0 : B) ∈ {x | IsTopologicallyNilpotent x} from IsTopologicallyNilpotent.zero))
  obtain ⟨l, hl⟩ := h.exists
  refine ⟨(ht.isUnit.pow l).unit, fun i hi m _ ↦ ?_⟩
  change IsUnit (1 - c i * (t ^ l * x ^ m))
  rw [← mul_assoc, mul_comm _ (x ^ m)]
  exact ((hx.pow m).isTopologicallyNilpotent_mul (hl ⟨i, Nat.lt_succ_of_le hi⟩)).isUnit_one_sub

end ScottishThirtyNine.Charts.Intrinsic.Boundary
end
