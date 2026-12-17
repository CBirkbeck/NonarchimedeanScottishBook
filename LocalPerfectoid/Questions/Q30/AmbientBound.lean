module
public import LocalPerfectoid.Questions.Q30.Dimension
public import LocalPerfectoid.Questions.Q30.Strong
public import LocalPerfectoid.Questions.Q30.Squares
public import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Testing a dimension bound by ideal membership

For a noetherian ring of dimension at most one, division by x up to
x-power torsion leaves an Artinian quotient. The resulting identity
in two elements descends at a rational cut by gluing relations.
-/
@[expose] public section
noncomputable section
namespace ScottishThirty.AmbientBound
open Filter

variable {R : Type} [CommRing R]

def test (g x y : R) : Prop :=
  ∀ᶠ n : ℕ in atTop, (x * y) ^ n ∈ Ideal.span {g, x ^ (n + 1), (x * y) ^ n * y}

private theorem quotient_artinian [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (x : R) :
    IsArtinianRing (R ⧸ (Ideal.span {x} ⊔ RingHom.ker (algebraMap R (Localization.Away x)))) := by
  let f := algebraMap R (Localization.Away x)
  let J := Ideal.span {x} ⊔ RingHom.ker f
  let q := Ideal.Quotient.mk J
  have hq : Function.Surjective q := Ideal.Quotient.mk_surjective
  rw [isArtinianRing_iff_krullDimLE_zero]
  apply Ring.KrullDimLE.mk₀
  intro I hI
  have hk : RingHom.ker q ≤ I.comap q := fun y hy ↦
    show q y ∈ I from (RingHom.mem_ker.mp hy).symm ▸ I.zero_mem
  have hM : (I.comap q).IsMaximal := by
    refine (Ring.krullDimLE_one_iff.mp inferInstance _ (hI.comap q)).resolve_left ?_
    intro hm
    rw [show RingHom.ker q = J from Ideal.mk_ker] at hk
    have h : I.comap q ∈ (RingHom.ker f).minimalPrimes :=
      ⟨⟨hI.comap q, le_sup_right.trans hk⟩, fun _ hP hle ↦ hm.2 ⟨hP.1, bot_le⟩ hle⟩
    rw [RingHom.ker_eq_comap_bot] at h
    obtain ⟨P, hP, _, he⟩ := Ideal.exists_comap_eq_of_mem_minimalPrimes f _ h
    have hx : x ∈ I.comap q :=
      (Ideal.span_singleton_le_iff_mem _).mp (le_sup_left.trans hk)
    rw [← he] at hx
    exact hP.ne_top (P.eq_top_of_isUnit_mem hx (IsLocalization.Away.algebraMap_isUnit x))
  have ht := Ideal.IsMaximal.map_of_surjective_of_ker_le hq hk
  rwa [Ideal.map_comap_of_surjective q hq] at ht

private theorem test_zero [IsNoetherianRing R] [Ring.KrullDimLE 1 R] (x y : R) :
    ∀ᶠ n : ℕ in atTop, (x * y) ^ n ∈ Ideal.span {x ^ (n + 1), (x * y) ^ n * y} := by
  let f := algebraMap R (Localization.Away x)
  let J := Ideal.span {x} ⊔ RingHom.ker f
  let q := Ideal.Quotient.mk J
  have := quotient_artinian x
  obtain ⟨m, z, hz⟩ := IsArtinian.exists_pow_succ_smul_dvd (q y) (1 : R ⧸ J)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
  simp only [smul_eq_mul, mul_one] at hz
  have h : y ^ m - y ^ (m + 1) * t ∈ J := Ideal.Quotient.eq_zero_iff_mem.mp (by
    rw [map_sub, map_mul, map_pow, map_pow, hz, sub_self])
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp h
  obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
  obtain ⟨⟨_, k, rfl⟩, hk⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers x)
    (Localization.Away x) v).mp (RingHom.mem_ker.mp hv)
  change x ^ k * v = 0 at hk
  filter_upwards [eventually_ge_atTop k, eventually_ge_atTop m] with n hn hm
  have hzero : x ^ n * v = 0 := by rw [← Nat.sub_add_cancel hn, pow_add, mul_assoc, hk, mul_zero]
  have h' := congrArg (fun u ↦ x ^ n * u * y ^ (n - m)) he
  simp only [mul_add, hzero, add_zero, mul_sub, sub_mul] at h'
  have hy : y ^ (n - m) * y ^ m = y ^ n := by rw [← pow_add, Nat.sub_add_cancel hm]
  apply Ideal.mem_span_pair.mpr
  refine ⟨a * y ^ (n - m), t, ?_⟩
  rw [mul_pow, pow_succ, ← hy]
  rw [pow_succ] at h'
  linear_combination h'

theorem test_of_quotient (g x y : R) [IsNoetherianRing (R ⧸ Ideal.span {g})]
    (hd : ringKrullDim (R ⧸ Ideal.span {g}) ≤ 1) : test g x y := by
  let q := Ideal.Quotient.mk (Ideal.span {g})
  have : Ring.KrullDimLE 1 (R ⧸ Ideal.span {g}) :=
    Ring.krullDimLE_iff.mpr (by simpa using hd)
  filter_upwards [test_zero (q x) (q y)] with n hn
  obtain ⟨a, b, h⟩ := Ideal.mem_span_pair.mp hn
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  let z := a * x ^ (n + 1) + b * ((x * y) ^ n * y)
  have he : (x * y) ^ n - z ∈ Ideal.span {g} := Ideal.Quotient.eq_zero_iff_mem.mp (by
    unfold q at h; simp only [z, map_sub, map_add, map_mul, map_pow, h, sub_self])
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp he
  exact Ideal.mem_span_insert.mpr ⟨c, z, Ideal.mem_span_pair.mpr ⟨a, b, rfl⟩,
    sub_eq_iff_eq_add.mp (hc.trans (mul_comm ..))⟩

/-- A prime chain of length three contradicts the identity for its successive witnesses. -/
theorem dimension_of_test [IsDomain R] (h : ∀ g : R, g ≠ 0 → ∀ x y, test g x y) :
    ringKrullDim R ≤ 2 := by
  rw [ringKrullDim_le_iff_isMaximal_height_le]
  intro M hM
  suffices M.height ≤ (↑(2 : ℕ) : ℕ∞) by simpa using WithBot.coe_le_coe.mpr this
  apply Ideal.height_le_iff.mpr
  intro Q hQ hQM
  change Q.height < ↑((1 : ℕ) + 1)
  rw [Nat.cast_add, Nat.cast_one, ENat.lt_add_one_iff (by simp)]
  apply (Ideal.height_le_iff (n := 1)).mpr
  intro P hP hPQ
  rw [Nat.cast_one, Order.lt_one_iff, Ideal.height_eq_zero_iff_eq_bot]
  by_contra hp
  obtain ⟨g, hg, hg'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬(Q : Set R) ⊆ P from hPQ.not_ge)
  obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp (show ¬(M : Set R) ⊆ Q from hQM.not_ge)
  obtain ⟨n, hn⟩ := (h g hg' x y).exists
  obtain ⟨c, z, hz, he⟩ := Ideal.mem_span_insert.mp hn
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.mp hz
  have e : x ^ n * (y ^ n * (1 - b * y) - a * x) = c * g := by
    rw [mul_pow, pow_succ] at he
    linear_combination he
  have hh := (hP.mem_or_mem (show x ^ n * (y ^ n * (1 - b * y) - a * x) ∈ P from
    e.symm ▸ P.mul_mem_left c hg)).resolve_left (fun h ↦ hx' (hP.mem_of_pow_mem n h))
  have hh' := Q.add_mem (hPQ.le hh) (Q.mul_mem_left a hx)
  rw [sub_add_cancel] at hh'
  have hj := (hQ.mem_or_mem hh').resolve_left (fun h ↦ hy' (hQ.mem_of_pow_mem n h))
  have h1 := M.add_mem (hQM.le hj) (M.mul_mem_left b hy)
  rw [sub_add_cancel] at h1
  exact hM.ne_top (M.eq_top_of_isUnit_mem h1 isUnit_one)

open Patching TauCeti.Huber
theorem glue_test {K B C D : Type} [NontriviallyNormedField K] [NormedCommRing B]
    [NormedCommRing C] [NormedCommRing D] [NormedAlgebra K B] [NormedAlgebra K C]
    [NormedAlgebra K D] [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsTateRing B] [IsTateRing C] [IsNoetherianRing D] {l : R →+* B} {r : R →+* C}
    (p : B →ₐ[K] D) (q : C →ₐ[K] D) (H : Cut l r p.toRingHom q.toRingHom)
    (hp : Endpoint p.toRingHom) (hq : Endpoint q.toRingHom)
    (g x y : R) (hB : IsNoetherianRing (B ⧸ Ideal.span {l g}))
    (hC : IsNoetherianRing (C ⧸ Ideal.span {r g}))
    (hl : test (l g) (l x) (l y)) (hr : test (r g) (r x) (r y)) : test g x y := by
  classical
  filter_upwards [hl, hr] with n h h'
  let E : Set R := {g, x ^ (n + 1), (x * y) ^ n * y}
  have hE : E.Finite := by unfold E; simp
  let : Fintype E := hE.fintype
  let f := (Subtype.val : E → R)
  have hf : Set.range f = E := Subtype.range_coe
  change (x * y) ^ n ∈ Ideal.span E
  rw [← hf]
  apply H.descend_tuple f (split_tuple p q H hp hq g hB hC f
    (by rw [hf]; exact Set.mem_insert _ _))
  · rw [Set.range_comp, hf]
    simpa only [E, Set.image_insert_eq, Set.image_singleton, map_mul, map_pow] using h
  · rw [Set.range_comp, hf]
    simpa only [E, Set.image_insert_eq, Set.image_singleton, map_mul, map_pow] using h'

end ScottishThirty.AmbientBound
end
