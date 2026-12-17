module
public import LocalPerfectoid.Questions.Q20.TubeRoot

/-! # Frobenius division inside a union of modifications -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Purity.Tube
open Polynomial Function TauCeti
open scoped nonZeroDivisors

variable {M K : Type} [CommRing M] [CommRing K] [Algebra M K]
    {p : ℕ} [hp : Fact p.Prime] {π : M} (hd : π ^ p ∣ (p : M))
    (hf : Bijective (frobeniusModPow p hd))

variable (L : Subalgebra M K)
local notation "v" => algebraMap M L π

theorem part_le {x : K} (hx : x ∈ L) : part M x ≤ L := by
  rw [part, ← Algebra.adjoin_singleton_eq_range_aeval]
  exact Algebra.adjoin_le (Set.singleton_subset_iff.mpr hx)

theorem in_part (M : Type) [CommRing M] [Algebra M K] (x : K) : x ∈ part M x :=
  ⟨X, aeval_X x⟩

include hf in
lemma divide_root {u q : M} (hr : u ^ p ∈ M⁰)
    (h : ∀ a, u ^ p ∣ q ^ p * a → u ^ p ∣ a)
    (hi : Injective (algebraMap M K)) {x : K} (hx : algebraMap M K u * x = algebraMap M K q)
    (hxL : x ∈ L) (a b : part M (x ^ p))
    (hab : a ^ p = algebraMap M (part M (x ^ p)) (π ^ p) * b) :
    v ∣ (⟨a.val, part_le L (pow_mem hxL p) a.property⟩ : L) := by
  obtain ⟨r, hrc, hrx⟩ := root_map hd hf L hr h hi hx hxL
  let I := Ideal.span {v}
  have hpI : (p : L) ∈ I := by
    apply Ideal.mem_span_singleton.mpr
    simpa only [map_natCast] using map_dvd (algebraMap M L)
      ((dvd_pow_self π hp.out.ne_zero).trans hd)
  let F := Ideal.frobeniusQuot I I p hpI fun t ht ↦ I.pow_mem_of_mem ht p hp.out.pos
  let m := Ideal.Quotient.mk I
  have hF (z : L ⧸ I) : F z = z ^ p := by
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    rw [show F _ = _ from Ideal.frobeniusQuot_mk _ _ _, map_pow]
  let i := Subalgebra.inclusion (part_le L (pow_mem hxL p))
  let f := (proj M (x ^ p)).toRingHom
  have he : (F.comp r).comp f = (m.comp i.toRingHom).comp f := by
    apply Polynomial.ringHom_ext
    · intro t
      have ht : f (C t) = algebraMap M (part M (x ^ p)) t := aeval_C _ _ |> fun h ↦ Subtype.ext h
      simp only [RingHom.comp_apply, ht, hF, ← map_pow, hrc]
      rfl
    · change F (r (proj M (x ^ p) X)) = m (i (proj M (x ^ p) X))
      rw [hF, hrx, ← map_pow]
      apply congrArg m
      exact Subtype.ext (aeval_X (x ^ p)).symm
  obtain ⟨g, hg⟩ := onto M (x ^ p) a
  have heq : F (r a) = m (i a) := by rw [← hg]; exact DFunLike.congr_fun he g
  apply (Ideal.Quotient.eq_zero_iff_dvd _ _).mp
  change m (i a) = 0
  rw [← heq, hF, ← map_pow, hab, map_mul, hrc,
    (Ideal.Quotient.eq_zero_iff_dvd _ _).mpr dvd_rfl, zero_mul]

end ScottishTwenty.Purity.Tube
end
