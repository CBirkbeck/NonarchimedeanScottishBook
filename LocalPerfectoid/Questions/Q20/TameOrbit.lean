module
public import LocalPerfectoid.Questions.Q20.TameTrace
public import LocalPerfectoid.Questions.Q20.OrbitPolynomial
public import LocalPerfectoid.Questions.Q20.RootPerfect

/-! # Realising each integral element as the trace of a tame radical -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open Polynomial Finset Function

variable {S T R : Type} [CommRing S] [CommRing T] [CommRing R]
    [Algebra S T] [Algebra T R] {m : ℕ}
    (g : T →ₐ[S] T) (hm : 0 < m) (hg : ∀ x, g^[m] x = x)
    (fix : ∀ x, g x = x → ∃ s : S, algebraMap S T s = x)
    (z : R) (hw : z ^ m = 1)
    (hz : ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0)
local notation "W" => AdjoinRoot (X ^ m - 1 : S[X])
local notation "L" => lattice (m := m) T z

include hz hm in
lemma sum_orbit (c : T) :
    (∑ i, (aeval (weights z m) (orbit g m c)) i) = algebraMap T R ((m : T) * c) := by
  unfold orbit
  rw [map_sum]
  simp only [Finset.sum_apply]
  rw [sum_comm]
  simp_rw [sum_weights z hz]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr hm)]
  · simp
  intro k hk h
  rw [ite_eq_right (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero h) (mem_range.mp hk)), map_zero]

include hg fix hw hm hz in
theorem orbit_radical (hu : IsUnit (m : T)) (b : T) :
    ∃ (φ : W →+* L) (x : L) (f : W),
      (∀ s, φ (algebraMap S (W) s) = algebraMap T (L) (algebraMap S T s)) ∧
      (∑ i, x.val i) = algebraMap T R b ∧ φ f = x ^ m := by
  let : Algebra S (L) := ((algebraMap T (L)).comp (algebraMap S T)).toAlgebra
  have : IsScalarTower S T (L) := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let w : L := ⟨weights z m, Envelope.le _ (show weights z m ∈ family T z from ⟨X, aeval_X _⟩)⟩
  have hw' : w ^ m = 1 := by
    apply Subtype.ext
    funext i
    change (z ^ i.val) ^ m = 1
    rw [pow_right_comm, hw, one_pow]
  let φ := AdjoinRoot.liftAlgHom (X ^ m - 1 : S[X]) (Algebra.ofId S (L)) w (by
    rw [eval₂_sub, eval₂_pow, eval₂_X, hw', eval₂_one, sub_self])
  obtain ⟨c, hc⟩ := hu.dvd (a := b)
  obtain ⟨Q, hQ⟩ := orbit_pow g hm.ne' hg fix w hw' c
  refine ⟨φ.toRingHom, aeval w (orbit g m c), AdjoinRoot.mk _ Q, φ.commutes, ?_, ?_⟩
  · rw [hc, ← sum_orbit g hm z hz c]
    have h := aeval_algHom_apply (L).val w (orbit g m c)
    exact congrArg (fun y : Fin m → R ↦ ∑ i, y i) h.symm
  · change φ (AdjoinRoot.mk _ Q) = _
    rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply]
    exact (congrArg (fun x ↦ aeval x Q) (AdjoinRoot.liftAlgHom_root _ _ _ _)).trans hQ

end ScottishTwenty.Tame
end
