module
public import LocalPerfectoid.Questions.Q20.PrimeSplit
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-! # A reduced extension with all characters and divisibility at a regular parameter -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Tame
open SwanAscent Function TauCeti.Perfectoid Finset

variable {T B : Type} [CommRing T] [CommRing B] [Algebra T B]
    [IsIntegrallyClosedIn T B] [IsReduced B] {p m : ℕ}

theorem characters_at (d : T) (hd : d ∣ (p : T)) (hB : IsUnit (algebraMap T B d)) (hm : 0 < m)
    (hu : IsUnit (m : T)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra T R)
      (_ : Algebra.IsIntegral T R) (_ : IsReduced R) (z : R),
      Injective (algebraMap T R) ∧ SwanSeminormal R ∧
      (∀ x : T, (p : R) ∣ algebraMap T R x → d ∣ x) ∧
      z ^ m = 1 ∧ ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0 := by
  let L (q : PrimeSpectrum B) := AlgebraicClosure q.asIdeal.ResidueField
  let V := ∀ q, L q
  have : IsScalarTower T B V := by
    apply IsScalarTower.of_algebraMap_eq
    intro a
    funext q
    exact IsScalarTower.algebraMap_apply T B (L q) a
  let R := integralClosure T V
  have hi : Injective (algebraMap B V) := by
    intro x y he
    apply sub_eq_zero.mp
    have h : x - y ∈ (⊥ : Ideal B).radical := by
      rw [Ideal.radical_eq_sInf]
      apply Ideal.mem_sInf.mpr
      rintro q ⟨_, hq⟩
      apply Ideal.algebraMap_residueField_eq_zero.mp
      rw [map_sub, sub_eq_zero]
      apply (algebraMap q.ResidueField (L ⟨q, hq⟩)).injective
      exact congrFun he ⟨q, hq⟩
    exact IsReduced.eq_zero _ (show IsNilpotent (x - y) from h)
  have hi' : Injective (algebraMap T V) := by
    rw [IsScalarTower.algebraMap_eq T B V]
    exact hi.comp (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1
  have hr : IsReduced R := by
    constructor
    rintro z ⟨n, hn⟩
    apply Subtype.ext
    funext q
    apply IsReduced.eq_zero
    exact ⟨n, congrArg (fun w : R ↦ w.val q) hn⟩
  have hs : SwanSeminormal R := by
    intro a b he
    choose z hz hz' using fun q ↦ field_root (a.val q) (b.val q) (congrArg (fun w : R ↦ w.val q) he)
    have he' : (z : V) ^ 2 = a.val := funext hz
    have ht : IsIntegral T z := IsIntegral.of_pow (by decide : 0 < 2)
      (by rw [he']; exact a.property)
    exact ⟨⟨z, ht⟩, Subtype.ext he', Subtype.ext (funext hz')⟩
  have hn (q : PrimeSpectrum B) : NeZero (m : L q) := by
    have h : IsUnit (m : L q) := by rw [← map_natCast (algebraMap T (L q))]; exact hu.map _
    exact ⟨h.ne_zero⟩
  choose z hz using fun q ↦ HasEnoughRootsOfUnity.exists_isPrimitiveRoot (L q) m
  have hzm : (z : V) ^ m = 1 := funext fun q ↦ (hz q).pow_eq_one
  have hz' : IsIntegral T z := IsIntegral.of_pow hm (by rw [hzm]; exact isIntegral_one)
  let r : R := ⟨z, hz'⟩
  refine ⟨R, inferInstance, inferInstance, inferInstance, hr, r, fun _ _ h ↦ hi'
    (congrArg Subtype.val h),
    hs, ?_, Subtype.ext hzm, ?_⟩
  · intro x hx
    have hd' := map_dvd (algebraMap T R) hd
    rw [map_natCast] at hd'
    obtain ⟨a, ha⟩ := hd'.trans hx
    obtain ⟨b, hb⟩ := hB.dvd (a := algebraMap T B x)
    have he : algebraMap B V b = a.val := by
      apply (hB.map (algebraMap B V)).mul_left_cancel
      rw [← map_mul, ← hb, ← IsScalarTower.algebraMap_apply T B]
      have h := congrArg R.val ha
      rw [map_mul] at h
      exact h
    have hb' : IsIntegral T b := IsIntegral.tower_bot hi (by rw [he]; exact a.property)
    obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.algebraMap_eq_of_integral hb'
    refine ⟨c, (isIntegrallyClosedIn_iff.mp (inferInstance : IsIntegrallyClosedIn T B)).1 ?_⟩
    rw [map_mul, hc, hb]
  · intro i
    split_ifs with h
    · obtain ⟨k, rfl⟩ := h
      rw [pow_mul, show r ^ m = 1 from Subtype.ext hzm, one_pow]
      simp
    apply Subtype.ext
    funext q
    let e := (Pi.evalRingHom L q).comp R.val.toRingHom
    change e _ = e 0
    rw [map_zero, map_sum]
    simp only [map_pow]
    change (∑ k ∈ range m, (z q ^ i) ^ k) = 0
    refine (mul_eq_zero.mp (show (∑ k ∈ range m, (z q ^ i) ^ k) * (z q ^ i - 1) =
      0 from ?_)).resolve_right
      (sub_ne_zero.mpr fun he ↦ h ((hz q).dvd_of_pow_eq_one _ he))
    rw [geom_sum_mul, pow_right_comm, (hz q).pow_eq_one, one_pow, sub_self]

theorem characters (hB : IsUnit (p : B)) (hm : 0 < m) (hu : IsUnit (m : T)) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra T R)
      (_ : Algebra.IsIntegral T R) (_ : IsReduced R) (z : R),
      Injective (algebraMap T R) ∧ SwanSeminormal R ∧
      (∀ x : T, (p : R) ∣ algebraMap T R x → (p : T) ∣ x) ∧
      z ^ m = 1 ∧ ∀ i : ℕ, (∑ k ∈ range m, (z ^ i) ^ k) = if m ∣ i then (m : R) else 0 := by
  apply characters_at (B := B) (p : T) (dvd_refl _) _ hm hu
  rwa [map_natCast]

end ScottishTwenty.Tame
end
