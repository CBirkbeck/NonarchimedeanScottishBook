module

public import LocalPerfectoid.Questions.Q20.GlobalBezout
public import LocalPerfectoid.Questions.Q20.TwoSlopes
public import LocalPerfectoid.Questions.Q20.RadicalConsequences
public import LocalPerfectoid.Questions.Q20.RadicalEstimate
public import LocalPerfectoid.Questions.Q20.ShellBounds

/-! # Radical ideals of perfectoid Tate rings are algebraically idempotent

Two simultaneous slope estimates give elements y and t in the radical
of (d). The Laurent shell construction expresses d as a linear
combination of their squares. No ideal is assumed closed.
-/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology Shell Shell.Regions

variable (p : ℕ) [Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A]
  [IsTateRing A] [IsPerfectoidTateRing p A]

include p

/-- Every element is a linear combination of two squares of elements
in the radical of the principal ideal it generates. -/
theorem radical_squares (d : A) :
    ∃ y t b e : A, y ∈ (Ideal.span {d}).radical ∧ t ∈ (Ideal.span {d}).radical ∧
      y ^ 2 * b + t ^ 2 * e = d := by
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have ht : Tendsto (fun n : ℕ ↦ w ^ n * d) atTop (𝓝 0) := by
    simpa only [zero_mul] using
      (show Tendsto (fun n : ℕ ↦ w ^ n) atTop (𝓝 0) from hw.isTopologicallyNilpotent).mul_const d
  obtain ⟨n, hn⟩ := (ht.eventually_mem
    ((isOpen_powerBoundedSubring A).mem_nhds (powerBoundedSubring A).zero_mem)).exists
  let x : powerBoundedSubring A := ⟨w ^ n * d, hn⟩
  obtain ⟨π, C, y, t, hπ, hC, h⟩ := two_slopes_nat p x
  let c : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  have hc' : c < 1 := by norm_num [c]
  let u := hπ.isUnit.unit
  have hu : IsTopologicallyNilpotent (u : A) := hπ.isTopologicallyNilpotent
  have hh (v : MulRingSeminorm A) (hv : IsNonarchimedean v) (ht : Continuous v)
      (hb : ∀ b : powerBoundedSubring A, v (b : A) ≤ 1) (he : v (u : A) = c) :
      c ^ C * v x.val ^ 2 ≤ max (v y) (v t) ^ C ∧ max (v y) (v t) ^ C ≤ v x.val := by
    change v π = c at he
    rw [← he]
    exact h v hv ht hb (hc.trans_eq he.symm) (he.trans_lt hc')
  have mem (z : A) (hz : z = y ∨ z = t) : z ∈ (Ideal.span {d}).radical := by
    refine ⟨C + 1, Ideal.mem_span_singleton.mpr ((dvd_mul_left d (w ^ n)).trans
      (Ideal.mem_span_singleton.mp (extend_zero_power p hc hc' u hu x.val z
        (show 0 < C by omega) ?_)))⟩
    intro v hv ht hb he
    apply le_trans _ (hh v hv ht hb he).2
    apply pow_le_pow_left₀ (apply_nonneg _ _)
    rcases hz with rfl | rfl
    · exact le_max_left _ _
    exact le_max_right _ _
  obtain ⟨b, e, hbe⟩ := global_bezout p hc hc' u x.val y t hu hC
    (mem_powerBoundedSubring.mp x.property) hh
  let a := (hw.isUnit.pow n).unit
  refine ⟨y, t, b * ↑a⁻¹, e * ↑a⁻¹, mem y (Or.inl rfl), mem t (Or.inr rfl), ?_⟩
  rw [← mul_assoc, ← mul_assoc, ← add_mul, hbe]
  change ((a : A) * d) * ↑a⁻¹ = d
  rw [mul_right_comm, Units.mul_inv, one_mul]

/-- Every radical ideal is idempotent, without any topological condition. -/
theorem radical_idempotent (J : Ideal A) (hJ : J.IsRadical) : J * J = J := by
  refine le_antisymm Ideal.mul_le_left (fun d hd ↦ ?_)
  obtain ⟨y, t, b, e, hy, ht, he⟩ := radical_squares p d
  have h : (Ideal.span {d}).radical ≤ J :=
    hJ.radical_le_iff.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hd))
  rw [← he, sq, sq]
  exact (J * J).add_mem ((J * J).mul_mem_right b (Ideal.mul_mem_mul (h hy) (h hy)))
    ((J * J).mul_mem_right e (Ideal.mul_mem_mul (h ht) (h ht)))

theorem radical_product (I J : Ideal A) (hI : I.IsRadical) (hJ : J.IsRadical) :
    I * J = I ⊓ J := by
  refine le_antisymm (le_inf Ideal.mul_le_left Ideal.mul_le_right) ?_
  exact (radical_idempotent p _ (hI.inf hJ)).ge.trans
    (Ideal.mul_mono inf_le_left inf_le_right)

theorem radical_powers (J : Ideal A) (hJ : J.IsRadical) {n : ℕ} (hn : 0 < n) :
    J ^ n = J := by
  induction n, hn using Nat.le_induction with
  | base => rw [pow_one]
  | succ n _ ih => rw [pow_succ, ih, radical_idempotent p J hJ]

section Maps
open IsLocalRing

variable {B : Type*} [CommRing B] (f : A →+* B)

/-- An abstract map to a discrete valuation ring vanishes on the
inverse image of the maximal ideal, regardless of the residue field. -/
theorem no_dvr_arc [IsDomain B] [IsDiscreteValuationRing B]
    (x : A) (hx : f x ∈ maximalIdeal B) : f x = 0 :=
  Ordinary.no_dvr_arc (radical_idempotent p) f x hx

variable [IsNoetherianRing B]

theorem image_regular (x : A) : f x ^ 2 ∣ f x :=
  Ordinary.image_regular (radical_idempotent p) f x

theorem local_centre [IsLocalRing B] : (maximalIdeal B).comap f = RingHom.ker f :=
  Ordinary.local_centre (radical_idempotent p) f

theorem nilpotent_image_zero (x : A) (hx : IsNilpotent (f x)) : f x = 0 :=
  Ordinary.nilpotent_image_zero (radical_idempotent p) f x hx

theorem noetherian_reduced (hf : Function.Surjective f) : IsReduced B :=
  Ordinary.noetherian_reduced (radical_idempotent p) f hf

theorem noetherian_artinian (hf : Function.Surjective f) : IsArtinianRing B :=
  Ordinary.noetherian_artinian (radical_idempotent p) f hf

theorem noetherian_product (hf : Function.Surjective f) :
    Finite (MaximalSpectrum B) ∧ Nonempty (B ≃+* ∀ m : MaximalSpectrum B, B ⧸ m.asIdeal) :=
  Ordinary.noetherian_product (radical_idempotent p) f hf

end Maps

/-- Every noetherian quotient is the finite product of its residue fields. -/
theorem noetherian_quotient (I : Ideal A) [IsNoetherianRing (A ⧸ I)] :
    Finite (MaximalSpectrum (A ⧸ I)) ∧
    Nonempty ((A ⧸ I) ≃+* ∀ m : MaximalSpectrum (A ⧸ I), (A ⧸ I) ⧸ m.asIdeal) :=
  Ordinary.noetherian_quotient (radical_idempotent p) I

end ScottishTwenty
end
