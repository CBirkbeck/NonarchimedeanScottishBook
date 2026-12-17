module
public import LocalPerfectoid.Questions.Q20.CuspCharts
public import LocalPerfectoid.Questions.Q20.TwoSlopes
public import LocalPerfectoid.Questions.Q20.RadicalSum

/-! # Every reduced quotient of a perfectoid Tate ring is Swan-seminormal -/

@[expose] public section
noncomputable section
namespace ScottishTwenty
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology Shell Shell.Regions

variable (p : ℕ) [hp : Fact p.Prime] {A : Type} [CommRing A] [UniformSpace A]
  [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A]
  [IsTateRing A] [IsPerfectoidTateRing p A]

include p

private theorem cusp_bounded (b e : A) (hb₀ : b ∈ powerBoundedSubring A)
    (he₀ : e ∈ powerBoundedSubring A) :
    ∃ w : A, w ^ 2 - b ∈ (Ideal.span {b ^ 3 - e ^ 2}).radical ∧
      w ^ 3 - e ∈ (Ideal.span {b ^ 3 - e ^ 2}).radical := by
  let S := powerBoundedSubring A
  let x : S := ⟨b ^ 3 - e ^ 2, S.sub_mem (S.pow_mem hb₀ _) (S.pow_mem he₀ _)⟩
  have ha : 256 ≤ p ^ 256 := (Nat.lt_pow_self hp.out.one_lt).le
  obtain ⟨π, C, y, t, hπ, hC, h⟩ := two_slopes_nat_large p x 256 (by omega)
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
  exact cusp_mod_defect p hc hc' u x.val y t b e hu (ha.trans hC)
    (mem_powerBoundedSubring.mp x.property) (mem_powerBoundedSubring.mp hb₀)
    (mem_powerBoundedSubring.mp he₀) rfl hh

/-- This is an assertion about the abstract quotient, even if the ideal is not closed. -/
theorem radical_swan (J : Ideal A) (hJ : J.IsRadical) : SwanSeminormal (A ⧸ J) := by
  intro x y h
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective x
  obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨w, hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have ht : Tendsto (fun n : ℕ ↦ w ^ n) atTop (𝓝 0) := hw.isTopologicallyNilpotent
  have ev (a : A) (k : ℕ) (hk : k ≠ 0) :
      ∀ᶠ n : ℕ in atTop, (w ^ n) ^ k * a ∈ powerBoundedSubring A := by
    have h' : Tendsto (fun n : ℕ ↦ (w ^ n) ^ k * a) atTop (𝓝 0) := by
      simpa only [zero_pow hk, zero_mul] using (ht.pow k).mul_const a
    exact h'.eventually_mem ((isOpen_powerBoundedSubring A).mem_nhds
      (powerBoundedSubring A).zero_mem)
  obtain ⟨n, hb, he⟩ := ((ev b 2 (by decide)).and (ev e 3 (by decide))).exists
  obtain ⟨v, hv, hv'⟩ := cusp_bounded p _ _ hb he
  let q := Ideal.Quotient.mk J
  let u := (hw.isUnit.pow n).unit
  have hin : (Ideal.span {((w ^ n) ^ 2 * b) ^ 3 - ((w ^ n) ^ 3 * e) ^ 2}).radical ≤ J := by
    apply hJ.radical_le_iff.mpr
    apply Ideal.span_singleton_le_iff_mem _ |>.mpr
    apply (Ideal.Quotient.eq_zero_iff_mem (I := J)).mp
    simp only [map_sub, map_mul, map_pow, mul_pow, h]
    ring
  have haux (k : ℕ) (a : A) (ha : v ^ k - (w ^ n) ^ k * a ∈ J) :
      (q (↑u⁻¹ * v)) ^ k = q a := by
    have hvk : q (v ^ k) = q ((u : A) ^ k * a) := Ideal.Quotient.eq.mpr ha
    rw [← map_pow, mul_pow, map_mul, hvk, ← map_mul, ← mul_assoc, ← mul_pow,
      Units.inv_mul, one_pow, one_mul]
  exact ⟨_, haux 2 b (hin hv), haux 3 e (hin hv')⟩

/-- The sum here is the ordinary algebraic sum. -/
theorem radical_sum (I J : Ideal A) (hI : I.IsRadical) (hJ : J.IsRadical) :
    (I ⊔ J).IsRadical :=
  Ordinary.radical_sum (radical_swan p) hI hJ

theorem radical_distributive (I J K : Ideal A)
    (hI : I.IsRadical) (hJ : J.IsRadical) (hK : K.IsRadical) :
    I ⊓ (J ⊔ K) = (I ⊓ J) ⊔ (I ⊓ K) :=
  Ordinary.radical_inf_sup (radical_swan p) hI hJ hK

end ScottishTwenty
end
