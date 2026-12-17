module

public import LocalPerfectoid.Questions.Q18.FrameSet

/-! # Integral representations from compatible finite ones -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Frames

open Matrix Topology Filter

variable {p d : ℕ} [Fact p.Prime]

abbrev modMap (p n : ℕ) := ZMod.castHom
  (pow_dvd_pow p (Nat.le_succ (n + 1))) (ZMod (p ^ (n + 1)))

theorem lift_entries (a : ∀ n : ℕ, ZMod (p ^ (n + 1))) (ha : ∀ n, modMap p n (a (n + 1)) = a n) :
    ∃ x : ℤ_[p], ∀ n, PadicInt.toZModPow (n + 1) x = a n := by
  let f : ℕ → ℤ := fun n ↦ (a (n - 1)).val
  have hf (n) : (f (n + 1) : ZMod (p ^ (n + 1))) = a n := by
    simp [f]
  have h : ∀ i, (p : ℤ) ^ i ∣ f (i + 1) - f i := by
    rintro (_ | n)
    · simp
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, hf]
    simpa only [map_intCast] using (congrArg (modMap p n) (hf (n + 1))).trans (ha n)
  exact ⟨_, fun n ↦ (PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub f p h (n + 1)).trans (hf n)⟩

theorem matrix_ext {x y : Matrix (Fin d) (Fin d) ℤ_[p]}
    (h : ∀ n, (PadicInt.toZModPow (n + 1)).mapMatrix x =
      (PadicInt.toZModPow (n + 1)).mapMatrix y) : x = y := by
  refine Matrix.ext fun i j ↦ ?_
  apply PadicInt.ext_of_toZModPow.mp
  rintro (_ | n)
  · have : Subsingleton (ZMod (p ^ 0)) := by rw [pow_zero]; infer_instance
    exact Subsingleton.elim _ _
  exact congrArg (fun M : Matrix (Fin d) (Fin d) _ ↦ M i j) (h n)

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A compatible sequence of finite representations determines a continuous
integral representation. Continuity is proved from local constancy of the
finite stages. -/
theorem integral_representation (r : ∀ n : ℕ, G →* BasisSet p d n)
    (h : ∀ n g, project p d n (n + 1) (Nat.le_succ _) (r (n + 1) g) = r n g)
    (hc : ∀ n g, ∀ᶠ g' in 𝓝 g, r n g' = r n g) :
    ∃ ρ : G →* GL (Fin d) ℤ_[p], (∀ i j, Continuous fun g ↦ ρ g i j) ∧
      ∀ n g, reduce p d n (ρ g) = r n g := by
  choose a ha using fun (g : G) (i j : Fin d) ↦ lift_entries (p := p)
    (fun n ↦ r n g i j) (fun n ↦ congrArg (fun M : BasisSet p d n ↦ M i j) (h n g))
  let M : G → Matrix (Fin d) (Fin d) ℤ_[p] := fun g ↦ Matrix.of (a g)
  have hr (n : ℕ) g : (PadicInt.toZModPow (n + 1)).mapMatrix (M g) = (r n g).val :=
    Matrix.ext fun i j ↦ ha g i j n
  have hmul (g h : G) : M (g * h) = M g * M h := by
    apply matrix_ext
    intro n
    rw [map_mul, hr, hr, hr, map_mul]
    rfl
  have hone : M 1 = 1 := by
    apply matrix_ext
    intro n
    rw [hr, map_one, map_one]; rfl
  let ρ : G →* GL (Fin d) ℤ_[p] :=
    { toFun := fun g ↦ ⟨M g, M g⁻¹, by rw [← hmul, mul_inv_cancel, hone],
          by rw [← hmul, inv_mul_cancel, hone]⟩
      map_one' := Units.ext hone
      map_mul' := fun g h ↦ Units.ext (hmul g h) }
  refine ⟨ρ, fun i j ↦ continuous_iff_continuousAt.mpr fun g ↦ ?_,
    fun n g ↦ GeneralLinearGroup.ext fun i j ↦ ha g i j n⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨(_ | n), hn⟩ := PadicInt.exists_pow_neg_lt p hε
  · filter_upwards with t
    rw [dist_eq_norm]
    exact (PadicInt.norm_le_one _).trans_lt (by simpa using hn)
  filter_upwards [hc n g] with t ht
  apply lt_of_le_of_lt _ hn
  rw [dist_eq_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub, sub_eq_zero]
  change PadicInt.toZModPow (n + 1) (a t i j) = PadicInt.toZModPow (n + 1) (a g i j)
  rw [ha, ha, ht]

end ScottishEighteen.Frames
end
