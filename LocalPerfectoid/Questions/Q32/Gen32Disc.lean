module

public import LocalPerfectoid.Questions.Q32.Gen32
public import LocalPerfectoid.Questions.Q32.Taylor32Tame
public import TauCeti.RingTheory.Huber.Restricted.Gauss.Norm

/-!
# Uniform smallness of translations on the Tate algebra

Translation by a scalar vector of norm at most ε moves each element of the
Gauss unit ball by at most ε. Combined with generation by translates, this
gives a tame action with the unit-ideal property on every neighbourhood.
-/

@[expose] public section

noncomputable section

namespace LocalPerfectoid.ScottishBook.Taylor32

open MvPowerSeries TauCeti.Huber TauCeti.MvPowerSeries Filter

local notation:max "Disc" σ:max A:max =>
  MvPowerSeries.IsRestricted.subring (R := A) (fun _ : σ => 1)

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] {n : ℕ}

theorem norm_sub_translate (a : Fin n → K) (ha : ∀ i, ‖a i‖ ≤ 1) (ε : ℝ) (hε : 0 ≤ ε)
    (h : ∀ i, ‖a i‖ ≤ ε) (f : Disc (Fin n) K) :
    ‖f - restrictedTranslate (r := fun _ => 1) a ha f‖ ≤ ε * ‖f‖ := by
  have e : f = restrictedTranslate (r := fun _ => 1) (0 : Fin n → K)
      (fun _ => by simp) f := by rw [restrictedTranslate_zero]; rfl
  calc
    _ = ‖restrictedTranslate (r := fun _ => 1) (0 : Fin n → K) (fun _ => by simp) f -
         restrictedTranslate (r := fun _ => 1) a ha f‖ := by rw [← e]
    _ ≤ _ := by
      rw [restrictedTranslate_def, restrictedTranslate_def, restrictedAnalyticSubst_apply,
        restrictedAnalyticSubst_apply]
      apply norm_restrictedEval₂_sub_le _ _ _ _ hε
      intro i
      simp [h i]

private abbrev Shifts (K : Type) [NontriviallyNormedField K] (n : ℕ) :=
  {a : Fin n → K // ∀ i, ‖a i‖ ≤ 1}

private def nearZero (K : Type) [NontriviallyNormedField K] (n : ℕ) :
    Filter (Shifts K n) where
  sets := {S | ∃ ε : ℝ, 0 < ε ∧ ∀ a : Shifts K n, (∀ i, ‖a.val i‖ ≤ ε) → a ∈ S}
  univ_sets := ⟨1, one_pos, fun a _ => Set.mem_univ a⟩
  sets_of_superset := by
    rintro S T ⟨ε, hε, h⟩ hST
    exact ⟨ε, hε, fun a ha => hST (h a ha)⟩
  inter_sets := by
    rintro S T ⟨ε, hε, h⟩ ⟨δ, hδ, k⟩
    exact ⟨min ε δ, lt_min hε hδ, fun a ha =>
      ⟨h a (fun i => (ha i).trans (min_le_left _ _)),
       k a (fun i => (ha i).trans (min_le_right _ _))⟩⟩

/-- The Tate algebra admits tame translations whose images of each nonzero
element generate the whole algebra in every neighbourhood. -/
theorem tame_disc (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (n : ℕ) :
    ∃ (I : Type) (l : Filter I) (φ : I → Disc (Fin n) K →+* Disc (Fin n) K)
      (π : Disc (Fin n) K), Tame l φ π ∧
      (∀ᶠ i in l, ∀ k : K, φ i (algebraMap K _ k) = algebraMap K _ k) ∧
      (∀ S ∈ l, ∀ f : Disc (Fin n) K, f ≠ 0 → Ideal.span ((fun i => φ i f) '' S) = ⊤) := by
  obtain ⟨p, hp⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  let φ (a : Shifts K n) := (restrictedTranslate (r := fun _ => 1) a.val a.property).toRingHom
  have hπ := IsPseudoUniformizer.map (continuous_algebraMap K (Disc (Fin n) K)) hp
  refine ⟨Shifts K n, nearZero K n, φ, _, ⟨hπ, ?_, ?_⟩, ?_, ?_⟩
  · exact Eventually.of_forall fun a =>
      ⟨continuous_restrictedTranslate _ _, AlgHom.commutes _ _⟩
  · intro w
    let ε := (‖w‖ + 1)⁻¹
    have hε : 0 < ε := by unfold ε; positivity
    refine ⟨ε, hε, ?_⟩
    intro a ha z hz
    have hb := mem_powerBoundedSubring.mp hz
    have hzn : ‖z‖ ≤ 1 :=
      (hπ.isPowerBounded_iff_norm_le_one (fun x {_} _ => norm_pow x _)).mp hb
    refine ⟨hb, pb_map (continuous_restrictedTranslate a.val a.property) hb,
      IsPowerBounded.of_norm_le_one ?_⟩
    calc
      ‖w * (z - φ a z)‖ ≤ ‖w‖ * ‖z - φ a z‖ := norm_mul_le _ _
      _ ≤ ‖w‖ * (ε * ‖z‖) := mul_le_mul_of_nonneg_left
        (norm_sub_translate a.val a.property ε hε.le ha z) (norm_nonneg _)
      _ ≤ ‖w‖ * ε := mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_right hε.le hzn) (norm_nonneg _)
      _ ≤ 1 := mul_inv_le_one_of_le₀ (le_add_of_nonneg_right zero_le_one) (by positivity)
  · exact Eventually.of_forall fun a k => AlgHom.commutes _ _
  · rintro S ⟨ε, hε, hS⟩ f hf
    apply top_unique
    rw [← Gen32.span_translate f hf ε hε]
    refine Ideal.span_mono ?_
    rintro g ⟨a, ha, haε, rfl⟩
    exact ⟨⟨a, ha⟩, hS ⟨a, ha⟩ haε, rfl⟩

end LocalPerfectoid.ScottishBook.Taylor32
