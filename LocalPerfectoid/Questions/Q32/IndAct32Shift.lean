module

public import LocalPerfectoid.Questions.Q32.IndEnv32
public import LocalPerfectoid.Questions.Q32.IndWeier32Base
public import LocalPerfectoid.Questions.Q32.Gen32Disc
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Polynomial

/-!
# Scalar shifts in one distinguished coordinate

Reindexing the variables gives the norm estimate from the finite polydisc.
The shifts fix the whole coefficient ring by continuity and the action on
its variables.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Ind32
open MvPowerSeries TauCeti.MvPowerSeries IndWeier32 Taylor32

variable {K σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

omit [CompleteSpace K] in
private theorem fix_coeff (φ : Disc K (Option σ) →ₐ[K] Disc K (Option σ))
    (hc : Continuous φ) (hX : ∀ i : σ, φ ⟨X (some i), isRestricted_X _ _⟩ =
      ⟨X (some i), isRestricted_X _ _⟩) (z : Disc K σ) :
    φ (algebraMap (Disc K σ) _ z) = algebraMap (Disc K σ) _ z := by
  have e : φ.toRingHom.comp (inc K σ).toRingHom = (inc K σ).toRingHom := by
    refine isRestricted_subring_ringHom_ext_of_continuous
      (hc.comp (isometry_inc K σ).continuous) (isometry_inc K σ).continuous ?_ ?_
    · intro x
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        AlgHom.commutes]
    · intro i
      simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, inc_X]
      exact hX i
  exact RingHom.congr_fun e z

set_option maxHeartbeats 600000 in
private theorem shift_one [Finite σ] (d : K) :
    ∃ φ : Disc K (Option σ) →ₐ[K] Disc K (Option σ),
      (∀ x, ‖φ x‖ ≤ ‖x‖) ∧ (∀ x, ‖x - φ x‖ ≤ ‖d‖ * ‖x‖) ∧
      (∀ z, φ (algebraMap (Disc K σ) _ z) = algebraMap (Disc K σ) _ z) ∧
      (‖d‖ ≤ 1 → φ (var K σ) = var K σ + algebraMap K _ d) := by
  classical
  by_cases hd : ‖d‖ ≤ 1
  · obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (Option σ)
    let u : Disc K (Option σ) ≃ₐ[K] Disc K (Fin n) :=
      IsRestricted.renameAlgEquiv e (fun _ => 1)
    have hu (x : Disc K (Option σ)) : ‖u x‖ = ‖x‖ :=
      IsRestricted.norm_renameAlgEquiv e (fun _ => 1) x
    have hv (i : Option σ) :
        u ⟨X i, isRestricted_X _ _⟩ = ⟨X (e i), isRestricted_X _ _⟩ :=
      IsRestricted.renameAlgEquiv_X e (fun _ => 1) i
    let a : Fin n → K := fun i => if i = e none then d else 0
    have ha (i) : ‖a i‖ ≤ ‖d‖ := by
      unfold a
      split
      · exact le_rfl
      · simp
    let h := fun i => (ha i).trans hd
    let τ := restrictedTranslate (r := fun _ => 1) a h
    let φ := u.symm.toAlgHom.comp (τ.comp u.toAlgHom)
    have hφ (x) : u (φ x) = τ (u x) := by simp [φ]
    have hnorm (x) : ‖φ x‖ ≤ ‖x‖ := by
      rw [← hu (φ x), hφ, norm_restrictedTranslate, hu]
    have hX (i : Option σ) : φ ⟨X i, isRestricted_X _ _⟩ =
        ⟨X i, isRestricted_X _ _⟩ + algebraMap K _ (a (e i)) := by
      apply u.injective
      rw [hφ, map_add, AlgEquiv.commutes, hv]
      exact restrictedTranslate_X a h (e i)
    refine ⟨φ, hnorm, ?_, ?_, ?_⟩
    · intro x
      rw [← hu (x - φ x), map_sub, hφ, ← hu x]
      exact norm_sub_translate a h ‖d‖ (norm_nonneg _) ha (u x)
    · apply fix_coeff φ (AddMonoidHomClass.continuous_of_bound φ 1 (by simpa using hnorm))
      intro i
      rw [hX]
      simp [a]
    · intro _
      rw [var, hX]
      simp [a]
  · refine ⟨AlgHom.id K _, fun _ => le_rfl, ?_, fun _ => rfl, fun h => (hd h).elim⟩
    intro x
    simp only [AlgHom.id_apply, sub_self, norm_zero]
    positivity

/-- A family of contractive scalar shifts preserving the embedded coefficient
algebra. Its effect on the last variable is specified on the closed unit ball. -/
theorem scalar_shifts (K σ : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [Finite σ] :
    ∃ φ : K → Disc K (Option σ) →ₐ[K] Disc K (Option σ),
      (∀ d x, ‖φ d x‖ ≤ ‖x‖) ∧ (∀ d x, ‖x - φ d x‖ ≤ ‖d‖ * ‖x‖) ∧
      (∀ d z, φ d (algebraMap (Disc K σ) _ z) = algebraMap (Disc K σ) _ z) ∧
      (∀ d, ‖d‖ ≤ 1 → φ d (var K σ) = var K σ + algebraMap K _ d) := by
  choose φ h h' hS hX using shift_one (σ := σ) (K := K)
  exact ⟨φ, h, h', hS, hX⟩

end LocalPerfectoid.ScottishBook.Ind32
