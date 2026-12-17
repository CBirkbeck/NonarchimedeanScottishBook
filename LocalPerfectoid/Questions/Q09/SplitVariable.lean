module
public import LocalPerfectoid.Questions.Q09.AnalyticSeries
public import LocalPerfectoid.Questions.Q09.Steps
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.OpenQuotient
public import TauCeti.RingTheory.Huber.WeightedRestrictedSeries.PowerBounded

@[expose] public section
noncomputable section
namespace ScottishNine.Analytic
open TauCeti TauCeti.Huber Topology Filter Laurent
variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A] {n : ℕ}

/-! # Splitting off one disc from a restricted series algebra -/

abbrev K (n : ℕ) {R : Type} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R] :
    R →+* Series n R := weightedC _ isWeightFamily_one_weight

abbrev X {R : Type} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
    (i : Fin n) : Series n R := weightedX _ isWeightFamily_one_weight i

theorem cont_K (n : ℕ) {R : Type} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R] :
    Continuous (K n (R := R)) := continuous_weightedC _

theorem pb_X {R : Type} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
    (i : Fin n) : IsPowerBounded (X (R := R) i) :=
  isPowerBounded_weightedX _ (by simp)

theorem eval_exists {R D : Type} [CommRing R] [TopologicalSpace R] [NonarchimedeanRing R]
    [CommRing D] [UniformSpace D] [NonarchimedeanRing D] [IsUniformAddGroup D]
    [CompleteSpace D] [T2Space D] {φ : R →+* D} (h : Continuous φ) (x : Fin n → D)
    (hx : ∀ i, IsPowerBounded (x i)) :
    ∃ f : Series n R →+* D, Continuous f ∧ (∀ z, f (K n z) = φ z) ∧
      ∀ i, f (X i) = x i := by
  have hb := (isWeightBounded_one_weight_iff_forall_isPowerBounded φ x).mpr hx
  exact ⟨weightedEvalHom _ h.continuousAt hb, continuous_weightedEvalHom _ _ _,
    weightedEvalHom_weightedC _ _ _, weightedEvalHom_weightedX _ _ _⟩

set_option maxHeartbeats 900000 in
/-- In the iterated series ring the distinguished variable i becomes the
coefficient disc variable. The others keep their order. -/
theorem split_variable (i : Fin (n+1)) :
    ∃ e : Series (n+1) A ≃+* Series n (Series 1 A),
      Continuous e ∧ Continuous e.symm ∧
      (∀ z, e (K (n+1) z) = K n (K 1 z)) ∧
      e (X i) = K n (X 0) ∧ ∀ j, e (X (i.succAbove j)) = X j := by
  let y : Fin (n+1) → Series n (Series 1 A) := i.insertNth (α := fun _ => Series n (Series 1 A))
    (K n (X 0)) X
  have hy : ∀ j, IsPowerBounded (y j) := by
    intro j
    cases j using Fin.succAboveCases i
    · rw [show y i = K n (X 0) from Fin.insertNth_apply_same _ _ _]
      obtain ⟨a,ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := Series 1 A)
      exact IsPowerBounded.map_of_isPseudoUniformizer ha (cont_K _).continuousAt (pb_X _)
    · rename_i j
      rw [show y (i.succAbove j) = X j from Fin.insertNth_apply_succAbove _ _ _ _]
      exact pb_X _
  obtain ⟨f,hf,hfk,hfx⟩ := eval_exists (φ := (K n).comp (K 1))
    ((cont_K _).comp (cont_K _)) y hy
  have hf0 : f (X i) = K n (X 0) := (hfx _).trans (Fin.insertNth_apply_same _ _ _)
  have hf1 (j) : f (X (i.succAbove j)) = X j :=
    (hfx _).trans (Fin.insertNth_apply_succAbove _ _ _ _)
  obtain ⟨d,hd,hdk,hdx⟩ := eval_exists (R := A) (cont_K (n+1)) (fun _ : Fin 1 => X i)
    (fun _ => pb_X _)
  obtain ⟨g,hg,hgk,hgx⟩ := eval_exists hd (fun j => X (i.succAbove j)) (fun _ => pb_X _)
  have he : g.comp f = RingHom.id _ := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous _ (hg.comp hf) continuous_id ?_ ?_
    · intro z
      exact (congrArg g (hfk z)).trans ((hgk _).trans (hdk z))
    · intro j
      cases j using Fin.succAboveCases i
      · exact (congrArg g hf0).trans ((hgk _).trans (hdx 0))
      · rename_i j
        exact (congrArg g (hf1 j)).trans (hgx j)
  have he' : f.comp d = K n := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous _ (hf.comp hd) (cont_K n) ?_ ?_
    · intro z
      exact (congrArg f (hdk z)).trans (hfk z)
    intro j
    rw [Subsingleton.elim j 0]
    exact (congrArg f (hdx 0)).trans hf0
  have he'' : f.comp g = RingHom.id _ := by
    refine weightedRestrictedSubring_ringHom_ext_of_continuous _ (hf.comp hg) continuous_id ?_ ?_
    · intro z
      exact (congrArg f (hgk z)).trans (DFunLike.congr_fun he' z)
    intro j
    exact (congrArg f (hgx j)).trans (hf1 j)
  let e : Series (n+1) A ≃+* Series n (Series 1 A) :=
    { f with invFun := g, left_inv := fun z => DFunLike.congr_fun he z,
             right_inv := fun z => DFunLike.congr_fun he'' z }
  exact ⟨e,hf,hg,hfk,hf0,hf1⟩

end ScottishNine.Analytic
end
