module

public import LocalPerfectoid.Questions.Q16.ProfiniteChart
public import LocalPerfectoid.Questions.Q30.ThirtyNextDifference

/-! # Extending nonarchimedean functions on closed profinite subsets -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.ProfiniteChart

open TauCeti TauCeti.Huber Topology ContinuousMap
open scoped Classical

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    {S T : Type} [TopologicalSpace S] [CompactSpace S]
    [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    (i : C(S, T)) (hi : Function.Injective i)

include hi

omit [CompleteSpace F] [IsUltrametricDist F] in
theorem approx_extension (f : C(S, F)) {ε : ℝ} (he : 0 < ε) :
    ∃ g : C(T, F), ‖g‖ ≤ ‖f‖ ∧ ∀ s, ‖f s - g (i s)‖ ≤ ε := by
  have hv (s : S) : ∃ U : Set T, IsClopen U ∧ i s ∈ U ∧
      ∀ t, i t ∈ U → ‖f t - f s‖ ≤ ε := by
    have ho : IsOpen {t | ‖f t - f s‖ < ε} :=
      isOpen_lt (f.continuous.sub continuous_const).norm continuous_const
    obtain ⟨V, hV, h⟩ := (i.continuous.isClosedEmbedding hi).isInducing.isOpen_iff.mp ho
    have hm : i s ∈ V := show s ∈ i ⁻¹' V from h.symm ▸ (by simpa)
    obtain ⟨U, hU, hs, hu⟩ := exists_isClopen_mem_of_isOpen hV hm
    exact ⟨U, hU, hs, fun t ht ↦ le_of_lt (show t ∈ {t | ‖f t - f s‖ < ε} from
      h ▸ (show t ∈ i ⁻¹' V from hu ht))⟩
  choose U hU hm he' using hv
  obtain ⟨a, ha⟩ := isCompact_univ.elim_finite_subcover (fun s ↦ i ⁻¹' U s)
    (fun s ↦ (hU s).isOpen.preimage i.continuous)
    (fun s _ ↦ Set.mem_iUnion.mpr ⟨s, hm s⟩)
  have step (a : Finset S) :
      ∃ g : C(T, F), ‖g‖ ≤ ‖f‖ ∧ ∀ s, (∃ j ∈ a, i s ∈ U j) → ‖f s - g (i s)‖ ≤ ε := by
    induction a using Finset.induction_on with
    | empty => exact ⟨0, by simp, by simp⟩
    | @insert j a _ ih =>
      obtain ⟨g, hg, e⟩ := ih
      let b : C(T, F) :=
        ⟨(U j).piecewise (fun _ ↦ f j) g, continuous_piecewise
          (fun t ht ↦ by rw [(hU j).frontier_eq] at ht; exact ht.elim)
          continuousOn_const g.continuous.continuousOn⟩
      refine ⟨b, (b.norm_le (norm_nonneg _)).mpr (fun t ↦ ?_), fun s hs ↦ ?_⟩
      · change ‖if t ∈ U j then f j else g t‖ ≤ ‖f‖
        split
        · exact f.norm_coe_le_norm j
        · exact (g.norm_coe_le_norm t).trans hg
      · change ‖f s - (if i s ∈ U j then f j else g (i s))‖ ≤ ε
        split
        · exact he' _ _ ‹_›
        · obtain ⟨k, hk, h⟩ := hs
          rcases Finset.mem_insert.mp hk with rfl | h'
          · contradiction
          exact e s ⟨k, h', h⟩
  obtain ⟨g, hg, h⟩ := step a
  exact ⟨g, hg, fun s ↦ h s (by simpa using ha (Set.mem_univ s))⟩

theorem pull_surjective : Function.Surjective (pull F i).toRingHom := by
  apply ScottishThirty.Patching.onto_of_approx (pull F i).toRingHom.toAddMonoidHom
    (pull F i).continuous_toRingHom (M := 1) (c := 1 / 2) zero_le_one (by norm_num) (by norm_num)
  intro f
  by_cases hf : f = 0
  · subst f
    exact ⟨0, by simp⟩
  have he : 0 < (1 / 2 : ℝ) * ‖f‖ := mul_pos (by norm_num) (norm_pos_iff.mpr hf)
  obtain ⟨g, hg, h⟩ := approx_extension F i hi f he
  exact ⟨g, by simpa using hg, (ContinuousMap.norm_le _ he.le).mpr h⟩

theorem pull_open : IsOpenMap (pull F i).toRingHom := by
  let u : C(T, F) →L[F] C(S, F) :=
    ⟨(compRightAlgHom F F i).toLinearMap, compRightAlgHom_continuous F F i⟩
  exact u.isOpenMap (pull_surjective F i hi)

theorem pull_integral {f : C(S, F)} (hf : f ∈ (pair C(S, F)).plus) :
    ∃ g ∈ (pair C(T, F)).plus, (pull F i).toRingHom g = f := by
  obtain ⟨g, rfl⟩ := pull_surjective F i hi f
  let U := g ⁻¹' Metric.closedBall 0 1
  have hU : IsClopen U :=
    (IsUltrametricDist.isClopen_closedBall _ one_ne_zero).preimage g.continuous
  let b : C(T, F) := ⟨U.indicator g, hU.continuous_indicator g.continuous⟩
  refine ⟨b, (integral_iff _).mpr (fun t ↦ ?_), ?_⟩
  · change ‖U.indicator g t‖ ≤ 1
    by_cases ht : t ∈ U
    · rw [Set.indicator_of_mem ht]
      simpa using (show g t ∈ Metric.closedBall 0 1 from ht)
    · simp [ht]
  · ext s
    exact Set.indicator_of_mem (show i s ∈ U from by
      change g (i s) ∈ Metric.closedBall 0 1
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (integral_iff _).mp hf s) g

end ScottishSixteen.ProfiniteChart
end
