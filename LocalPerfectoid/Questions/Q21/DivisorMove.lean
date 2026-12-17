module
public import LocalPerfectoid.Questions.Q21.DivisorLift
public import LocalPerfectoid.Questions.Q21.DivisorEval
import Mathlib.Tactic.Ring

/-! # Propagating strictness to the two Laurent localizations -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber TauCeti.Localization Polynomial Topology Filter
open ScottishNine.Laurent TauCeti.Huber.PairOfDefinition

variable {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]

omit [IsTateRing D] in
theorem adjust_graph (s f : D) (U : OpenAddSubgroup D) :
    ∃ V ∈ 𝓝 (0 : D), ∀ q : D[X], (∀ i, q.coeff i ∈ V) → ∀ i, (graph s f * q).coeff i ∈ U := by
  have h (a : D) : {x | a * x ∈ U} ∈ 𝓝 (0 : D) :=
    (U.isOpen.preimage (continuous_const.mul continuous_id : Continuous
    (fun x : D ↦ a * x))).mem_nhds
      (by change a * 0 ∈ U; rw [mul_zero]; exact U.zero_mem)
  refine ⟨_, inter_mem (h s) (h f), fun q hq i ↦ ?_⟩
  cases i with
  | zero => rw [coeff_zero]; exact U.neg_mem (hq _).2
  | succ i => rw [coeff_succ]; exact U.sub_mem (hq _).1 (hq _).2

theorem small_correction (z s f : D) (hs : s = 1 ∨ f = 1)
    (hd : ∀ x : Mod z, Clopen.Split x) (U : OpenAddSubgroup D) :
    ∃ V ∈ 𝓝 (0 : D), ∀ q : D[X], (∀ i, π z ((graph s f * q).coeff i) ∈ π z '' V) →
      ∃ a b : D[X], q = a + C z * b ∧ ∀ i, (graph s f * a).coeff i ∈ U := by
  have hπ := QuotientRing.isOpenQuotientMap_mk (Ideal.span ({z} : Set D))
  obtain ⟨W, hW, hg⟩ := adjust_graph s f U
  have hm : π z '' W ∈ 𝓝 (0 : Mod z) := by
    simpa only [map_zero] using (hπ.isOpenMap.image_mem_nhds hW)
  obtain ⟨O, hO⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hm
  obtain ⟨V, hV, hb⟩ := division_of_split (π z s) (π z f)
    (by rcases hs with rfl | rfl; exact Or.inl (map_one _); exact Or.inr (map_one _)) hd O
  have hv : π z ⁻¹' V ∈ 𝓝 (0 : D) :=
    hπ.continuous.continuousAt.preimage_mem_nhds (by simpa using hV)
  refine ⟨_, hv, fun q hq ↦ ?_⟩
  have hq' (i) : (graph (π z s) (π z f) * q.map (π z)).coeff i ∈ V := by
    have hi : π z ((graph s f * q).coeff i) ∈ V := Set.image_preimage_subset _ _ (hq i)
    rw [← coeff_map, Polynomial.map_mul, graph, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, Polynomial.map_C] at hi
    exact hi
  obtain ⟨a, b, he, ha⟩ := lift_coeff z q W (mem_of_mem_nhds hW) (fun i ↦ by
    have hh := hO (hb _ hq' i)
    rw [coeff_map] at hh
    exact hh)
  exact ⟨a, b, he, hg a ha⟩

theorem small_lift (z s f : D) (hs : s = 1 ∨ f = 1)
    (hi : IsInducing (fun x : D ↦ z * x)) (hd : ∀ x : Mod z, Clopen.Split x)
    (W : Set D) (hW : W ∈ 𝓝 0) :
    ∃ V ∈ 𝓝 (0 : D), ∀ (x : Localization.Away s) (p : D[X]),
      (∀ i, p.coeff i ∈ V) →
      aeval (divBy f s : Localization.Away s) p = algebraMap D _ z * x →
      ∃ q : D[X], (∀ i, q.coeff i ∈ W) ∧ aeval (divBy f s : Localization.Away s) q = x := by
  have hw := hW
  rw [hi.nhds_eq_comap (0 : D), mul_zero] at hw
  obtain ⟨N, hN, hn⟩ := mem_comap.mp hw
  obtain ⟨U, hu⟩ := NonarchimedeanAddGroup.is_nonarchimedean N hN
  obtain ⟨V, hV, hv⟩ := small_correction z s f hs hd U
  refine ⟨_, inter_mem hV (U.isOpen.mem_nhds U.zero_mem), fun x p hp he ↦ ?_⟩
  obtain ⟨r, hr⟩ := eval_surj (f := f) hs x
  have hh : graph s f ∣ p - C z * r := graph_dvd hs _ (by
    rw [map_sub, map_mul, aeval_C, hr, he, sub_self])
  obtain ⟨q, hq⟩ := hh
  have hzero : π z z = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton _))
  obtain ⟨a, b, hb, ha⟩ := hv q (fun i ↦ by
    rw [← hq, coeff_sub, coeff_C_mul, map_sub, map_mul, hzero, zero_mul, sub_zero]
    exact Set.mem_image_of_mem _ (hp i).1)
  refine ⟨r + graph s f * b, fun i ↦ ?_, ?_⟩
  · have ht : C z * (r + graph s f * b) = p - graph s f * a := by
      rw [hb] at hq
      rw [show p = graph s f * (a + C z * b) + C z * r from sub_eq_iff_eq_add.mp hq]
      ring
    apply hn
    change z * (r + graph s f * b).coeff i ∈ N
    rw [← coeff_C_mul, ht, coeff_sub]
    exact hu (U.sub_mem (hp i).2 (ha i))
  rw [map_add, map_mul, hr, graph_eval, zero_mul, add_zero]

end ScottishTwentyOne.TameRoot
end
