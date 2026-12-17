module

public import LocalPerfectoid.Questions.Q21.RootStrict
import LocalPerfectoid.Questions.Q09.LaurentDescent

/-! # Splitting Laurent cuts over the branch divisor

To split the exterior inequality, perturb by a topologically nilpotent
scalar, making an algebraic approximation invertible. Then the interior
inequality for its inverse gives the other split.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyOne.Clopen

open TauCeti TauCeti.Huber Topology Filter Polynomial

variable {E : Type} [CommRing E] [UniformSpace E] [IsTopologicalRing E]
    [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] [IsHuberRing E]

omit [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] in
theorem Dual.of_unit {x : E} (h : ∀ y : E, Split y) (hx : IsUnit x) : Dual x := by
  let b := (↑hx.unit⁻¹ : E)
  obtain ⟨e, y, he, pe, pb, hy, _, py⟩ := h b
  have hb : b * x = 1 := hx.val_inv_mul
  refine ⟨1 - e, e * b, he.one_sub, ?_, ?_, ?_, ?_, pb⟩
  · exact mem_powerBoundedSubring.mp ((powerBoundedSubring E).sub_mem
      (powerBoundedSubring E).one_mem (mem_powerBoundedSubring.mpr pe))
  · rwa [← hy, mul_assoc, hb, mul_one]
  · rw [mul_assoc, hb, mul_one, sub_sub_cancel]
  rw [← mul_assoc, sub_mul, one_mul, he.eq, sub_self, zero_mul]

theorem Dual.perturb {a x : E} (ha : Dual a) (hs : IsTopologicallyNilpotent (a - x)) :
    Dual x := by
  obtain ⟨e, y, he, pe, pa, hy, ey, py⟩ := ha
  obtain ⟨b, hb, pb⟩ := inverse (py.isTopologicallyNilpotent_mul hs)
  refine ⟨e, b * y, he, pe, ?_, ?_, ?_, pb.mul py⟩
  · rw [show e * x = e * a + e * (-(a - x)) from by ring]
    exact isTopologicallyNilpotent_add pa (pe.isTopologicallyNilpotent_mul hs.neg)
  · have eq : y * x = (1 - y * (a - x)) * (1 - e) := by
      calc
        _ = y * a - y * (a - x) := by ring
        _ = _ := by
          rw [hy, sub_mul 1 _ (1 - e), one_mul, mul_sub (y * (a - x)), mul_one,
            mul_comm (y * (a - x)) e, ← mul_assoc e y, ey, zero_mul, sub_zero]
    rw [mul_assoc, eq, ← mul_assoc, hb, one_mul]
  rw [mul_left_comm, ey, mul_zero]

variable {K : Type} [NontriviallyNormedField K] [Algebra K E] [ContinuousSMul K E]

omit [IsUniformAddGroup E] [CompleteSpace E] [T0Space E] in
theorem perturb_unit {x : E} (hx : IsIntegral K x) :
    ∃ a, IsUnit a ∧ IsTopologicallyNilpotent (a - x) := by
  classical
  obtain ⟨f, hf, h⟩ := hx
  have ho := isOpen_setOf_isTopologicallyNilpotent.preimage (continuous_algebraMap K E)
  have hi := infinite_of_mem_nhds (0 : K) (ho.mem_nhds
    (show IsTopologicallyNilpotent (algebraMap K E 0) by rw [map_zero]; exact .zero))
  obtain ⟨r, hr, hrf⟩ := hi.exists_notMem_finset f.roots.toFinset
  have hn : f.eval r ≠ 0 := fun h' ↦ hrf (Multiset.mem_toFinset.mpr ((mem_roots hf.ne_zero).mpr h'))
  have hd := sub_dvd_eval_sub x (algebraMap K E r) (f.map (algebraMap K E))
  rw [eval_map_apply, ← eval₂_eq_eval_map, h, zero_sub] at hd
  refine ⟨x - algebraMap K E r, isUnit_of_dvd_unit hd ((isUnit_iff_ne_zero.mpr hn).map _).neg, ?_⟩
  rw [sub_right_comm, sub_self, zero_sub]
  exact (show IsTopologicallyNilpotent (algebraMap K E r) from hr).neg

theorem dual_dense (h : ∀ y : E, Split y)
    (hd : Dense (integralClosure K E : Set E)) (x : E) : Dual x := by
  have ho := isOpen_setOf_isTopologicallyNilpotent.preimage
    (continuous_id.sub (continuous_const (y := x)))
  obtain ⟨a, hax, ha⟩ := (hd.inter_open_nonempty _ ho
    ⟨x, show IsTopologicallyNilpotent (x - x) by rw [sub_self]; exact .zero⟩)
  obtain ⟨b, hb, hba⟩ := perturb_unit (K := K) (x := a) ha
  apply (Dual.of_unit h hb).perturb
  rw [show b - x = b - a + (a - x) from by abel]
  exact isTopologicallyNilpotent_add hba hax

end ScottishTwentyOne.Clopen

namespace ScottishTwentyOne.Gauss

open TauCeti TauCeti.Huber Topology ScottishNine.Laurent

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) (c : K) [hp : Fact p.Prime] [hc : Fact (‖c‖ < 1)]

theorem splits : TameRoot.Splits (Z p c 0) := by
  intro D _ _ _ _ _ _ _ σ H hσ x
  let z := σ (Z p c 0)
  let φ := AddMonoidHom.mulLeft z
  have hφ : IsEmbedding φ := (show IsInducing φ from H.1).isEmbedding
  have hcl : IsClosedEmbedding (fun a : D ↦ z * a) :=
    (AddMonoidHom.isUniformEmbedding_of_isEmbedding hφ).isClosedEmbedding
  let E := Mod z
  let := IsTopologicalAddGroup.rightUniformSpace E
  have : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  obtain ⟨_, _⟩ := complete_mod hcl
  let ρ : B p c →+* E := (π z).comp σ
  have hρ : Continuous ρ := (QuotientRing.isOpenQuotientMap_mk _).continuous.comp hσ
  have hz : ρ (Z p c 0) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.subset_span (Set.mem_singleton z))
  have h := split_fibre ρ hρ H.2 hz
  let := (ρ.comp (scalar p c)).toAlgebra
  have ha : Continuous (algebraMap K E) := hρ.comp (scalar_continuous p c)
  have : ContinuousSMul K E := ⟨by
    change Continuous (fun q : K × E ↦ q.1 • q.2)
    simp only [Algebra.smul_def]
    exact (ha.comp continuous_fst).mul continuous_snd⟩
  exact ⟨h x, Clopen.dual_dense (K := K) h (fibre_dense ρ hρ H.2 hz) x⟩

end ScottishTwentyOne.Gauss
end
