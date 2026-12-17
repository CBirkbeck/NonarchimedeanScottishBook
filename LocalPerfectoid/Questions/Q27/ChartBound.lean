module

public import LocalPerfectoid.Questions.Q09.SplitAscent

/-! # Bounding one summand on an arbitrary rational chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentySeven
open TauCeti TauCeti.Huber TauCeti.Localization Topology Pointwise UniformSpace Filter

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
  [IsTateRing A] [IsUniform A]

/-- A summand on which the inequalities already hold retracts to the
original uniform ring. If an inverse fraction tends to zero under powers,
the summand is in the closure of zero even before separated completion. -/
theorem chart_bound (e : A) (r : A →+* A) (he : ∀ a, e * r a = e * a) (hr : Continuous r)
    (P : PairOfDefinition A) (T : Finset A) (g : A)
    (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (h : (∃ v, r g * v = 1 ∧ ∀ f ∈ T, IsPowerBounded (r f * v)) ∨
      (∃ f ∈ T, ∃ y, r g = r f * y ∧ IsTopologicallyNilpotent y)) :
    let S := Localization.Away g
    let d := P.hasDenominatorPower_of_isOpen_span T g S hT
    letI := P.locUniformSpace T g S d
    IsBounded ((fun x : S ↦ x * algebraMap A S e) '' {x | IsPowerBounded x}) := by
  let S := Localization.Away g
  let d := P.hasDenominatorPower_of_isOpen_span T g S hT
  let _ := P.locUniformSpace T g S d
  have _ := P.isUniformAddGroup_locUniformSpace T g S d
  have _ := P.isTopologicalRing_locUniformSpace T g S d
  have _ := P.isHuberRing_locUniformSpace T g S d
  let σ := algebraMap A S
  have hσ : Continuous σ := by
    rw [P.locUniformSpace_toTopologicalSpace]
    exact P.continuous_algebraMap_locTopology T g S d
  have : IsTateRing S := IsTateRing.of_continuous hσ
  have hg : IsUnit (σ g) := IsLocalization.Away.algebraMap_isUnit g
  rcases h with ⟨v, hv, hb⟩ | ⟨f, hf, y, hy, hn⟩
  · have hu : IsUnit (r g) := ⟨⟨r g, v, hv, (mul_comm _ _).trans hv⟩, rfl⟩
    let j : S →+* A := IsLocalization.Away.lift g hu
    have hj (a : A) : j (σ a) = r a := IsLocalization.Away.lift_eq g hu a
    have hc : Continuous j := by
      rw [P.locUniformSpace_toTopologicalSpace]
      refine P.continuous_of_continuous_algebraMap_of_isPowerBounded T g S d j
        (hr.congr fun a ↦ (hj a).symm) ?_
      intro t ht
      have hq : j (divBy t g) = r t * v := by
        apply hu.mul_left_cancel
        rw [mul_left_comm (r g) (r t), hv, mul_one, ← hj g, ← map_mul]
        exact (congrArg j (algebraMap_mul_divBy (S := S) t g)).trans (hj t)
      rw [hq]; exact hb t ht
    have hm (a : A) : σ e * σ (j (σ a)) = σ e * σ a := by
      rw [hj, ← map_mul, he, map_mul]
    have hs (x : S) : x * σ e = σ (j x) * σ e := by
      obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj g x
      change x * σ g ^ n = σ a at ha
      apply (hg.pow n).mul_right_cancel
      rw [mul_comm x, mul_assoc, ha, ← hm a, ← ha, ← map_pow, map_mul j, map_mul σ,
        mul_left_comm, mul_comm (σ (j x)), mul_assoc]
      rw [← mul_assoc, hm, mul_comm _ (σ (j x)), mul_assoc]
    have hi := (IsUniform.isBounded_setOf_isPowerBounded (A := A)).image_of_isTateRing
      hσ.continuousAt
    refine (hi.mul (isBounded_singleton (σ e))).subset ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨_, ⟨j x, (show IsPowerBounded x from hx).map_of_isTateRing hc.continuousAt, rfl⟩,
      _, Set.mem_singleton _, (hs x).symm⟩
  · let w := (divBy f g : S) * σ y
    have hw : IsTopologicallyNilpotent w :=
      (P.isPowerBounded_divBy_locUniformSpace T g S d hf).isTopologicallyNilpotent_mul
        (hn.map hσ)
    have he' : e * g = e * (f * y) := by
      rw [← he g, hy, ← mul_assoc, he, mul_assoc]
    have hfix : σ e * w = σ e := by
      apply hg.mul_right_cancel
      change σ e * (divBy f g * σ y) * σ g = _
      rw [mul_assoc, mul_right_comm (divBy f g), divBy_mul_algebraMap, ← map_mul, ← map_mul,
        ← he', map_mul]
    refine (isBounded_singleton (0 : S)).closure.subset ?_
    rintro _ ⟨x, _, rfl⟩
    have hp (n : ℕ) : σ e * w ^ n = σ e := by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ, ← mul_assoc, ih, hfix]
    have ht : Tendsto (fun n : ℕ ↦ x * σ e - x * σ e * w ^ n) atTop (𝓝 (x * σ e)) := by
      simpa using (tendsto_const_nhds (x := x * σ e)).sub
        ((show Tendsto (fun n : ℕ ↦ w ^ n) atTop (𝓝 0) from hw).const_mul (x * σ e))
    apply mem_closure_of_tendsto ht
    exact Eventually.of_forall fun n ↦ by simp [mul_assoc, hp]

end ScottishTwentySeven
