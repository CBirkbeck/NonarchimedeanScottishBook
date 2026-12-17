module

public import LocalPerfectoid.Questions.Q09.AnalyticSeries
public import LocalPerfectoid.Shared.NineQuestion
import TauCeti.RingTheory.Huber.WeightedEval.Quotient

/-! # Simultaneous graph quotients and analytic rational localizations

A finite list of auxiliary numerators may be appended to a unit-ideal
rational datum if each is a power-bounded combination of the denominator
and the original numerators. These combinations contain a neighbourhood
of zero. The graph quotient with closed relation ideal then represents
the original completed rational localization.
-/

@[expose] public section
noncomputable section

namespace ScottishNine.Analytic

open TauCeti TauCeti.Huber TauCeti.Localization Laurent UniformSpace Topology Filter

section Floors

variable {A : Type} [CommRing A] [TopologicalSpace A]

/-- An auxiliary numerator already controlled by the original ratios. -/
def Floor (T : Finset A) (g x : A) : Prop :=
  ∃ (c : A) (b : A → A), IsPowerBounded c ∧ (∀ t ∈ T, IsPowerBounded (b t)) ∧
    x = c * g + ∑ t ∈ T, b t * t

theorem Floor.mem {T : Finset A} (g : A) {x : A} (hx : x ∈ T) : Floor T g x := by
  classical
  refine ⟨0, fun t ↦ if t = x then 1 else 0, isPowerBounded_zero, ?_, ?_⟩
  · intro t _
    dsimp only
    split
    · exact isPowerBounded_one
    · exact isPowerBounded_zero
  · simp [ite_mul, hx]

theorem Floor.den (T : Finset A) (g : A) : Floor T g g :=
  ⟨1, fun _ ↦ 0, isPowerBounded_one, fun _ _ ↦ isPowerBounded_zero, by simp⟩

/-- Choose a simultaneous finite list, in which each specified numerator appears. -/
theorem exists_floor_list (T : Finset A) (g : A) (q : Finset A)
    (hq : ∀ x ∈ q, Floor T g x) :
    ∃ (n : ℕ) (f : Fin n → A), (∀ t ∈ T, t ∈ Set.range f) ∧
      (∀ x ∈ q, x ∈ Set.range f) ∧ (∀ i, Floor T g (f i)) := by
  classical
  let l := T.toList ++ q.toList
  have hm (x : A) : x ∈ Set.range l.get ↔ x ∈ T ∨ x ∈ q := by simp [Set.range_list_get, l]
  refine ⟨l.length, l.get, fun t ht ↦ (hm t).mpr (.inl ht), fun x hx ↦ (hm x).mpr (.inr hx), ?_⟩
  intro i
  exact ((hm _).mp ⟨i, rfl⟩).elim (Floor.mem g) (hq _)

/-- Every sufficiently small element can serve as an auxiliary numerator. -/
theorem floor_mem_nhds [IsTopologicalRing A] [IsHuberRing A] (T : Finset A) (g : A)
    (hT : Ideal.span (T : Set A) = ⊤) : {x | Floor T g x} ∈ 𝓝 0 := by
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp ((Ideal.eq_top_iff_one _).mp hT)
  have h : ∀ᶠ x : A in 𝓝 0, ∀ t ∈ T, IsPowerBounded (x * c t) := by
    refine (Finset.eventually_all T).mpr fun t _ ↦ ?_
    have hu := (isOpen_powerBoundedSubring A).mem_nhds (Subring.zero_mem _)
    exact (continuous_mul_const (c t)).continuousAt.eventually
      (by simpa only [zero_mul] using (show ∀ᶠ x : A in 𝓝 0, IsPowerBounded x from
        (eventually_mem_set.mpr hu).mono fun _ hx ↦ mem_powerBoundedSubring.mp hx))
  apply h.mono
  intro x hx
  refine ⟨0, fun t ↦ x * c t, isPowerBounded_zero, hx, ?_⟩
  simp only [smul_eq_mul] at hc
  simp_rw [mul_assoc]
  rw [zero_mul, zero_add, ← Finset.mul_sum, hc, mul_one]

/-- A common exponent works for any finite family of small numerators.
No power is required to be a unit. -/
theorem eventually_floor_powers [IsTopologicalRing A] [IsHuberRing A] (T : Finset A) (g : A)
    (hT : Ideal.span (T : Set A) = ⊤) (q : Finset A)
    (hq : ∀ x ∈ q, IsTopologicallyNilpotent x) :
    ∀ᶠ m : ℕ in atTop, ∃ (n : ℕ) (f : Fin n → A), (∀ t ∈ T, t ∈ Set.range f) ∧
      (∀ x ∈ q, x ^ m ∈ Set.range f) ∧ (∀ i, Floor T g (f i)) := by
  classical
  have hm : ∀ᶠ m : ℕ in atTop, ∀ x ∈ q, Floor T g (x ^ m) := by
    apply (Finset.eventually_all q).mpr
    intro x hx
    exact (show Tendsto (fun m : ℕ ↦ x ^ m) atTop (𝓝 0) from hq x hx) (floor_mem_nhds T g hT)
  apply hm.mono
  intro m h
  obtain ⟨n, f, ht, hq', hf⟩ := exists_floor_list T g (q.image (fun x ↦ x ^ m)) (by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact h x hx)
  exact ⟨n, f, ht, fun x hx ↦ hq' _ (Finset.mem_image_of_mem _ hx), hf⟩

/-- Every open ideal in an analytic ring is the whole ring. -/
theorem ideal_eq_top (ha : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    {I : Ideal A} (hI : IsOpen (I : Set A)) : I = ⊤ := by
  obtain ⟨q, hq, hspan⟩ := (Ideal.span_eq_top_iff_finite _).mp ha
  have hm : ∀ᶠ m : ℕ in atTop, ∀ x ∈ q, x ^ m ∈ I := by
    apply (Finset.eventually_all q).mpr
    intro x hx
    exact (show Tendsto (fun m : ℕ ↦ x ^ m) atTop (𝓝 0) from hq hx)
      (hI.mem_nhds (Ideal.zero_mem _))
  obtain ⟨m, hm⟩ := hm.exists
  apply top_unique
  rw [← Ideal.span_pow_eq_top _ hspan m, Ideal.span_le]
  rintro _ ⟨x, hx, rfl⟩
  exact hm x hx

/-- The auxiliary ratio is a power-bounded combination of the old ratios. -/
theorem Floor.solve {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsHuberRing D] {T : Finset A} {g x : A} (hx : Floor T g x)
    (ha : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (j : A →+* D) (hj : Continuous j)
    (hs : ∀ t ∈ T, ∃ y : D, j g * y = j t ∧ IsPowerBounded y) :
    ∃ y : D, j g * y = j x ∧ IsPowerBounded y := by
  classical
  obtain ⟨c, b, hc, hb, he⟩ := hx
  choose! y hy hyb using hs
  refine ⟨j c + ∑ t ∈ T, j (b t) * y t, ?_, ?_⟩
  · rw [mul_add, Finset.mul_sum, he, map_add, map_mul, map_sum, mul_comm (j g)]
    congr 1
    exact Finset.sum_congr rfl fun t ht ↦ by rw [mul_left_comm, hy t ht, map_mul]
  · apply mem_powerBoundedSubring.mp
    exact Subring.add_mem _ (mem_powerBoundedSubring.mpr (powerBounded_map ha hj.continuousAt hc))
      (Subring.sum_mem _ fun t ht ↦ Subring.mul_mem _
        (mem_powerBoundedSubring.mpr (powerBounded_map ha hj.continuousAt (hb t ht)))
        (mem_powerBoundedSubring.mpr (hyb t ht)))

end Floors

section Equations

variable {A : Type} [CommRing A] [TopologicalSpace A] [NonarchimedeanRing A] {n : ℕ}

abbrev graphMap (g : A) (f : Fin n → A) : A →+* relQuot (equations g f) :=
  (relMk (equations g f)).comp (weightedC _ isWeightFamily_one_weight)

theorem graph_var (g : A) (f : Fin n → A) (i : Fin n) :
    graphMap g f g * relMk (equations g f) (weightedX _ isWeightFamily_one_weight i) =
      graphMap g f (f i) := by
  unfold graphMap
  rw [RingHom.comp_apply, RingHom.comp_apply, ← map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span ⟨i, rfl⟩)

theorem graph_unit (T : Finset A) (g : A) (f : Fin n → A) (hT : Ideal.span (T : Set A) = ⊤)
    (ht : ∀ t ∈ T, t ∈ Set.range f) : IsUnit (graphMap g f g) := by
  rw [← Ideal.span_singleton_eq_top, ← Ideal.comap_eq_top_iff (f := graphMap g f),
      ← top_le_iff, ← hT, Ideal.span_le]
  intro t ht'
  obtain ⟨i, rfl⟩ := ht t ht'
  exact Ideal.mem_span_singleton.mpr ⟨_, (graph_var g f i).symm⟩

end Equations

section Comparison

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsHuberRing A] [CompleteSpace A] {n : ℕ}

/-- The algebraic graph quotient with closed ideal, even after adding
redundant numerators, represents the original completed localization. -/
theorem graph_comparison
    (ha : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (P : PairOfDefinition A) (T : Finset A) (g : A) (f : Fin n → A)
    (hT : Ideal.span (T : Set A) = ⊤) (ht : ∀ t ∈ T, t ∈ Set.range f)
    (hf : ∀ i, Floor T g (f i))
    (hc : IsClosed (Ideal.span (Set.range (equations g f)) : Set (Series n A)))
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away g S]
    (d : P.HasDenominatorPower T g S) :
    letI := P.locUniformSpace T g S d
    letI := P.isUniformAddGroup_locUniformSpace T g S d
    letI := P.isTopologicalRing_locUniformSpace T g S d
    ∃ e : relQuot (equations g f) ≃+* Completion S,
      Continuous e ∧ Continuous e.symm ∧ ∀ a, e (graphMap g f a) = P.toCompletionLoc T g S d a := by
  let _ := P.locUniformSpace T g S d
  have _ := P.isUniformAddGroup_locUniformSpace T g S d
  have _ := P.isTopologicalRing_locUniformSpace T g S d
  have _ := P.isHuberRing_locUniformSpace T g S d
  let ρ := P.toCompletionLoc T g S d
  have hρ : Continuous ρ := P.continuous_toCompletionLoc T g S d
  have hs : ∀ t ∈ T, ∃ y : Completion S, ρ g * y = ρ t ∧ IsPowerBounded y := by
    intro t ht'
    refine ⟨((divBy t g : S) : Completion S), ?_,
      isPowerBounded_completion_coe_of_isPowerBounded
        (P.isPowerBounded_divBy_locUniformSpace _ _ _ d ht')⟩
    rw [mul_comm]
    exact P.map_divBy_mul_toCompletionLoc _ _ _ d t (RingHom.id _)
  choose y hy hyp using fun i ↦ (hf i).solve ha ρ hρ hs
  let I := Ideal.span (Set.range (equations g f))
  let u := relMk (equations g f)
  let j := graphMap g f
  let X : Fin n → Series n A := weightedX _ isWeightFamily_one_weight
  have hw := (isWeightBounded_one_weight_iff_forall_isPowerBounded ρ y).mpr hyp
  have hk : I ≤ RingHom.ker (weightedEvalHom isWeightFamily_one_weight hρ.continuousAt hw) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, equations, map_sub, map_mul, weightedEvalHom_weightedC,
      weightedEvalHom_weightedX, weightedEvalHom_weightedC, hy, sub_self]
  obtain ⟨e, ⟨ec, ee, ex⟩, _⟩ := existsUnique_continuous_ringHom_quotient_weightedRestrictedSubring
    isWeightFamily_one_weight hρ.continuousAt hw hk
  let _ : UniformSpace (relQuot (equations g f)) := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup (relQuot (equations g f)) := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace (relQuot (equations g f)) := QuotientAddGroup.completeSpace_right _ _
  have huc : Continuous u := (QuotientRing.isOpenQuotientMap_mk I).continuous
  have hjc : Continuous j := huc.comp (continuous_weightedC _)
  have hu : IsUnit (j g) := graph_unit T g f hT ht
  have hb (t : A) (ht' : t ∈ T) : IsPowerBounded (j t * ↑hu.unit⁻¹) := by
    obtain ⟨i, rfl⟩ := ht t ht'
    rw [← graph_var g f i, mul_comm _ (u (X i)), mul_assoc, hu.mul_val_inv, mul_one]
    exact (isPowerBounded_weightedX_one_weight i).quotientMk _
  obtain ⟨k, ⟨kc, ke⟩, _⟩ := P.existsUnique_continuous_ringHom_completion_locTopology
    T g S d hjc.continuousAt hu hb
  have he : e.comp j = ρ := RingHom.ext ee
  have hek : e.comp k = RingHom.id _ := by
    apply P.eq_id_of_comp_toCompletionLoc_eq_self T g S d _ (ec.comp kc)
    rw [RingHom.comp_assoc, ke]
    exact he
  have hke : k.comp e = RingHom.id _ := by
    have heq : (k.comp e).comp u = u := by
      apply weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
        ((kc.comp ec).comp huc) huc
      · intro a
        exact (congrArg k (ee a)).trans (DFunLike.congr_fun ke a)
      · intro i
        change k (e (u (X i))) = u (X i)
        have kk (a : A) : k (ρ a) = j a := DFunLike.congr_fun ke a
        have hh : e (u (X i)) = y i := ex i
        apply hu.mul_right_inj.mp
        rw [hh, ← kk, ← map_mul, hy, kk, kk]
        exact (graph_var g f i).symm
    apply RingHom.ext
    intro a
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact DFunLike.congr_fun heq z
  exact ⟨RingEquiv.ofRingHom e k hek hke, ec, kc, ee⟩

theorem uniform_graph
    (ha : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (P : PairOfDefinition A) (T : Finset A) (g : A) (f : Fin n → A)
    (hT : Ideal.span (T : Set A) = ⊤) (ht : ∀ t ∈ T, t ∈ Set.range f)
    (hf : ∀ i, Floor T g (f i)) (h : GraphGood g f)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away g S]
    (d : P.HasDenominatorPower T g S) :
    letI := P.locUniformSpace T g S d
    letI := P.isUniformAddGroup_locUniformSpace T g S d
    letI := P.isTopologicalRing_locUniformSpace T g S d
    IsUniform (Completion S) := by
  let _ := P.locUniformSpace T g S d
  have _ := P.isUniformAddGroup_locUniformSpace T g S d
  have _ := P.isTopologicalRing_locUniformSpace T g S d
  obtain ⟨e, ec, kc, _⟩ := graph_comparison ha P T g f hT ht hf h.1 S d
  have : IsUniform (relQuot (equations g f)) := h.2
  exact IsUniform.of_ringEquiv e ec kc

/-- It suffices to prove graph goodness after adjoining the powers of
any fixed finite list of topologically nilpotent elements. -/
theorem uniform_charts_of_graph
    (ha : Ideal.span {x : A | IsTopologicallyNilpotent x} = ⊤)
    (P : PairOfDefinition A) (q : Finset A) (hq : ∀ x ∈ q, IsTopologicallyNilpotent x)
    (H : ∀ (m n : ℕ) (g : A) (f : Fin n → A),
      (∀ x ∈ q, x ^ m ∈ Set.range f) → GraphGood g f) :
    ScottishBookQuestions.UniformCharts P := by
  intro T g hopen
  have hT := ideal_eq_top ha hopen
  obtain ⟨m, n, f, ht, hq', hf⟩ := (eventually_floor_powers T g hT q hq).exists
  rw [P.completionLocObj_obj]
  exact uniform_graph ha P T g f hT ht hf (H m n g f hq') (Localization.Away g)
    (P.hasDenominatorPower_of_isOpen_span T g _ hopen)

/-- In the presence of a map from an analytic base, the auxiliary
numerators may be chosen in the image of any fixed finite family of
topologically nilpotent elements of that base. -/
theorem uniform_charts_of_graph_map
    {R : Type} [CommRing R] [TopologicalSpace R]
    (hr : Ideal.span {x : R | IsTopologicallyNilpotent x} = ⊤)
    (σ : R →+* A) (hc : Continuous σ)
    (P : PairOfDefinition A) (q : Finset R) (hq : ∀ x ∈ q, IsTopologicallyNilpotent x)
    (H : ∀ (m n : ℕ) (g : A) (f : Fin n → A),
      (∀ x ∈ q, σ x ^ m ∈ Set.range f) → GraphGood g f) :
    ScottishBookQuestions.UniformCharts P := by
  classical
  apply uniform_charts_of_graph (span_map hr hc) P (q.image σ)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact (hq x hx).map hc
  · exact fun m n g f hf ↦ H m n g f fun x hx ↦ hf _ (Finset.mem_image_of_mem _ hx)

end Comparison

end ScottishNine.Analytic
end
