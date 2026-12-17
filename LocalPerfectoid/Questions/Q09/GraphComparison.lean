module

public import LocalPerfectoid.Questions.Q09.Steps
public import TauCeti.RingTheory.Huber.StableUniform

/-! # Identifying iterated graph quotients with completed rational rings -/

@[expose] public section
noncomputable section
namespace ScottishNine.Branch.Graph
open TauCeti TauCeti.Huber Topology Laurent UniformSpace
variable {R A D : Type} [CommRing R] [CommRing A] [CommRing D]
section Quotient
variable [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
  [CompleteSpace D] [T0Space D]

abbrev push (φ : R →+* A) (g f : R) : A →+* Mod (equation φ g f) :=
  (Laurent.π _).comp c

theorem push_cont (φ : R →+* A) (g f : R) : Continuous (push φ g f) :=
  (QuotientRing.isOpenQuotientMap_mk _).continuous.comp (continuous_weightedC _)

theorem push_fraction (φ : R →+* A) (g f : R) :
    push φ g f (φ g) * Laurent.π (equation φ g f) t = push φ g f (φ f) := by
  change Laurent.π _ (c (φ g)) * Laurent.π _ t = Laurent.π _ (c (φ f))
  rw [← map_mul]
  exact Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))

/-- Evaluation at a power-bounded solution factors through the graph. -/
theorem lift (φ : R →+* A) (g f : R) (j : A →+* D) (hj : Continuous j)
    (y : D) (hy : j (φ g) * y = j (φ f)) (hp : IsPowerBounded y) :
    ∃ k : Mod (equation φ g f) →+* D, Continuous k ∧ k.comp (push φ g f) = j := by
  let e : Disc A →+* D :=
    weightedEvalHom isWeightFamily_one_weight hj.continuousAt
      ((isWeightBounded_one_weight_iff_forall_isPowerBounded j (fun _ : Fin 1 ↦ y)).mpr
        fun _ ↦ hp)
  have hc (x : A) : e (c x) = j x := weightedEvalHom_weightedC _ _ _ _
  have ht : e t = y := weightedEvalHom_weightedX _ _ _ 0
  have hz : e (equation φ g f) = 0 := by
    rw [equation, map_sub, map_mul, hc, hc, ht, hy, sub_self]
  let I := Ideal.span {equation φ g f}
  have hk : ∀ x ∈ I, e x = 0 := by
    intro x hx
    obtain ⟨z, rfl⟩ := Ideal.mem_span_singleton.mp hx
    rw [map_mul, hz, zero_mul]
  refine ⟨Ideal.Quotient.lift I e hk, ?_, RingHom.ext hc⟩
  exact (QuotientRing.isOpenQuotientMap_mk I).isQuotientMap.continuous_iff.mpr
    (show Continuous e from continuous_weightedEvalHom _ _ _)

omit [IsUniformAddGroup D] [CompleteSpace D] [IsTateRing D] in
/-- After the denominator becomes a unit, the lift through the graph
is unique. -/
theorem lift_unique (φ : R →+* A) (g f : R) (j k : Mod (equation φ g f) →+* D)
    (hj : Continuous j) (hk : Continuous k)
    (h : j.comp (push φ g f) = k.comp (push φ g f))
    (hu : IsUnit (j (push φ g f (φ g)))) : j = k := by
  let u := Laurent.π (equation φ g f)
  have hc : Continuous u := (QuotientRing.isOpenQuotientMap_mk _).continuous
  have he (x : A) : j (push φ g f x) = k (push φ g f x) := DFunLike.congr_fun h x
  have ht : j (u t) = k (u t) := by
    apply hu.mul_right_inj.mp
    rw [← map_mul, push_fraction, he, he, ← map_mul, push_fraction]
  have heq : j.comp u = k.comp u := by
    apply weightedRestrictedSubring_ringHom_ext_of_continuous isWeightFamily_one_weight
      (hj.comp hc) (hk.comp hc) he
    intro i
    rw [Subsingleton.elim i 0]
    exact ht
  apply RingHom.ext
  intro x
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
  exact DFunLike.congr_fun heq z

end Quotient

/-- A compatible chain of maps to D from the successive topological
quotients. The map from the last quotient is a topological ring
isomorphism. -/
def Identifies (g : R) (D : Type) [CommRing D] [TopologicalSpace D] :
    List R → {A : Type} → [CommRing A] → [TopologicalSpace A] → [IsTopologicalRing A] →
    [IsTateRing A] → (R →+* A) → (A →+* D) → Prop
  | [], A, _, _, _, _, _, j =>
    ∃ e : A ≃+* D, Continuous e ∧ Continuous e.symm ∧ e.toRingHom = j
  | f :: fs, _, _, _, _, _, φ, j =>
    ∃ j' : Mod (equation φ g f) →+* D, Continuous j' ∧ j'.comp (push φ g f) = j ∧
      Identifies g D fs (nextMap φ g f) j'

/-- Solvability of each graph equation by a power-bounded element. -/
def Solves (g : R) (fs : List R) {C : Type} [CommRing C] [TopologicalSpace C] (u : R →+* C) :
    Prop := ∀ f ∈ fs, ∃ y : C, u g * y = u f ∧ IsPowerBounded y

section Compare

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T0Space A] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T0Space D]

/-- Lifting part of the universal property of a rational localization. -/
def Extends (g : R) (fs : List R) (φ : R →+* A) (j : A →+* D) : Prop :=
  ∀ {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [CompleteSpace C] [T0Space C] (i : A →+* C),
      Continuous i → IsUnit (i (φ g)) → Solves g fs (i.comp φ) →
        ∃ ψ : D →+* C, Continuous ψ ∧ ψ.comp j = i

theorem compare (g : R) (fs : List R) (φ : R →+* A) (j : A →+* D)
    (h : Steps g fs φ) (hj : Continuous j) (hg : IsUnit (j (φ g)))
    (hsol : Solves g fs (j.comp φ)) (he : Extends g fs φ j)
    (hid : ∀ ψ : D →+* D, Continuous ψ → ψ.comp j = j → ψ = RingHom.id D)
    (hU : fs = [] → IsUniform A)
    (hunit : IsUnit (φ g) ∨ ∃ q ∈ fs, IsUnit (φ q)) :
    Identifies g D fs φ j ∧ IsUniform D := by
  induction fs generalizing A with
  | nil =>
    have hu : IsUnit (φ g) := hunit.resolve_right (by simp)
    obtain ⟨ψ, hψ, hψ'⟩ := he (RingHom.id A) continuous_id hu (by simp [Solves])
    have heq : j.comp ψ = RingHom.id D := by
      apply hid _ (hj.comp hψ)
      rw [RingHom.comp_assoc, hψ', RingHom.comp_id]
    let e := RingEquiv.ofRingHom j ψ heq hψ'
    have : IsUniform A := hU rfl
    rw [Identifies]
    exact ⟨⟨e, hj, hψ, rfl⟩, IsUniform.of_ringEquiv e hj hψ⟩
  | cons f fs ih =>
    rw [Steps] at h
    obtain ⟨hclosed, huniform, hsteps⟩ := h
    let B := Mod (equation φ g f)
    let _ : UniformSpace B := IsTopologicalAddGroup.rightUniformSpace _
    have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
    obtain ⟨hcomplete, hT₂⟩ := complete_mod (g := equation φ g f) hclosed
    obtain ⟨y, hy, hp⟩ := hsol f List.mem_cons_self
    obtain ⟨k, hk, hkj⟩ := lift φ g f j hj y hy hp
    let i := push φ g f
    have hi := push_cont φ g f
    have hkg : IsUnit (k (nextMap φ g f g)) := by
      change IsUnit ((k.comp i) (φ g))
      rw [hkj]
      exact hg
    have hks : Solves g fs (k.comp (nextMap φ g f)) := by
      change Solves g fs ((k.comp i).comp φ)
      rw [hkj]
      exact fun a ha ↦ hsol a (List.mem_cons_of_mem _ ha)
    have hke : Extends g fs (nextMap φ g f) k := by
      intro C _ _ _ _ _ _ _ u hu hug hus
      have hx : Solves g (f :: fs) ((u.comp i).comp φ) := by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | ha
        · refine ⟨u (Laurent.π _ t), ?_, ?_⟩
          · exact (map_mul u _ _).symm.trans (congrArg u (push_fraction φ g a))
          exact ((isPowerBounded_weightedX_one_weight 0).quotientMk _).map_of_isTateRing
            hu.continuousAt
        exact hus a ha
      obtain ⟨ψ, hψ, hψ'⟩ := he (u.comp i) (hu.comp hi) hug hx
      refine ⟨ψ, hψ, lift_unique φ g f _ _ (hψ.comp hk) hu ?_ (hkg.map ψ)⟩
      rw [RingHom.comp_assoc, hkj, hψ']
    have hki : ∀ ψ : D →+* D, Continuous ψ → ψ.comp k = k → ψ = RingHom.id D := by
      intro ψ hψ hm
      exact hid ψ hψ (by rw [← hkj, ← RingHom.comp_assoc, hm])
    have hku : IsUnit (nextMap φ g f g) ∨ ∃ q ∈ fs, IsUnit (nextMap φ g f q) := by
      rcases hunit with hg | ⟨q, hq, hqu⟩
      · exact Or.inl (hg.map i)
      rcases List.mem_cons.mp hq with rfl | hq
      · exact Or.inl (isUnit_of_mul_isUnit_left
          ((push_fraction φ g q).symm ▸ hqu.map i))
      exact Or.inr ⟨q, hq, hqu.map i⟩
    obtain ⟨hmatch, hfinal⟩ := ih (nextMap φ g f) k hsteps hk hkg hks hke hki
      (fun _ ↦ huniform) hku
    rw [Identifies]
    exact ⟨⟨k, hk, hkj, hmatch⟩, hfinal⟩

end Compare

section Ceiling

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]

/-- Clearing a finite unit-ideal expression by one power of the
pseudouniformizer produces an admissible auxiliary equation. -/
theorem exists_floor (T : Finset R) (hT : IsOpen (Ideal.span (T : Set R) : Set R))
    {ϖ : R} (hϖ : IsPseudoUniformizer ϖ) :
    ∃ n : ℕ, ∃ b : R → R, (∀ a ∈ T, IsPowerBounded (b a)) ∧
      ϖ ^ n = ∑ a ∈ T, b a * a := by
  have h1 : (1 : R) ∈ Submodule.span R (T : Set R) := by
    change (1 : R) ∈ Ideal.span (T : Set R)
    rw [IsTateRing.eq_top_of_isOpen hT]
    exact Submodule.mem_top
  obtain ⟨c, _, hc⟩ := Submodule.mem_span_finset.mp h1
  have h : ∀ᶠ n : ℕ in Filter.atTop, ∀ a ∈ T, IsPowerBounded (ϖ ^ n * c a) := by
    refine (Finset.eventually_all _).mpr fun a _ ↦ ?_
    have ht : Filter.Tendsto (fun n : ℕ ↦ ϖ ^ n) Filter.atTop (𝓝 0) := hϖ.isTopologicallyNilpotent
    have hh := ht.mul_const (c a)
    rw [zero_mul] at hh
    exact (hh.eventually (isOpen_powerBoundedSubring R |>.mem_nhds (Subring.zero_mem _))).mono
      fun _ h ↦ mem_powerBoundedSubring.mp h
  obtain ⟨n, hn⟩ := h.exists
  refine ⟨n, fun a ↦ ϖ ^ n * c a, hn, ?_⟩
  simp only [smul_eq_mul] at hc
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, hc, mul_one]

variable [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D]

/-- The auxiliary fraction is a power-bounded combination of the old
ones. An optional multiple of the denominator is allowed. -/
theorem solves_extra {g q : R} (T : Finset R) (fs : List R) (hT : ∀ a, a ∈ T ↔ a ∈ fs)
    (j : R →+* D) (hj : Continuous j) (hs : Solves g fs j) (c : R) (b : R → R)
    (hc : IsPowerBounded c) (hb : ∀ a ∈ T, IsPowerBounded (b a))
    (hq : q = c * g + ∑ a ∈ T, b a * a) :
    Solves g (q :: fs) j := by
  classical
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · have hx : ∀ a ∈ T, ∃ y : D, j g * y = j a ∧ IsPowerBounded y :=
      fun a ht ↦ hs _ ((hT a).mp ht)
    choose! y hy hyb using hx
    refine ⟨j c + ∑ a ∈ T, j (b a) * y a, ?_, ?_⟩
    · rw [mul_add, Finset.mul_sum, hq, map_add, map_mul, map_sum, mul_comm (j g)]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [mul_left_comm, hy i hi, map_mul]
    · apply mem_powerBoundedSubring.mp
      exact Subring.add_mem _ (mem_powerBoundedSubring.mpr
        (hc.map_of_isTateRing hj.continuousAt)) (Subring.sum_mem _ fun i hi ↦
          Subring.mul_mem _ (mem_powerBoundedSubring.mpr
            ((hb _ hi).map_of_isTateRing hj.continuousAt)) (mem_powerBoundedSubring.mpr (hyb _ hi)))
  exact hs _ ha

end Ceiling

section Chart

open TauCeti.Localization

variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T0Space A]

/-- The terminal graph quotient, starting with the separated completion
of the base, is the completed rational localization of the *original*
presentation. The auxiliary equation is automatically redundant.
No hypotheses of uniformity or completeness on R are used. -/
theorem localization (P : PairOfDefinition R) (T : Finset R) (g q : R) (fs : List R)
    (S : Type) [CommRing S] [Algebra R S] [IsLocalization.Away g S]
    (d : P.HasDenominatorPower T g S) (hT : ∀ a, a ∈ T ↔ a ∈ fs)
    (hq : IsUnit q) (c : R) (b : R → R)
    (hc : IsPowerBounded c) (hb : ∀ a ∈ T, IsPowerBounded (b a))
    (he : q = c * g + ∑ a ∈ T, b a * a)
    (φ : R →+* A) (hi : IsUniformInducing φ) (hd : DenseRange φ)
    (hs : Steps g (q :: fs) φ) :
    letI := P.locUniformSpace T g S d
    letI := P.isUniformAddGroup_locUniformSpace T g S d
    letI := P.isTopologicalRing_locUniformSpace T g S d
    (∃ j : A →+* Completion S, Continuous j ∧ j.comp φ = P.toCompletionLoc T g S d ∧
      Identifies g (Completion S) (q :: fs) φ j) ∧ IsUniform (Completion S) := by
  let _ := P.locUniformSpace T g S d
  have _ := P.isUniformAddGroup_locUniformSpace T g S d
  have _ := P.isTopologicalRing_locUniformSpace T g S d
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T g S d
  let ρ := P.toCompletionLoc T g S d
  have hρ : Continuous ρ := P.continuous_toCompletionLoc T g S d
  have hu : UniformContinuous ρ := uniformContinuous_of_continuousAt_zero ρ hρ.continuousAt
  let j := IsDenseInducing.extendRingHom hi hd hu
  have hj : Continuous j := IsDenseInducing.continuous_extendRingHom hi hd hu
  have heq : j.comp φ = ρ := RingHom.ext (IsDenseInducing.extendRingHom_eq hi hd hu)
  have hg : IsUnit (j (φ g)) := by
    change IsUnit ((j.comp φ) g)
    rw [heq, P.toCompletionLoc_apply]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S) g).map Completion.coeRingHom
  have hsol : Solves g (q :: fs) (j.comp φ) := by
    rw [heq]
    refine solves_extra T fs hT ρ hρ ?_ c b hc hb he
    intro a ha
    refine ⟨((divBy a g : S) : Completion S), ?_,
      isPowerBounded_completion_coe_of_isPowerBounded
        (P.isPowerBounded_divBy_locUniformSpace _ _ _ d ((hT a).mpr ha))⟩
    rw [mul_comm]
    exact P.map_divBy_mul_toCompletionLoc _ _ _ d a (RingHom.id _)
  have hext : Extends g (q :: fs) φ j := by
    intro C _ _ _ _ _ _ _ i hci hgi hsi
    have hip : Continuous (i.comp φ) := hci.comp hi.uniformContinuous.continuous
    have hg' : IsUnit ((i.comp φ) g) := hgi
    have hpb (a : R) (ha : a ∈ T) : IsPowerBounded (i.comp φ a * ↑hg'.unit⁻¹) := by
      obtain ⟨y, hy, hp⟩ := hsi a (List.mem_cons_of_mem _ ((hT a).mp ha))
      rw [← hy, mul_comm _ y, mul_assoc, hg'.mul_val_inv, mul_one]
      exact hp
    obtain ⟨ψ, ⟨hψ, hψi⟩, _⟩ := P.existsUnique_continuous_ringHom_completion_locTopology
      T g S d hip.continuousAt hg' hpb
    refine ⟨ψ, hψ, DFunLike.ext' (hd.equalizer (hψ.comp hj) hci ?_)⟩
    exact congrArg DFunLike.coe (show (ψ.comp j).comp φ = i.comp φ by
      rw [RingHom.comp_assoc, heq]
      exact hψi)
  have hid (ψ : Completion S →+* Completion S) (hψ : Continuous ψ) (he' : ψ.comp j = j) :
      ψ = RingHom.id _ := by
    apply P.eq_id_of_comp_toCompletionLoc_eq_self T g S d ψ hψ
    change ψ.comp ρ = ρ
    rw [← heq, ← RingHom.comp_assoc, he']
  obtain ⟨hm, hu'⟩ := compare g (q :: fs) φ j hs hj hg hsol hext hid (by simp)
    (Or.inr ⟨q, List.mem_cons_self, hq.map φ⟩)
  exact ⟨⟨j, hj, heq, hm⟩, hu'⟩

end Chart

/-- Reindexing the data along a homomorphism leaves every graph quotient
unchanged. -/
theorem steps_map_iff {S : Type} [CommRing S] [TopologicalSpace A]
    [IsTopologicalRing A] [IsTateRing A] (e : R →+* S) (φ : S →+* A) (g : R) (fs : List R) :
    Steps (e g) (fs.map e) φ ↔ Steps g fs (φ.comp e) := by
  induction fs generalizing A with
  | nil => simp [Steps]
  | cons f fs ih =>
    rw [List.map_cons, Steps, Steps, ih]
    rfl

section Stable
variable [UniformSpace R] [IsUniformAddGroup R] [IsTopologicalRing R] [IsTateRing R]
  [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
  [CompleteSpace A] [T0Space A]

/-- The original chart without the extra numerator, for the identity map
on a complete Tate ring. -/
theorem uniform_of_steps (P : PairOfDefinition A) (T : Finset A) (g q : A) (fs : List A)
    (S : Type) [CommRing S] [Algebra A S] [IsLocalization.Away g S]
    (d : P.HasDenominatorPower T g S) (hT : ∀ a, a ∈ T ↔ a ∈ fs)
    (hq : IsUnit q) (b : A → A) (hb : ∀ a ∈ T, IsPowerBounded (b a))
    (he : q = ∑ a ∈ T, b a * a)
    (hs : Steps g (q :: fs) (RingHom.id A)) :
    letI := P.locUniformSpace T g S d
    letI := P.isUniformAddGroup_locUniformSpace T g S d
    letI := P.isTopologicalRing_locUniformSpace T g S d
    IsUniform (Completion S) :=
  (localization P T g q fs S d hT hq 0 b isPowerBounded_zero hb
    (by rw [zero_mul, zero_add, he]) (RingHom.id A) IsUniformInducing.id denseRange_id hs).2

/-- Stable uniformity can be checked via graph steps on the completion,
using only data from the original ring. The auxiliary unit may be taken
to be a power of any fixed pseudouniformizer. -/
theorem stable_of_steps (φ : R →+* A) (hi : IsUniformInducing φ) (hd : DenseRange φ)
    {ϖ : R} (hϖ : IsPseudoUniformizer ϖ)
    (h : ∀ (T : Finset R) (g : R), IsOpen (Ideal.span (T : Set R) : Set R) →
      ∀ n : ℕ, Steps g (ϖ ^ n :: T.toList) φ) :
    IsStablyUniform R where
  isUniform_rationalLocalization P T g hT := by
    obtain ⟨n, b, hb, he⟩ := exists_floor T hT hϖ
    exact (localization P T g (ϖ ^ n) T.toList (Localization.Away g)
      (P.hasDenominatorPower_of_isOpen_span T g _ hT) (fun _ ↦ Finset.mem_toList.symm)
      (hϖ.isUnit.pow n) 0 b isPowerBounded_zero hb (by rw [zero_mul, zero_add, he]) φ hi hd
      (h T g hT n)).2

/-- This version accepts a graph construction over a complete ring and
automatically handles nonseparated presentations inducing it. -/
theorem stable_of_complete_steps (φ : R →+* A) (hi : IsUniformInducing φ) (hd : DenseRange φ)
    (h : ∀ (g q : A) (fs : List A), IsUnit q → Steps g (q :: fs) (RingHom.id A)) :
    IsStablyUniform R := by
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := R)
  refine stable_of_steps φ hi hd hϖ fun T g _ n ↦ ?_
  exact (steps_map_iff φ (RingHom.id A) g (ϖ ^ n :: T.toList)).mp
    (h _ _ _ ((hϖ.isUnit.pow n).map φ))

theorem stable (h : ∀ (g q : A) (fs : List A), IsUnit q →
    Steps g (q :: fs) (RingHom.id A)) : IsStablyUniform A :=
  stable_of_complete_steps (RingHom.id A) IsUniformInducing.id denseRange_id h

end Stable
end ScottishNine.Branch.Graph
end
