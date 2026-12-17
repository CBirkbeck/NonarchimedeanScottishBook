module

public import LocalPerfectoid.Questions.Q09.LaurentDescent
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.StableUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.LaurentCover.Uniform
import TauCeti.Topology.Algebra.Nonarchimedean.Completion.Surjective
import TauCeti.RingTheory.Adjoin.Inverse

/-!
# Surjectivity of the Laurent difference without noetherianity

We show directly that the difference on the uncompleted rings is an open
surjection, then apply surjectivity on completion. The decomposition argument
adapts the private calculation in Tau Ceti's LaurentCover.Uniform
(copyright 2026 The Tau Ceti contributors, Apache 2.0), using both
restriction maps symmetrically.
-/

@[expose] public section
noncomputable section
namespace ScottishNine.Laurent
open TauCeti.Huber Topology Filter ScottishThirty.Patching TauCeti.ValuationSpectrum
open TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace
open scoped Pointwise
attribute [local instance] Classical.decEq

section Completion

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [UniformSpace X] [UniformSpace Y] [UniformSpace Z]
    [IsUniformAddGroup X] [IsUniformAddGroup Y] [IsUniformAddGroup Z]
    [NonarchimedeanAddGroup (X × Y)] [(𝓝 (0 : X × Y)).IsCountablyGenerated]

/- After completion the kernel of an open difference map is approximated
by exact relations on the original pair. -/
omit [(𝓝 (0 : X × Y)).IsCountablyGenerated] in
private theorem complete_kernel (f : X × Y →+ Z) (hf : Continuous f)
    (ho : IsOpenMap f)
    (p : Completion X → Completion Z) (q : Completion Y → Completion Z)
    (hp : Continuous p) (hq : Continuous q)
    (he : ∀ (x : X) (y : Y), p x - q y = ((f (x, y) : Z) : Completion Z))
    (C : Set (Completion X × Completion Y)) (hc : IsClosed C)
    (hC : ∀ x y, f (x,y) = 0 → ((x : Completion X), (y : Completion Y)) ∈ C)
    (x : Completion X) (y : Completion Y) (h : p x = q y) : (x,y) ∈ C := by
  let a := AddMonoidHom.fst X Y
  let b := AddMonoidHom.snd X Y
  have ha : Continuous a := continuous_fst
  have hb : Continuous b := continuous_snd
  let u : X →+ X × Y := (AddMonoidHom.id _).prod 0
  let v : Y →+ X × Y := (0 : Y →+ X).prod (.id _)
  have hu : Continuous u := continuous_id.prodMk continuous_const
  have hv : Continuous v := continuous_const.prodMk continuous_id
  let j : Completion (X × Y) → Completion X × Completion Y :=
    fun z => (a.completion ha z, b.completion hb z)
  have hj : Continuous j := (a.continuous_completion ha).prodMk (b.continuous_completion hb)
  have e (z : Completion (X × Y)) : p (j z).1 - q (j z).2 = f.completion hf z := by
    induction z using Completion.induction_on with
    | hp => exact isClosed_eq ((hp.comp hj.fst).sub (hq.comp hj.snd)) (f.continuous_completion hf)
    | ih z => simp only [j, a.completion_coe, b.completion_coe, f.completion_coe]; exact he z.1 z.2
  let w := u.completion hu x + v.completion hv y
  have hw : j w = (x,y) := by
    unfold w
    clear h
    induction x, y using Completion.induction_on₂ with
    | hp =>
      exact isClosed_eq
        (hj.comp (((u.continuous_completion hu).comp continuous_fst).add
          ((v.continuous_completion hv).comp continuous_snd))) continuous_id
    | ih x y =>
      rw [u.completion_coe, v.completion_coe, ← Completion.coe_add]
      simp [j, a, b, u, v]
  have hw' : w ∈ (f.completion hf).ker := by
    rw [AddMonoidHom.mem_ker, ← e, hw]
    exact sub_eq_zero.mpr h
  rw [AddMonoidHom.ker_completion _ hf ho, ← SetLike.mem_coe,
    AddSubgroup.topologicalClosure_coe] at hw'
  rw [← hw]
  refine closure_minimal ?_ (hc.preimage hj) hw'
  rintro _ ⟨⟨x,y⟩,hxy,rfl⟩
  change j ((↑(x,y)) : Completion (X × Y)) ∈ C
  simp only [j, a.completion_coe, b.completion_coe]
  exact hC x y hxy

private theorem complete_diff (f : X × Y →+ Z) (hf : Continuous f)
    (ho : IsOpenMap f) (hs : Function.Surjective f)
    (p : Completion X → Completion Z) (q : Completion Y → Completion Z)
    (hp : Continuous p) (hq : Continuous q)
    (he : ∀ (x : X) (y : Y), p x - q y = ((f (x, y) : Z) : Completion Z))
    (z : Completion Z) : ∃ x y, p x - q y = z := by
  obtain ⟨w, rfl⟩ := f.surjective_completion hf hs ho z
  let a : X × Y →+ X := AddMonoidHom.fst X Y
  let b : X × Y →+ Y := AddMonoidHom.snd X Y
  have ha : Continuous a := continuous_fst
  have hb : Continuous b := continuous_snd
  refine ⟨a.completion ha w, b.completion hb w, ?_⟩
  induction w using Completion.induction_on with
  | hp => exact isClosed_eq ((hp.comp (a.continuous_completion ha)).sub
      (hq.comp (b.continuous_completion hb))) (f.continuous_completion hf)
  | ih xy =>
    rw [a.completion_coe, b.completion_coe, f.completion_coe]
    exact he xy.1 xy.2

end Completion

section Surj

variable {D : Type} [CommRing D] [TopologicalSpace D] (P : PairOfDefinition D) (f : D)
    (S₁ : Type) [CommRing S₁] [Algebra D S₁] [IsLocalization.Away (1 : D) S₁]
    (S₂ : Type) [CommRing S₂] [Algebra D S₂] [IsLocalization.Away f S₂]
    (S₁₂ : Type) [CommRing S₁₂] [Algebra D S₁₂] [IsLocalization.Away (1 * f) S₁₂]

local notation "L" => (insert f {1} : Finset D)
local notation "M" => ({1} : Finset D)
local notation "O" => ({f * f, f, 1} : Finset D)
local notation "u" => (IsLocalization.Away.lift (1 : D)
  (IsLocalization.Away.isUnit_of_dvd (1 * f) (Exists.intro f rfl)) : S₁ →+* S₁₂)
local notation "v" => (IsLocalization.Away.lift f
  (IsLocalization.Away.isUnit_of_dvd (1 * f) (Exists.intro 1 (mul_comm 1 f))) : S₂ →+* S₁₂)

private theorem split_ring {z : S₁₂} (hz : z ∈ locSubring P O (1 * f) S₁₂) :
    ∃ x ∈ locSubring P L 1 S₁, ∃ y ∈ locSubring P M f S₂, u x - v y = z := by
  have hz' : z ∈ Algebra.adjoin P.ringOfDefinition
      {algebraMap D S₁₂ f, (divBy 1 (1 * f) : S₁₂)} := by
    rw [locSubring_eq_adjoin, Subalgebra.mem_toSubring] at hz
    exact Algebra.adjoin_le (by simp [Set.range_subset_iff, Algebra.mem_adjoin_of_mem]) hz
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp <|
    (TauCeti.Algebra.toSubmodule_adjoin_pair_eq_sup_of_mul_eq_one (by simp)).le hz'
  have h₁ : a ∈ (locSubring P L 1 S₁).map u := by
    refine Subring.closure_le.mpr ?_ (Algebra.mem_adjoin_iff.mp ha)
    rintro _ (⟨c, rfl⟩ | rfl)
    · refine ⟨_, algebraMap_mem_locSubring P _ 1 S₁ c.property, ?_⟩
      rw [IsLocalization.Away.lift_eq, IsScalarTower.algebraMap_apply P.ringOfDefinition D S₁₂,
        Algebra.algebraMap_ofSubsemiring_apply]
    · refine ⟨divBy f 1, divBy_mem_locSubring P _ 1 S₁ (by simp), ?_⟩
      rw [awayLift_divBy 1 f (1 * f) rfl]
      simp
  have h₂ : b ∈ (locSubring P M f S₂).map v := by
    refine Subring.closure_le.mpr ?_ (Algebra.mem_adjoin_iff.mp hb)
    rintro _ (⟨c, rfl⟩ | rfl)
    · refine ⟨_, algebraMap_mem_locSubring P _ f S₂ c.property, ?_⟩
      rw [IsLocalization.Away.lift_eq, IsScalarTower.algebraMap_apply P.ringOfDefinition D S₁₂,
        Algebra.algebraMap_ofSubsemiring_apply]
    · refine ⟨divBy 1 f, divBy_mem_locSubring P _ f S₂ (by simp), ?_⟩
      rw [awayLift_divBy f 1 (1 * f) (mul_comm 1 f), mul_one]
  obtain ⟨x, hx, rfl⟩ := h₁
  obtain ⟨y, hy, rfl⟩ := h₂
  exact ⟨x, hx, -y, neg_mem hy, by rw [map_neg, sub_neg_eq_add]⟩

private theorem split_ideal (n : ℕ) {z : S₁₂} (hz : z ∈ locIdealImage P O (1 * f) S₁₂ n) :
    ∃ x ∈ locIdealImage P L 1 S₁ n, ∃ y ∈ locIdealImage P M f S₂ n, u x - v y = z := by
  rw [mem_locIdealImage_iff, locIdeal_pow] at hz
  obtain ⟨d, hd, rfl⟩ := hz
  let _ := (toLocSubring P O (1 * f) S₁₂).toAlgebra
  refine Submodule.smul_induction_on ((Ideal.smul_top_eq_map (P.idealOfDefinition ^ n)).ge hd)
    (fun b hb c _ ↦ ?_) fun _ _ ⟨x, hx, y, hy, h⟩ ⟨x', hx', y', hy', h'⟩ ↦ ?_
  · obtain ⟨x, hx, y, hy, he⟩ := split_ring P f S₁ S₂ S₁₂ c.property
    refine ⟨algebraMap D S₁ b * x, ?_, algebraMap D S₂ b * y, ?_, ?_⟩
    · exact locIdealImage_mul_locSubring_subset P _ _ _ n
        (Set.mul_mem_mul (algebraMap_mem_locIdealImage P _ _ _ hb) hx)
    · exact locIdealImage_mul_locSubring_subset P _ _ _ n
        (Set.mul_mem_mul (algebraMap_mem_locIdealImage P _ _ _ hb) hy)
    · rw [Algebra.smul_def, RingHom.algebraMap_toAlgebra, MulMemClass.coe_mul,
        toLocSubring_apply, map_mul, map_mul, IsLocalization.Away.lift_eq,
        IsLocalization.Away.lift_eq, ← mul_sub, he]
  · exact ⟨x+x', add_mem hx hx', y+y', add_mem hy hy', by
      rw [map_add, map_add, add_sub_add_comm, h, h', AddMemClass.coe_add]⟩

variable [IsTopologicalRing D]

/-- Exact pairs are limits of diagonal elements, and the difference is
surjective, without any uniformity hypothesis on the Huber ring. -/
theorem laurent_approximation (hden₁ : HasDenominatorPower P L 1 S₁)
    (hden₂ : HasDenominatorPower P M f S₂)
    (hden₁₂ : HasDenominatorPower P O (1 * f) S₁₂) :
    letI := locUniformSpace P L 1 S₁ hden₁
    letI := isUniformAddGroup_locUniformSpace P L 1 S₁ hden₁
    letI := isTopologicalRing_locUniformSpace P L 1 S₁ hden₁
    letI := locUniformSpace P M f S₂ hden₂
    letI := isUniformAddGroup_locUniformSpace P M f S₂ hden₂
    letI := isTopologicalRing_locUniformSpace P M f S₂ hden₂
    letI := locUniformSpace P O (1 * f) S₁₂ hden₁₂
    letI := isUniformAddGroup_locUniformSpace P O (1 * f) S₁₂ hden₁₂
    letI := isTopologicalRing_locUniformSpace P O (1 * f) S₁₂ hden₁₂
    (∀ z : Completion S₁₂, ∃ x y,
      restrictionRingHom P L 1 S₁ hden₁ O (1 * f) S₁₂ hden₁₂ f rfl (by simp) x -
      restrictionRingHom P M f S₂ hden₂ O (1 * f) S₁₂ hden₁₂ 1 (mul_comm 1 f) (by simp) y = z) ∧
    ∀ x y, restrictionRingHom P L 1 S₁ hden₁ O (1 * f) S₁₂ hden₁₂ f rfl (by simp) x =
      restrictionRingHom P M f S₂ hden₂ O (1 * f) S₁₂ hden₁₂ 1 (mul_comm 1 f) (by simp) y →
      (x,y) ∈ closure (Set.range ((toCompletionLoc P L 1 S₁ hden₁).prod
        (toCompletionLoc P M f S₂ hden₂))) := by
  let _ := locUniformSpace P L 1 S₁ hden₁
  have _ := isUniformAddGroup_locUniformSpace P L 1 S₁ hden₁
  have _ := isTopologicalRing_locUniformSpace P L 1 S₁ hden₁
  have _ := isHuberRing_locUniformSpace P L 1 S₁ hden₁
  let _ := locUniformSpace P M f S₂ hden₂
  have _ := isUniformAddGroup_locUniformSpace P M f S₂ hden₂
  have _ := isTopologicalRing_locUniformSpace P M f S₂ hden₂
  have _ := isHuberRing_locUniformSpace P M f S₂ hden₂
  let _ := locUniformSpace P O (1 * f) S₁₂ hden₁₂
  have _ := isUniformAddGroup_locUniformSpace P O (1 * f) S₁₂ hden₁₂
  have _ := isTopologicalRing_locUniformSpace P O (1 * f) S₁₂ hden₁₂
  let d : S₁ × S₂ →+ S₁₂ :=
    (u).toAddMonoidHom.comp (.fst _ _) - (v).toAddMonoidHom.comp (.snd _ _)
  have hu : Continuous u := by
    have h := continuous_awayLift_locTopology P L 1 S₁ hden₁ O (1 * f) S₁₂
        hden₁₂ f rfl (by simp)
    rw [← locUniformSpace_toTopologicalSpace, ← locUniformSpace_toTopologicalSpace] at h
    exact h
  have hv : Continuous v := by
    have h := continuous_awayLift_locTopology P M f S₂ hden₂ O (1 * f) S₁₂
        hden₁₂ 1 (mul_comm 1 f) (by simp)
    rw [← locUniformSpace_toTopologicalSpace, ← locUniformSpace_toTopologicalSpace] at h
    exact h
  have hd : Continuous d := (hu.comp continuous_fst).sub (hv.comp continuous_snd)
  have hs : Function.Surjective d := by
    have : IsLocalization.Away f S₁₂ := by
      simpa only [one_mul] using (inferInstance : IsLocalization.Away (1 * f) S₁₂)
    let e := IsLocalization.algEquiv (Submonoid.powers f) S₂ S₁₂
    have h : v = e.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers f)
      ext a
      exact (IsLocalization.Away.lift_eq f (IsLocalization.Away.isUnit_of_dvd
        (S := S₁₂) (1 * f) ⟨1, mul_comm 1 f⟩) a).trans (e.commutes a).symm
    intro z
    obtain ⟨x, hx⟩ := e.surjective z
    refine ⟨(0, -x), ?_⟩
    change u 0 - v (-x) = z
    rw [map_zero, h, map_neg, zero_sub, neg_neg]
    exact hx
  have hb₁ := hasBasis_nhds_zero_locTopology P L 1 S₁ hden₁
  have hb₂ := hasBasis_nhds_zero_locTopology P M f S₂ hden₂
  have hb₁₂ := hasBasis_nhds_zero_locTopology P O (1 * f) S₁₂ hden₁₂
  rw [← locUniformSpace_toTopologicalSpace] at hb₁ hb₂ hb₁₂
  have ho : IsOpenMap d := by
    apply IsTopologicalAddGroup.isOpenMap_iff_nhds_zero.mpr
    intro W hW
    obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hW
    obtain ⟨i, -, hi⟩ := hb₁.mem_iff.mp hU
    obtain ⟨j, -, hj⟩ := hb₂.mem_iff.mp hV
    refine hb₁₂.mem_iff.mpr
      ⟨max i j, trivial, fun z hz => ?_⟩
    obtain ⟨x,hx,y,hy,h⟩ := split_ideal P f S₁ S₂ S₁₂ (max i j) hz
    rw [← h]
    exact hUV (a := (x, y)) ⟨hi (locIdealImage_antitone _ _ _ _ (le_max_left i j) hx),
      hj (locIdealImage_antitone _ _ _ _ (le_max_right i j) hy)⟩
  let p := restrictionRingHom P L 1 S₁ hden₁ O (1 * f) S₁₂ hden₁₂ f rfl (by simp)
  let q := restrictionRingHom P M f S₂ hden₂ O (1 * f) S₁₂ hden₁₂ 1 (mul_comm 1 f) (by simp)
  have hp : Continuous p :=
    continuous_restrictionRingHom P L 1 S₁ hden₁ O (1 * f) S₁₂ hden₁₂ f rfl (by simp)
  have hq : Continuous q :=
    continuous_restrictionRingHom P M f S₂ hden₂ O (1 * f) S₁₂ hden₁₂ 1 (mul_comm 1 f) (by simp)
  have he (x : S₁) (y : S₂) : p x - q y = (↑(d (x,y)) : Completion S₁₂) := by
    unfold p q
    rw [restrictionRingHom_coe, restrictionRingHom_coe]
    exact (Completion.coe_sub (u x) (v y)).symm
  refine ⟨complete_diff d hd ho hs p q hp hq he,
    complete_kernel d hd ho p q hp hq he _ isClosed_closure ?_⟩
  intro x y h
  obtain ⟨a,rfl⟩ := IsLocalization.Away.algebraMap_surjective_of_isIdempotentElem (1 : D) .one x
  have : IsLocalization.Away f S₁₂ := .of_associated (.of_eq (one_mul f))
  have hy : algebraMap D S₂ a = y := by
    apply (IsLocalization.bijective (.powers f) _ (IsLocalization.Away.lift_comp f
      (IsLocalization.Away.isUnit_of_dvd (S := S₁₂) (1 * f) ⟨1, mul_comm 1 f⟩))).injective
    change u (algebraMap D S₁ a) - v y = 0 at h
    rw [IsLocalization.Away.lift_eq] at h ⊢
    exact sub_eq_zero.mp h
  subst y
  exact subset_closure ⟨a,by simp only [RingHom.prod_apply, toCompletionLoc_apply]⟩

/-- The difference of the two completed Laurent restrictions is surjective, even
before assuming that the base is complete or uniform. -/
theorem laurent_surjective (hden₁ : HasDenominatorPower P L 1 S₁)
    (hden₂ : HasDenominatorPower P M f S₂)
    (hden₁₂ : HasDenominatorPower P O (1 * f) S₁₂) :
    letI := locUniformSpace P L 1 S₁ hden₁
    letI := isUniformAddGroup_locUniformSpace P L 1 S₁ hden₁
    letI := isTopologicalRing_locUniformSpace P L 1 S₁ hden₁
    letI := locUniformSpace P M f S₂ hden₂
    letI := isUniformAddGroup_locUniformSpace P M f S₂ hden₂
    letI := isTopologicalRing_locUniformSpace P M f S₂ hden₂
    letI := locUniformSpace P O (1 * f) S₁₂ hden₁₂
    letI := isUniformAddGroup_locUniformSpace P O (1 * f) S₁₂ hden₁₂
    letI := isTopologicalRing_locUniformSpace P O (1 * f) S₁₂ hden₁₂
    ∀ z : Completion S₁₂, ∃ x y,
      restrictionRingHom P L 1 S₁ hden₁ O (1 * f) S₁₂ hden₁₂ f rfl (by simp) x -
      restrictionRingHom P M f S₂ hden₂ O (1 * f) S₁₂ hden₁₂ 1 (mul_comm 1 f) (by simp) y = z := by
  exact (laurent_approximation P f S₁ S₂ S₁₂ hden₁ hden₂ hden₁₂).1

end Surj

variable {D : Type} [CommRing D] [UniformSpace D] [IsUniformAddGroup D]
    [IsTopologicalRing D] [IsTateRing D] [CompleteSpace D] [T0Space D] [IsStablyUniform D]

set_option maxHeartbeats 2000000 in
/-- The three actual rings of a Laurent cut satisfy the hypotheses for
binary descent. On the overlap both bounds hold simultaneously. -/
theorem exists_laurent (f : D) :
    ∃ (B C E : Type) (_ : CommRing B) (_ : CommRing C) (_ : CommRing E)
      (_ : UniformSpace B) (_ : UniformSpace C) (_ : UniformSpace E)
      (_ : IsUniformAddGroup B) (_ : IsUniformAddGroup C) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing B) (_ : IsTopologicalRing C) (_ : IsTopologicalRing E)
      (_ : IsTateRing B) (_ : IsTateRing C) (_ : IsTateRing E)
      (_ : CompleteSpace B) (_ : CompleteSpace C) (_ : CompleteSpace E)
      (_ : T2Space B) (_ : T2Space C) (_ : T2Space E)
      (_ : IsStablyUniform B) (_ : IsStablyUniform C) (_ : IsStablyUniform E)
      (l : D →+* B) (r : D →+* C) (p : B →+* E) (q : C →+* E),
      StrictCut l r p q ∧ IsPowerBounded (l f) ∧
      (∃ y : C, r f * y = 1 ∧ IsPowerBounded y) ∧
      IsPowerBounded (p (l f)) ∧ (∃ z : E, p (l f) * z = 1 ∧ IsPowerBounded z) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
  have : IsUniform D := IsStablyUniform.isUniform
  let S₁ := Localization.Away (1 : D)
  let S₂ := Localization.Away f
  let S₁₂ := Localization.Away (1 * f)
  let T₁ : Finset D := {f, 1}
  let T₂ : Finset D := {1}
  let T₁₂ : Finset D := {f * f, f, 1}
  have hT (T : Finset D) (h : 1 ∈ T) : IsOpen (Ideal.span (T : Set D) : Set D) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T : Set D) from h)) isUnit_one]
    simp
  have h₁ := P.hasDenominatorPower_denom_one T₁ S₁
  have h₂ := P.hasDenominatorPower_of_isOpen_span T₂ f S₂ (hT T₂ (by simp [T₂]))
  have h₁₂ := P.hasDenominatorPower_mul T₁ T₂ T₁₂ 1 f S₁ S₂ S₁₂
    (by simp [T₁, T₁₂]) (by simp [T₂, T₁₂]) h₁ h₂
  let _ := P.locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isUniformAddGroup_locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isTopologicalRing_locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁ 1 S₁ h₁
  have _ := P.isStablyUniform_completion_locTopology T₁ 1 S₁ h₁
    (hT T₁ (by simp [T₁]))
  let _ := P.locUniformSpace T₂ f S₂ h₂
  have _ := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₂ f S₂ h₂
  have _ := P.isStablyUniform_completion_locTopology T₂ f S₂ h₂
    (hT T₂ (by simp [T₂]))
  let _ := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isStablyUniform_completion_locTopology T₁₂ (1 * f) S₁₂ h₁₂
    (hT T₁₂ (by simp [T₁₂]))
  let l := P.toCompletionLoc T₁ 1 S₁ h₁
  let r := P.toCompletionLoc T₂ f S₂ h₂
  let p := P.restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂])
  let q := P.restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp [T₂, T₁₂])
  have hex : Function.Exact (l.prod r) (delta p q) :=
    laurentCover_exact_of_isUniform P f S₁ S₂ h₂ S₁₂
  have cut : Cut l r p q := by
    constructor
    · intro x
      exact sub_eq_zero.mp ((hex (l x, r x)).mpr ⟨x, rfl⟩)
    · intro x y hx hy
      exact (isClosedEmbedding_laurentCover_of_isUniform P f S₁ S₂ h₂).injective (Prod.ext hx hy)
    · intro x y h
      obtain ⟨a, ha⟩ := (hex (x, y)).mp (sub_eq_zero.mpr h)
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    · exact laurent_surjective P f S₁ S₂ S₁₂ h₁ h₂ h₁₂
  have H : StrictCut l r p q := strict_of_complete cut
    (P.continuous_toCompletionLoc T₁ 1 S₁ h₁) (P.continuous_toCompletionLoc T₂ f S₂ h₂)
    (P.continuous_restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂]))
    (P.continuous_restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f)
      (by simp [T₂, T₁₂]))
  have hl : IsPowerBounded (l f) := by
    have h := isPowerBounded_completion_coe_of_isPowerBounded
      (P.isPowerBounded_divBy_locUniformSpace T₁ 1 S₁ h₁ (t := f) (by simp [T₁]))
    rw [show (divBy f 1 : S₁) = algebraMap D S₁ f by
      simpa using divBy_mul_cancel_right (S := S₁) f 1] at h
    simpa only [l, toCompletionLoc_apply] using h
  let y : Completion S₂ := ((divBy 1 f : S₂) : Completion S₂)
  have hy : IsPowerBounded y := isPowerBounded_completion_coe_of_isPowerBounded
    (P.isPowerBounded_divBy_locUniformSpace T₂ f S₂ h₂ (t := 1) (by simp [T₂]))
  have he : r f * y = 1 := by
    simp [r, y, ← Completion.coe_mul, Completion.coe_one]
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Completion S₁)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Completion S₂)
  exact ⟨Completion S₁, Completion S₂, Completion S₁₂,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    l, r, p, q, H, hl, ⟨y, he, hy⟩,
    IsPowerBounded.map_of_isPseudoUniformizer hπ H.cp.continuousAt hl,
    q y, by rw [H.comm, ← map_mul, he, map_one],
    IsPowerBounded.map_of_isPseudoUniformizer hϖ H.cq.continuousAt hy⟩

end ScottishNine.Laurent
end
