module

public import LocalPerfectoid.Questions.Q18.Patching
public import LocalPerfectoid.Questions.Q09.LaurentCover
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Localization.CompletedHomeomorph

/-! # The patching square of a Laurent cover -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open UniformSpace Topology ScottishNine.Laurent
attribute [local instance] Classical.decEq

open TauCeti
open TauCeti.Localization

variable {A : Type} [CommRing A]

/-- A lift from a localization is dense whenever the source already
contains the inverse of its denominator. -/
theorem dense_lift {C S : Type} [CommRing C] [CommRing S] [Algebra A S]
    (s : A) [IsLocalization.Away s S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] (r : A →+* C) (q : C →+* Completion S)
    (he : ∀ x, q (r x) = ((algebraMap A S x : S) : Completion S)) (hs : IsUnit (r s)) :
    DenseRange q := by
  apply Completion.denseRange_coe.mono
  rintro _ ⟨x, rfl⟩
  obtain ⟨n, a, hx⟩ := IsLocalization.Away.surj s x
  obtain ⟨y, hy⟩ := (hs.pow n).exists_left_inv
  refine ⟨r a * y, (hs.map q |>.pow n).mul_left_inj.mp ?_⟩
  rw [← map_pow, ← map_mul, mul_assoc, hy, mul_one, he, map_pow, he]
  have h := congrArg (Completion.coeRingHom : S →+* _) hx
  rw [map_mul, map_pow] at h
  exact h.symm

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T0Space A]

omit [IsUniformAddGroup A] [CompleteSpace A] [T0Space A] in
/-- Every point of a rational open lifts to a prime ideal of its actual
completed localization, contracting to the support of that point. -/
theorem lift_support (P : PairOfDefinition A) (T : Finset A) (s : A) (S : Type)
    [CommRing S] [Algebra A S] [IsLocalization.Away s S] (h : HasDenominatorPower P T s S)
    (v : TauCeti.ValuationSpectrum A) (hv : v ∈ rationalSubset (powerBoundedSubring A) T s) :
    letI := P.locUniformSpace T s S h
    letI := P.isUniformAddGroup_locUniformSpace T s S h
    letI := P.isTopologicalRing_locUniformSpace T s S h
    ∃ p : Ideal (Completion S), p.IsPrime ∧ p.comap (P.toCompletionLoc T s S h) = v.supp := by
  let _ := P.locUniformSpace T s S h
  let _ := P.isUniformAddGroup_locUniformSpace T s S h
  let _ := P.isTopologicalRing_locUniformSpace T s S h
  let x : (Subtype.val ⁻¹' rationalSubset (powerBoundedSubring A) T s :
      Set (spa (powerBoundedSubring A))) :=
    ⟨⟨v, ((mem_rationalSubset_iff ..).mp hv).1⟩, hv⟩
  let e := spaCompletedLocalizationHomeomorph P _ P.le_powerBoundedSubring T s S h
  let y := e.symm x
  have hy : comap (P.toCompletionLoc T s S h) y.val = v := by
    have h' := spaComapLoc_spaCompletedLocalizationHomeomorph_symm P _
      P.le_powerBoundedSubring T s S h x
    have hy' := congrArg Subtype.val h'
    rw [spaComapLoc_val] at hy'
    exact hy'
  refine ⟨y.val.supp, inferInstance, ?_⟩
  exact (supp_comap _ _).symm.trans (congrArg supp hy)

/-- Both sides of the Laurent cut together see every maximal ideal. -/
theorem covers (P : PairOfDefinition A) (a : A)
    (h : HasDenominatorPower P ({a, 1} : Finset A) 1 (Localization.Away (1 : A)))
    (h' : HasDenominatorPower P ({1} : Finset A) a (Localization.Away a)) :
    letI := P.locUniformSpace ({a, 1} : Finset A) 1 _ h
    letI := P.isUniformAddGroup_locUniformSpace ({a, 1} : Finset A) 1 _ h
    letI := P.isTopologicalRing_locUniformSpace ({a, 1} : Finset A) 1 _ h
    letI := P.locUniformSpace ({1} : Finset A) a _ h'
    letI := P.isUniformAddGroup_locUniformSpace ({1} : Finset A) a _ h'
    letI := P.isTopologicalRing_locUniformSpace ({1} : Finset A) a _ h'
    letI := (P.toCompletionLoc ({a, 1} : Finset A) 1 _ h).toAlgebra
    letI := (P.toCompletionLoc ({1} : Finset A) a _ h').toAlgebra
    ExactSquare.CoversMaximal A (Completion (Localization.Away (1 : A)))
      (Completion (Localization.Away a)) := by
  let _ := P.locUniformSpace ({a, 1} : Finset A) 1 _ h
  let _ := P.isUniformAddGroup_locUniformSpace ({a, 1} : Finset A) 1 _ h
  let _ := P.isTopologicalRing_locUniformSpace ({a, 1} : Finset A) 1 _ h
  let _ := P.locUniformSpace ({1} : Finset A) a _ h'
  let _ := P.isUniformAddGroup_locUniformSpace ({1} : Finset A) a _ h'
  let _ := P.isTopologicalRing_locUniformSpace ({1} : Finset A) a _ h'
  let _ := (P.toCompletionLoc ({a, 1} : Finset A) 1 _ h).toAlgebra
  let _ := (P.toCompletionLoc ({1} : Finset A) a _ h').toAlgebra
  rw [ExactSquare.coversMaximal_iff]
  intro m hm
  obtain ⟨v, hv, rfl⟩ := exists_mem_spa_supp_eq_of_isMaximal _
    (isRingOfIntegralElements_powerBoundedSubring A) m
  rcases v.toValuativeRel.vle_total a 1 with ha | ha
  · left
    refine lift_support P ({a, 1} : Finset A) 1 _ h v ((mem_rationalSubset_iff ..).mpr
      ⟨hv, ?_, v.toValuativeRel.not_vle_one_zero⟩)
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact ha
    · exact (v.toValuativeRel.vle_total 1 1).elim id id
  · right
    refine lift_support P ({1} : Finset A) a _ h' v ((mem_rationalSubset_iff ..).mpr
      ⟨hv, ?_, fun h₀ ↦ v.toValuativeRel.not_vle_one_zero (v.toValuativeRel.vle_trans ha h₀)⟩)
    simpa using ha

section Square

variable {R B C D : Type} [CommRing R] [CommRing B] [CommRing C] [CommRing D]

/-- The three properties needed to perform finite étale gluing. -/
def Patchable (l : R →+* B) (r : R →+* C) (p : B →+* D) (q : C →+* D) : Prop :=
  let _ := l.toAlgebra
  let _ := r.toAlgebra
  let _ := p.toAlgebra
  let _ := q.toAlgebra
  let _ := (p.comp l).toAlgebra
  ExactSquare R B C D ∧ ExactSquare.CoversMaximal R B C ∧
    ∃ (_ : IsScalarTower R B D) (_ : IsScalarTower R C D), UniversalPatching R B C D

variable [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R]
    [UniformSpace B] [IsUniformAddGroup B] [IsTopologicalRing B]
    [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
    [UniformSpace C] [IsUniformAddGroup C] [IsTopologicalRing C]
    [IsTateRing C] [IsUniform C] [CompleteSpace C]
    [TopologicalSpace D] [IsTopologicalRing D] [IsTateRing D] [IsUniform D] [T2Space D]
    {l : R →+* B} {r : R →+* C} {p : B →+* D} {q : C →+* D}

theorem patchable (H : StrictCut l r p q) (hd : DenseRange q)
    (hm : letI := l.toAlgebra
          letI := r.toAlgebra
          ExactSquare.CoversMaximal R B C) :
    Patchable l r p q := by
  let _ := l.toAlgebra
  let _ := r.toAlgebra
  let _ := p.toAlgebra
  let _ := q.toAlgebra
  let _ := (p.comp l).toAlgebra
  have h₁ : IsScalarTower R B D := IsScalarTower.of_algebraMap_eq' rfl
  have h₂ : IsScalarTower R C D := IsScalarTower.of_algebraMap_eq H.comm
  refine ⟨exact_square (A := R) (B := B) (C := C) (D := D) H, hm, h₁, h₂, ?_⟩
  exact universal (A := R) (B := B) (C := C) (D := D) H hd

end Square

/-- The actual completed localizations in a Laurent cover of a complete
stably uniform Tate ring form a patching square. -/
theorem laurent [IsStablyUniform A] (P : PairOfDefinition A) (f : A) :
    let S₁ := Localization.Away (1 : A)
    let S₂ := Localization.Away f
    let S₁₂ := Localization.Away (1 * f)
    let T₁ : Finset A := {f, 1}
    let T₂ : Finset A := {1}
    let T₁₂ : Finset A := {f * f, f, 1}
    let h₁ := P.hasDenominatorPower_denom_one T₁ S₁
    let h₂ := P.hasDenominatorPower_of_isOpen_span T₂ f S₂ (by
      rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T₂ : Set A) by simp [T₂]))
        isUnit_one]
      simp)
    let h₁₂ := P.hasDenominatorPower_mul T₁ T₂ T₁₂ 1 f S₁ S₂ S₁₂
      (by simp [T₁, T₁₂]) (by simp [T₂, T₁₂]) h₁ h₂
    letI := P.locUniformSpace T₁ 1 S₁ h₁
    letI := P.isUniformAddGroup_locUniformSpace T₁ 1 S₁ h₁
    letI := P.isTopologicalRing_locUniformSpace T₁ 1 S₁ h₁
    letI := P.locUniformSpace T₂ f S₂ h₂
    letI := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
    letI := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
    letI := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
    letI := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
    letI := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
    let l := P.toCompletionLoc T₁ 1 S₁ h₁
    let r := P.toCompletionLoc T₂ f S₂ h₂
    let p := P.restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂])
    let q := P.restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f)
      (by simp [T₂, T₁₂])
    Patchable l r p q := by
  have : IsUniform A := IsStablyUniform.isUniform
  let S₁ := Localization.Away (1 : A)
  let S₂ := Localization.Away f
  let S₁₂ := Localization.Away (1 * f)
  let T₁ : Finset A := {f, 1}
  let T₂ : Finset A := {1}
  let T₁₂ : Finset A := {f * f, f, 1}
  let h₁ := P.hasDenominatorPower_denom_one T₁ S₁
  let h₂ := P.hasDenominatorPower_of_isOpen_span T₂ f S₂ (by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T₂ : Set A) by simp [T₂]))
      isUnit_one]
    simp)
  let h₁₂ := P.hasDenominatorPower_mul T₁ T₂ T₁₂ 1 f S₁ S₂ S₁₂
    (by simp [T₁, T₁₂]) (by simp [T₂, T₁₂]) h₁ h₂
  let _ := P.locUniformSpace T₁ 1 S₁ h₁
  let _ := P.isUniformAddGroup_locUniformSpace T₁ 1 S₁ h₁
  let _ := P.isTopologicalRing_locUniformSpace T₁ 1 S₁ h₁
  let _ := P.locUniformSpace T₂ f S₂ h₂
  let _ := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
  let _ := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
  let _ := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  let _ := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  let _ := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  let l := P.toCompletionLoc T₁ 1 S₁ h₁
  let r := P.toCompletionLoc T₂ f S₂ h₂
  let p := P.restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂])
  let q := P.restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp [T₂, T₁₂])
  have hT (T : Finset A) (h : 1 ∈ T) : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T : Set A) from h)) isUnit_one]
    simp
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁ 1 S₁ h₁
  have _ := P.isStablyUniform_completion_locTopology T₁ 1 S₁ h₁ (hT T₁ (by simp [T₁]))
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₂ f S₂ h₂
  have _ := P.isStablyUniform_completion_locTopology T₂ f S₂ h₂ (hT T₂ (by simp [T₂]))
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isStablyUniform_completion_locTopology T₁₂ (1 * f) S₁₂ h₁₂ (hT T₁₂ (by simp [T₁₂]))
  have : IsUniform (Completion S₁) := IsStablyUniform.isUniform
  have : IsUniform (Completion S₂) := IsStablyUniform.isUniform
  have : IsUniform (Completion S₁₂) := IsStablyUniform.isUniform
  have hex : Function.Exact (l.prod r) (delta p q) :=
    laurentCover_exact_of_isUniform P f S₁ S₂ h₂ S₁₂
  have cut : ScottishThirty.Patching.Cut l r p q := by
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
  refine patchable H (dense_lift (1 * f) r q ?_ ?_) (covers P f h₁ h₂)
  · intro x
    have hq := P.restrictionRingHom_comp_toCompletionLoc T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂
      1 (mul_comm 1 f) (by simp [T₂, T₁₂])
    exact (DFunLike.congr_fun hq x).trans (P.toCompletionLoc_apply T₁₂ (1 * f) S₁₂ h₁₂ x)
  · rw [one_mul, show r f = ((algebraMap A S₂ f : S₂) : Completion S₂) from
      P.toCompletionLoc_apply T₂ f S₂ h₂ f]
    exact (IsLocalization.Away.algebraMap_isUnit (S := S₂) f).map Completion.coeRingHom

end ScottishEighteen.Patch
end
