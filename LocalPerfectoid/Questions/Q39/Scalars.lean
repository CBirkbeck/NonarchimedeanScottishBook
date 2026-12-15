module

public import LocalPerfectoid.Questions.Q39.Modulo
public import LocalPerfectoid.Questions.Q39.AlgebraicStep
public import LocalPerfectoid.Questions.Q39.Vanishing

/-! # Scalar operations under the comparison modulo powers -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Center.Fibre

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum CategoryTheory CategoryTheory.Limits
  TopologicalSpace Opposite Inverse

variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
  [IsTopologicalRing B] [CompleteSpace B] [T0Space B]
  {P : PairOfDefinition B} {R : Subring B}
  (hR : ∀ ⦃a⦄, a ∈ R → IsPowerBounded a) (hP : P.ringOfDefinition ≤ R)
  (hs : (Integral.sections P R).IsSheaf) {π : R}
  (hπ : IsPseudoUniformizer (π : B)) (n : ℕ) {i : Model π}

omit [CompleteSpace B] [T0Space B] [IsUniformAddGroup B] in
theorem map_constant (x : spa R) (r : R) :
    toTarget hR hP x hπ n (i := i) rfl
      (quotient n _ ((center hπ i x).scalar r)) =
        Ideal.Quotient.mk _ (plusBase hR hP x hπ r) :=
  congrArg (Ideal.Quotient.mk _) (toPlus_base hR hP x hπ (i := i) rfl r)

open Integral in
theorem analyticMap_mult (i : Model π) (r : R) :
    multiply n i r ≫ analyticMap hR hP hs hπ n i =
      analyticMap hR hP hs hπ n i ≫ (push (centerHom hπ i)).map (modMult hR hP hs π n r) := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  apply funext
  rintro ⟨U⟩
  apply AddCommGrpCat.hom_ext
  apply AddMonoidHom.ext
  intro s
  let V := (Opens.map (centerHom hπ i)).obj U
  let F := quotientSheaf hR hP hs π n
  let t := (analyticMap hR hP hs hπ n i).hom.app (op U) s
  change (analyticMap hR hP hs hπ n i).hom.app (op U)
      (constant n r U * (show sections n U from s)) =
    (modMult hR hP hs π n r).hom.app (op V) t
  apply GermMap.section_ext F V
  intro x hx
  let E := quotientStalkIso hR hP hs x hπ n
  apply (ConcreteCategory.bijective_of_isIso E.hom).1
  refine (analyticMap_germ hR hP hs hπ n x U hx (constant n r U * (show sections n U from s))).trans ?_
  refine Eq.trans ?_ (modMult_germ hR hP hs hπ x n r V hx t).symm
  refine Eq.trans ?_ (congrArg (_ * ·) (analyticMap_germ hR hP hs hπ n x U hx s)).symm
  exact (map_mul (toTarget hR hP x hπ n (i := i) rfl) (quotient n _ ((center hπ i x).scalar r)) ((show sections n U from s).val ⟨center hπ i x,hx⟩)).trans (congrArg (· * _) (map_constant hR hP hπ n x (i := i) r))

open Integral

def integralClass (r : R) : Integral.H hR hP hs 0 :=
  (Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop).symm
    (Integral.intoPlus hR hP ⊤ _ (scalar_mem hR hP ⊤ r))

theorem integralClass_value (r : R) :
    Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop (integralClass hR hP hs r) =
      Integral.intoPlus hR hP ⊤ _ (scalar_mem hR hP ⊤ r) :=
  (Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop).apply_symm_apply _

theorem integralClass_surjective (hic : ∀ b : B, IsIntegral R b → b ∈ R) :
    Function.Surjective (integralClass hR hP hs) := by
  intro z
  have := Global.global_iso P R hR
  let t := zeroEquiv hR hP hs z
  obtain ⟨b,hb⟩ := (ConcreteCategory.bijective_of_isIso (Global.globalMap P R)).2 t.val
  have ho : IsOpen (R : Set B) := AddSubgroup.isOpen_of_mem_nhds R.toAddSubgroup
    (Filter.mem_of_superset (P.isOpen_ringOfDefinition.mem_nhds P.ringOfDefinition.zero_mem) hP)
  have : IsHuberRing B := ⟨⟨P⟩⟩
  have hi : IsIntegral R b := by
    apply isIntegral_of_forall_continuous_valuation_le_one ho
    have hb' : Global.globalMap P R b ∈ presentationLimitPlusSubring hR hP ⊤ := hb.symm ▸ t.property
    exact fun v hv hv' ↦ (Global.plus_iff P R hR hP b).mp hb' ⟨v,(mem_spa_iff ..).mpr ⟨hv,hv'⟩⟩
  refine ⟨⟨b,hic _ hi⟩,(zeroEquiv hR hP hs).injective (Subtype.ext ?_)⟩
  refine Eq.trans ?_ hb
  rw [zero_coe,integralClass_value,incl_intoPlus,Integral.scalar]
  have he : (homOfLE (le_top : (⊤ : Opens ↥(spa R)) ≤ ⊤)).op = 𝟙 _ :=
    Subsingleton.elim _ _
  erw [he,CategoryTheory.Functor.map_id,CommRingCat.id_apply]

set_option maxHeartbeats 750000 in
theorem whole_constant (i : Model π) (r : R) :
    whole _ (analyticMap hR hP hs hπ n i) 0 (constantClass n i r) =
      Sheaf.H.map (reduce hR hP hs (π^n)) 0 (integralClass hR hP hs r) := by
  apply (Sheaf.H.equiv₀ (quotientSheaf hR hP hs π n) isTerminalTop).injective
  refine (whole_sections _ (analyticMap hR hP hs hπ n i) (constantClass n i r)).trans ?_
  have hc : Sheaf.H.equiv₀ (additiveSheaf n i) isTerminalTop (constantClass n i r) =
      constant n r (⊤ : Opens (Fibre i)) :=
    (Sheaf.H.equiv₀ (additiveSheaf n i) isTerminalTop).apply_symm_apply _
  refine (congrArg ((analyticMap hR hP hs hπ n i).hom.app (op ⊤)) hc).trans ?_
  have hr : Sheaf.H.equiv₀ (quotientSheaf hR hP hs π n) isTerminalTop
      (Sheaf.H.map (reduce hR hP hs (π^n)) 0 (integralClass hR hP hs r)) =
      (reduce hR hP hs (π^n)).hom.app (op ⊤)
        (Sheaf.H.equiv₀ (plusSheaf hR hP hs) isTerminalTop (integralClass hR hP hs r)) := by
    erw [← Sheaf.H.equiv₀_naturality]
  refine Eq.trans ?_ (hr.trans (congrArg ((reduce hR hP hs (π^n)).hom.app (op ⊤))
    (integralClass_value hR hP hs r))).symm
  refine GermMap.section_ext (X := TopCat.of ↥(spa R)) (quotientSheaf hR hP hs π n) ⊤
    (s := (analyticMap hR hP hs hπ n i).hom.app (op ⊤)
      (constant n (i := i) r ⊤))
    (t := reducedSection hR hP hs π n
      (Integral.intoPlus hR hP ⊤ _ (scalar_mem hR hP ⊤ r))) ?_
  intro x hx
  apply (ConcreteCategory.bijective_of_isIso (quotientStalkIso hR hP hs x hπ n).hom).1
  refine (analyticMap_germ hR hP hs hπ n x ⊤ hx
    (constant n (i := i) r ⊤)).trans ?_
  refine Eq.trans ?_ (reducedSection_germ hR hP hs hπ n
    (Integral.intoPlus hR hP ⊤ _ (scalar_mem hR hP ⊤ r)) x hx).symm
  rw [plusGerm_scalar hR hP x hπ]
  exact map_constant hR hP hπ n (i := i) x r

end ScottishThirtyNine.Charts.Center.Fibre
end
