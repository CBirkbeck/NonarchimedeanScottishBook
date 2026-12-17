module
public import LocalPerfectoid.Questions.Q20.Geometric
public import LocalPerfectoid.Questions.Q20.FibreExtension

/-! # Recognizing subintegrality by geometric points over a base with perfect residues -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary

open Function
set_option maxHeartbeats 1400000

/-- Going through the image avoids an injectivity hypothesis on the map
being tested. The source may have nilpotents. -/
theorem subintegral_of_points {A D E : Type} [CommRing A] [CommRing D] [CommRing E]
    [Algebra A D] [Algebra A E] [Algebra.IsIntegral A E] (j : D →ₐ[A] E)
    (hf : ∀ (q : Ideal A) [q.IsPrime], PerfectField q.ResidueField)
    (hl : ∀ (K : Type) [Field K] [IsAlgClosed K] (f : D →+* K),
      ∃ g : E →+* K, g.comp j.toRingHom = f)
    (hu : ∀ (K : Type) [Field K] [IsAlgClosed K] (f g : E →+* K),
      f.comp j.toRingHom = g.comp j.toRingHom → f = g) : Subintegral j.toRingHom := by
  have support (q : Ideal D) [q.IsPrime] {d : D} (hd : j d = 0) : d ∈ q := by
    let K := AlgebraicClosure q.ResidueField
    let i := algebraMap q.ResidueField K
    obtain ⟨g,hg⟩ := hl K (i.comp (algebraMap D q.ResidueField))
    have h : g (j d) = i (algebraMap D q.ResidueField d) := DFunLike.congr_fun hg d
    rw [hd,map_zero] at h
    exact Ideal.algebraMap_residueField_eq_zero.mp (i.injective (h.symm.trans (map_zero i).symm))
  refine ⟨?_,?_,?_⟩
  · intro x
    have h : (j.toRingHom.comp (algebraMap A D)).IsIntegralElem x := by
      rw [show j.toRingHom.comp (algebraMap A D) = algebraMap A E from RingHom.ext j.commutes]
      exact Algebra.IsIntegral.isIntegral _
    exact RingHom.IsIntegralElem.of_comp h
  · intro d hd
    rw [←mem_nilradical,nilradical_eq_sInf]
    exact Ideal.mem_sInf.mpr fun q hq ↦ @support q hq d hd
  intro q hq x
  let C := j.range
  let r := j.rangeRestrict.toRingHom
  have hr : Surjective r := j.rangeRestrict_surjective
  have hc : (algebraMap C E).comp r = j.toRingHom := RingHom.ext fun _ ↦ rfl
  have hC : Algebra.IsIntegral A C := Algebra.IsIntegral.of_injective
    C.val Subtype.val_injective
  have hE : Algebra.IsIntegral C E :=
    ⟨fun y ↦ (Algebra.IsIntegral.isIntegral (R := A) y).tower_top⟩
  let Q := q.map r
  have : Q.IsPrime := Ideal.map_isPrime_of_surjective hr (I := q) fun d hd ↦
    support q (congrArg Subtype.val (show j.rangeRestrict d = 0 from hd))
  let R := Q.under A
  have : Q.LiesOver R := ⟨rfl⟩
  let := Localization.AtPrime.algebraOfLiesOver R Q
  have := hf R
  have : PerfectField Q.ResidueField := Algebra.IsAlgebraic.perfectField R.ResidueField
  have hi : Injective (algebraMap C E) := Subtype.val_injective
  have hs := Descent.scalar_of_geometric hi x (fun K _ _ f g h ↦ by
    apply DFunLike.congr_fun (hu K f g ?_)
    rw [←hc,←RingHom.comp_assoc,←RingHom.comp_assoc,h]) Q
  obtain ⟨s,a,hs,ha⟩ := hs
  obtain ⟨s,rfl⟩ := hr s
  obtain ⟨a,rfl⟩ := hr a
  refine ⟨s,a,fun ht ↦ hs (Ideal.mem_map_of_mem r ht),?_⟩
  unfold Q at ha
  rw [Ideal.map_map,hc] at ha
  exact ha

end ScottishTwenty.Ordinary
end
