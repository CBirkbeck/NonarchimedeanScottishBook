import LocalPerfectoid.Shared.Solution
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.GlobalSections
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.IsSheafFor
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.Perfect
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
import TauCeti.RingTheory.Perfect.Basic

/-!
# A missing global root obstructs sheafiness

In prime characteristic the local roots on a perfectoid chart are unique,
even on all its rational subopens. Thus the sheaf condition would force
each element of the original complete ring to have a p-th root.
-/


namespace LocalPerfectoid

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid
open TauCeti.ValuationSpectrum

set_option maxHeartbeats 2000000

section Gluing

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

omit [IsTateRing A] in
/-- The sheaf condition glues the unique roots on the charts. -/
theorem root_of_sheaf_of_perfect_sections (P : PairOfDefinition A)
    (Aplus : Subring A) (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (p : ℕ) {ι : Type} (U : ι → Opens ↥(spa Aplus)) (hcov : ⨆ i, U i = ⊤)
    (hU : ∀ i, PerfectRing (presentationLimit (P := P) Aplus (U i)) p)
    (hij : ∀ i j, PerfectRing (presentationLimit (P := P) Aplus (U i ⊓ U j)) p)
    (h : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus)) (z : A) : ∃ y : A, y ^ p = z := by
  have hO : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Aplus))
      (presentationLimitPresheaf P Aplus ⋙ TopCommRingCat.isCompleteSeparated.ι) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ h
  have hS := (isSheaf_iff_isSheaf_of_type _ _).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _root_.TopCommRingCat) hO)
  have hc := (Opens.coversTop_iff ↥(spa Aplus) U).mpr hcov
  have hglue := (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap P
    (fun i ↦ (le_top : U i ≤ ⊤))).mp
    (hS.isSheafFor _ (by
      change Sieve.ofArrows U (fun i ↦ homOfLE (le_top : U i ≤ ⊤)) ∈
        (Opens.grothendieckTopology ↥(spa Aplus)) ⊤
      rw [Sieve.ofArrows_eq_ofObjects isTerminalTop]
      exact hc ⊤))
  let e := presentationLimitTopIso (P := P) Aplus hAplus
  let Z := e.inv.hom.val z
  let Z' := fun i ↦ (presentationLimitMap (P := P) (le_top : U i ≤ ⊤)).hom.val Z
  have hcomp : ∀ i j, (presentationLimitMap (P := P) (inf_le_left : U i ⊓ U j ≤ U i)).hom.val
      (Z' i) = (presentationLimitMap (P := P) (inf_le_right : U i ⊓ U j ≤ U j)).hom.val
      (Z' j) := by
    intro i j
    simp only [Z', presentationLimitMap_apply_presentationLimitMap_apply]
  have hr (i : ι) : ∃ y : presentationLimit (P := P) Aplus (U i), y ^ p = Z' i :=
    (hU i).bijective_frobenius.surjective (Z' i)
  choose r hr using hr
  obtain ⟨y, hy, _⟩ := hglue r (by
    intro i j
    apply (hij i j).bijective_frobenius.injective
    change ((presentationLimitMap (P := P) (inf_le_left : U i ⊓ U j ≤ U i)).hom.val (r i)) ^ p =
      ((presentationLimitMap (P := P) (inf_le_right : U i ⊓ U j ≤ U j)).hom.val (r j)) ^ p
    rw [← map_pow, ← map_pow, hr, hr, hcomp])
  have hyZ : y ^ p = Z := (hglue Z' hcomp).unique (fun i ↦ by rw [map_pow, hy, hr])
    (fun _ ↦ rfl)
  exact ⟨e.hom.hom.val y, ((map_pow e.hom.hom.val y p).symm.trans
    (congrArg e.hom.hom.val hyZ)).trans (e.inv_hom_id_apply z)⟩

end Gluing

section Descent

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] in
/-- Every rational subopen of a perfectoid rational chart of characteristic p
has a perfect ring of sections. The empty chart is allowed. -/
theorem perfect_sections_below (p : ℕ) [Fact p.Prime] [CharP A p]
    (P : PairOfDefinition A) (Aplus : Subring A)
    (hAplus : ∀ ⦃a⦄, a ∈ Aplus → IsPowerBounded a)
    (T : Finset A) (s : A) (hT : IsOpen (Ideal.span (T : Set A) : Set A))
    (hden : P.HasDenominatorPower T s (Localization.Away s))
    (hperf : IsPerfectoidTateRing p (ratLoc P T s hden))
    (V : Opens ↥(spa Aplus)) (hV : V ∈ spaRationalOpens Aplus)
    (hle : V ≤ spaBasicOpen Aplus T s) : PerfectRing (presentationLimit (P := P) Aplus V) p := by
  let S := Localization.Away s
  let _ := P.locUniformSpace T s S hden
  have _ := P.isUniformAddGroup_locUniformSpace T s S hden
  have _ := P.isTopologicalRing_locUniformSpace T s S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T s S hden
  have hp0 : (p : UniformSpace.Completion S) = 0 := by
    simpa only [map_natCast, map_zero] using
      congrArg (P.toCompletionLoc T s S hden) (CharP.cast_eq_zero A p)
  have : PerfectRing (UniformSpace.Completion S) p := by
    rcases subsingleton_or_nontrivial (UniformSpace.Completion S) with _ | _
    · exact ⟨Function.bijective_of_subsingleton _⟩
    have : CharP (UniformSpace.Completion S) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp0
    exact (isPerfectoidTateRing_iff_perfectRing (p := p)).mp hperf
  have := perfectRing_presentationLimit_of_mem_spaRationalOpens
    (P.completionLocalization T s S hden) hp0
    (P.isPowerBounded_of_mem_completedPlusSubring Aplus hAplus T s S hden)
    (locOpensComap_mem_spaRationalOpens P Aplus T s S hden hV)
  let e := presentationLimitLocIso P Aplus T s S hden hAplus hT V hV hle
  exact (RingEquiv.ofBijective e.hom.hom.val
    (bijective_presentationLimitLocIso_hom P Aplus T s S hden hAplus hT hV hle)).symm.toMulEquiv.perfectRing p

/-- A missing global root rules out the sheaf property for the actual
structure presheaf on Spa(A,A°), and also stable uniformity. -/
theorem not_sheaf_and_not_stably_uniform (p : ℕ) (hp : p.Prime) [CharP A p]
    (P : PairOfDefinition A) (hz : ∃ z : A, ¬ ∃ y : A, y ^ p = z)
    (T : Fin 8 → Finset A) (d : Fin 8 → A)
    (hT : ∀ i, Ideal.span (T i : Set A) = ⊤)
    (hloc : ∀ (P : PairOfDefinition A) (i : Fin 8),
      ∃ h : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
        IsPerfectoidTateRing p (ratLoc P (T i) (d i) h))
    (hcov : spa (powerBoundedSubring A) =
      ⋃ i, rationalSubset (powerBoundedSubring A) (T i) (d i)) :
    (¬ Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa (powerBoundedSubring A)))
      (presentationLimitPresheaf P (powerBoundedSubring A))) ∧ ¬ IsStablyUniform A := by
  let : Fact p.Prime := ⟨hp⟩
  let Ap := powerBoundedSubring A
  have hb : ∀ ⦃a⦄, a ∈ Ap → IsPowerBounded a := fun _ ha ↦ mem_powerBoundedSubring.mp ha
  let U := fun i ↦ spaBasicOpen Ap (T i) (d i)
  have ho (i) : IsOpen (Ideal.span (T i : Set A) : Set A) := by simp [hT]
  have hU (i) : U i ∈ spaRationalOpens Ap := spaBasicOpen_mem_spaRationalOpens (ho i)
  have htop : ⨆ i, U i = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ x.property : x.val ∈
      ⋃ i, rationalSubset (powerBoundedSubring A) (T i) (d i))
    exact Opens.mem_iSup.mpr ⟨i, mem_spaBasicOpen.mpr hi⟩
  have hr (i) (V : Opens ↥(spa Ap)) (hV : V ∈ spaRationalOpens Ap) (hle : V ≤ U i) :
      PerfectRing (presentationLimit (P := P) Ap V) p := by
    obtain ⟨h, hperf⟩ := hloc P i
    exact perfect_sections_below p P Ap hb _ _ (ho i) h hperf V hV hle
  suffices hn : ¬ Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Ap))
      (presentationLimitPresheaf P Ap) from
    ⟨hn, fun h ↦ hn (isSheaf_presentationLimitPresheaf_of_isStablyUniform P
      P.le_powerBoundedSubring hb)⟩
  intro hs
  obtain ⟨z, hz⟩ := hz
  exact hz (root_of_sheaf_of_perfect_sections P Ap hb p U htop (fun i ↦ hr i _ (hU i) le_rfl)
    (fun i j ↦ hr i _ (inf_mem_spaRationalOpens (hU i) (hU j)) inf_le_left) hs z)

end Descent
end LocalPerfectoid
