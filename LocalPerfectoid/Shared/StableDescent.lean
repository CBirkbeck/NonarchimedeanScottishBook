import LocalPerfectoid.Shared.Descent

/-!
# Problem 2 in characteristic p, the positive direction

We allow any index type, any open ideal of numerators, and any ring of
integral elements. There is no assumption that the global ring is reduced
or uniform in the sheaf version.
-/

namespace LocalPerfectoid.ScottishBook

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid
open TauCeti.ValuationSpectrum

set_option maxHeartbeats 2000000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
  {p : ℕ} [Fact p.Prime] [CharP A p] {ι : Type} {Ap : Subring A}

/-- Perfectoidness descends along any rational cover in characteristic p
when the presheaf on the given presentation is a sheaf. -/
theorem problem2_sheafy
    (P : PairOfDefinition A) (hp : IsRingOfIntegralElements Ap)
    (hs : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Ap))
      (presentationLimitPresheaf P Ap))
    (T : ι → Finset A) (d : ι → A)
    (hT : ∀ i, IsOpen (Ideal.span (T i : Set A) : Set A))
    (hloc : ∀ i, ∃ h : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
      IsPerfectoidTateRing p (ratLoc P (T i) (d i) h))
    (hcov : spa Ap = ⋃ i, rationalSubset Ap (T i) (d i)) :
    IsPerfectoidTateRing p A := by
  have hb := hp.isPowerBounded_of_mem
  let U := fun i ↦ spaBasicOpen Ap (T i) (d i)
  have hU (i) : U i ∈ spaRationalOpens Ap := spaBasicOpen_mem_spaRationalOpens (hT i)
  have htop : ⨆ i, U i = ⊤ := by
    apply eq_top_iff.mpr
    intro x _
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hcov ▸ x.property : x.val ∈
      ⋃ i, rationalSubset Ap (T i) (d i))
    exact Opens.mem_iSup.mpr ⟨i, mem_spaBasicOpen.mpr hi⟩
  have hr (i) (V : Opens ↥(spa Ap)) (hV : V ∈ spaRationalOpens Ap) (hle : V ≤ U i) :
      PerfectRing (presentationLimit (P := P) Ap V) p := by
    obtain ⟨h, hperf⟩ := hloc i
    exact perfect_sections_below p P Ap hb _ _ (hT i) h hperf V hV hle
  have hcharts i := hr i _ (hU i) le_rfl
  refine isPerfectoidTateRing_iff_perfectRing.mpr ⟨?_, fun z ↦
    root_of_sheaf_of_perfect_sections P Ap hb p U htop hcharts
      (fun i j ↦ hr i _ (inf_mem_spaRationalOpens (hU i) (hU j)) inf_le_left) hs z⟩
  intro x y hxy
  have hO : Presheaf.IsSheaf (Opens.grothendieckTopology ↥(spa Ap))
      (presentationLimitPresheaf P Ap ⋙ TopCommRingCat.isCompleteSeparated.ι) :=
    Presheaf.isSheaf_comp_of_isSheaf _ _ _ hs
  have hS := (isSheaf_iff_isSheaf_of_type _ _).mp
    (Presheaf.isSheaf_comp_of_isSheaf _ _ (forget _root_.TopCommRingCat) hO)
  have hc := (Opens.coversTop_iff ↥(spa Ap) U).mpr htop
  have hglue := (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap P
    (fun i ↦ (le_top : U i ≤ ⊤))).mp
    (hS.isSheafFor _ (by
      change Sieve.ofArrows U (fun i ↦ homOfLE (le_top : U i ≤ ⊤)) ∈
        (Opens.grothendieckTopology ↥(spa Ap)) ⊤
      rw [Sieve.ofArrows_eq_ofObjects isTerminalTop]
      exact hc ⊤))
  let e := presentationLimitTopIso (P := P) Ap hb
  let r := fun i ↦ (presentationLimitMap (P := P) (le_top : U i ≤ ⊤)).hom.val
  let X := e.inv.hom.val x
  let Y := e.inv.hom.val y
  have he : X ^ p = Y ^ p := by
    let F : A →+* _ := e.inv.hom.val
    exact (map_pow F x p).symm.trans ((congrArg F hxy).trans (map_pow F y p))
  have hr' (i) : r i Y = r i X := by
    apply (hcharts i).bijective_frobenius.injective
    change r i Y ^ p = r i X ^ p
    rw [← map_pow, ← map_pow, he]
  have hXY : X = Y := (hglue (fun i ↦ r i X) (by
    intro i j
    simp only [r, presentationLimitMap_apply_presentationLimitMap_apply])).unique
      (fun _ ↦ rfl) hr'
  have E (a : A) : e.hom.hom.val (e.inv.hom.val a) = a := e.inv_hom_id_apply a
  exact (E x).symm.trans ((congrArg e.hom.hom.val hXY).trans (E y))

/-- The stably uniform form of Problem 2 has a positive answer in characteristic p. -/
theorem problem2_stably_uniform [IsStablyUniform A]
    (P : PairOfDefinition A) (hp : IsRingOfIntegralElements Ap)
    (hP : P.ringOfDefinition ≤ Ap)
    (T : ι → Finset A) (d : ι → A)
    (hT : ∀ i, IsOpen (Ideal.span (T i : Set A) : Set A))
    (hloc : ∀ i, ∃ h : P.HasDenominatorPower (T i) (d i) (Localization.Away (d i)),
      IsPerfectoidTateRing p (ratLoc P (T i) (d i) h))
    (hcov : spa Ap = ⋃ i, rationalSubset Ap (T i) (d i)) :
    IsPerfectoidTateRing p A :=
  problem2_sheafy P hp (isSheaf_presentationLimitPresheaf_of_isStablyUniform P
    hP hp.isPowerBounded_of_mem) T d hT hloc hcov

end LocalPerfectoid.ScottishBook
