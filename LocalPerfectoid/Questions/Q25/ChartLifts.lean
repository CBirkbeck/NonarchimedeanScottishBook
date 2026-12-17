module
public import LocalPerfectoid.Questions.Q25.ModelLocal

/-! # Local lifts through open embeddings on adic spectra -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Model

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open Topology TopologicalSpace UniformSpace CategoryTheory Filter
open ScottishTwentyOne.Tilde ScottishTwentyFive.Eventual.Local

variable {B C : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [CompleteSpace C] [T2Space C] [IsTateRing C]
    (R : Pair C) (S : Pair B)
    (hs : IsSheafyForEveryPresentation S.plus)
    (W : PairOfDefinition C) (hW : W.ringOfDefinition ≤ R.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (θ : C →+* B) (hθ : Continuous θ) (hθp : ∀ a ∈ R.plus, θ a ∈ S.plus)

local notation "F" => spaComapTopHom θ hθ hθp
local notation "V⁻" => Functor.obj (Opens.map F)

open scoped TauCeti.TopCommRingCat

include hW in
/-- Closed embedding over any rational open contained in the image. -/
theorem sectionMap_closed_on [IsStablyUniform C]
    {V : Opens (spa R.plus)} (hV : V ∈ spaRationalOpens R.plus)
    (hsur : ∀ x ∈ V, ∃ y, F y = x) :
    IsClosedEmbedding (sectionMap R S hs W Q hQ θ hθ hθp V) := by
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalOpens_iff_exists_spaBasicOpen.mp hV
  let V := spaBasicOpen R.plus T s
  let U := V⁻ V
  have hU := rational_preimage R S θ hθ hθp hV
  obtain ⟨D, _, _, _, _, _, L, g, hg, hD, he⟩ := rational_bounds R W hW hV
  obtain ⟨D', _, _, _, _, _, L', g', hg', -, he'⟩ := rational_bounds S Q hQ hU
  have := hD ‹IsStablyUniform C›
  let j := sectionMap R S hs W Q hQ θ hθ hθp V
  have hj := sectionMap_cont R S hs W Q hQ θ hθ hθp V
  have hj' := sectionMap_coeff R S hs W Q hQ θ hθ hθp V
  let O := g' ⁻¹' (L'.plus : Set D')
  have ho : IsOpen O := L'.isRingOfIntegralElements.isOpen.preimage hg'.continuous
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := C)
  refine closed_of_bounded j hj g hg _ (hπ.isUnit.map (coeff R W V))
    (hπ.map (show Continuous (g.comp (coeff R W V)) from hg.continuous.comp
      (coeff_cont R W V))).isTopologicallyNilpotent
    ((isUniform_iff.mp ‹IsUniform D›).subset
      (show (L.plus : Set D) ⊆ _ from fun _ ha ↦
        L.isRingOfIntegralElements.isPowerBounded_of_mem ha))
    (ho.mem_nhds (show 0 ∈ O by change g' 0 ∈ L'.plus; simp)) ?_
  intro z hz
  by_contra h
  have hcl : IsClosed (L.plus : Set D) :=
    L.plus.toAddSubgroup.isClosed_of_isOpen L.isRingOfIntegralElements.isOpen
  obtain ⟨hu, hd⟩ := fraction_dense R W T s hT
  obtain ⟨d, ⟨hd₁, hd₂⟩, n, a, ha⟩ := hd.inter_open_nonempty _
    ((ho.preimage hj).inter (hcl.isOpen_compl.preimage hg.continuous)) ⟨z, hz, h⟩
  have hb : IsUnit (coeff R W V (s ^ n)) := by rw [map_pow]; exact hu.pow n
  have hf : d * coeff R W V (s ^ n) = coeff R W V a := by rw [map_pow]; exact ha
  apply hd₂
  apply (he d a (s ^ n) hb hf).mpr
  intro x hx
  obtain ⟨y, rfl⟩ := hsur x hx
  have hb' : IsUnit (coeff S Q U (θ (s ^ n))) := by rw [← hj']; exact hb.map j
  have hf' : j d * coeff S Q U (θ (s ^ n)) = coeff S Q U (θ a) := by
    rw [← hj', ← hj', ← map_mul, hf]
  have hi := (he' (j d) (θ a) (θ (s ^ n)) hb' hf').mp hd₁ y hx
  rw [show (F y).val = ValuationSpectrum.comap θ y.val from spaComap_val θ hθ R.plus S.plus hθp y]
  rw [valuation_le_iff, comap_vle, ← valuation_le_iff]
  exact hi

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]

section Composition
variable (hr : IsSheafyForEveryPresentation R.plus) (P : PairOfDefinition A)
    (φ : A →+* C) (hc : Continuous φ) (hp : ∀ a ∈ powerBoundedSubring A, φ a ∈ R.plus)
    (ψ : A →+* B) (hd : Continuous ψ) (hq : ∀ a ∈ powerBoundedSubring A, ψ a ∈ S.plus)
    (he : θ.comp φ = ψ)
    {U : Opens (spa S.plus)} {V : Opens (spa R.plus)} {Z : Opens (Space A)}
    (hsur : ∀ x ∈ V, ∃ y : spa S.plus, spaComapTopHom θ hθ hθp y = x)
    (h : U ≤ (Opens.map (spaComapTopHom ψ hd hq)).obj Z)
      (hU : (Opens.map (spaComapTopHom θ hθ hθp)).obj V ≤ U)

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B]
    [IsUniformAddGroup C] [CompleteSpace C] [T2Space C] [CompleteSpace A] in
include he hsur hr hW hc hp in
theorem factor_on (z : Sections P Z) :
    (presentationLimitMap hU).hom.val (pull S hs Q hQ P ψ hd hq h z) ∈
      Set.range (sectionMap R S hs W Q hQ θ hθ hθp V) := by
  subst ψ
  have hV : V ≤ (Opens.map (spaComapTopHom φ hc hp)).obj Z := by
    intro x hx
    obtain ⟨y, rfl⟩ := hsur x hx
    have hy := h (hU hx)
    rw [map_spaComapTopHom_comp_obj φ hc hp hθ hθp] at hy
    exact hy
  refine ⟨pull R hr W hW P φ hc hp hV z, ?_⟩
  let l := presentationLimitComap (P := P) (P' := W) φ hc hp
    R.isRingOfIntegralElements.isPowerBounded_of_mem (hr.isSheaf W hW)
  let m := presentationLimitComap (P := W) (P' := Q) θ hθ hθp
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ)
  let n := presentationLimitComap (P := P) (P' := Q) (θ.comp φ) hd hq
    S.isRingOfIntegralElements.isPowerBounded_of_mem (hs.isSheaf Q hQ)
  have hn : (l Z ≫ presentationLimitMap hV) ≫ m V =
      (n Z ≫ presentationLimitMap h) ≫ presentationLimitMap hU := by
    unfold l m n
    rw [Category.assoc, presentationLimitMap_comp_presentationLimitComap,
      presentationLimitComap_comp (P := P) (P' := W) φ hc hp
        R.isRingOfIntegralElements.isPowerBounded_of_mem (hr.isSheaf W hW) Z θ hθ hθp]
    simp only [Category.assoc, presentationLimitMap_comp]
  exact congrArg (fun f ↦ f.hom.val z) hn

end Composition

variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] in
include hs hQ in
theorem glue_on {I : Type} {V : Opens (spa S.plus)} (U : I → Opens (spa S.plus))
    (hu : ∀ i, U i ≤ V) (hc : ∀ x ∈ V, ∃ i, x ∈ U i)
    (s : ∀ i, LocalSections S Q (U i))
    (h : ∀ i j, (presentationLimitMap (P := Q) (inf_le_left : U i ⊓ U j ≤ U i)).hom.val (s i) =
      (presentationLimitMap (P := Q) (inf_le_right : U i ⊓ U j ≤ U j)).hom.val (s j)) :
    ∃! b : LocalSections S Q V, ∀ i, (presentationLimitMap (P := Q) (hu i)).hom.val b = s i := by
  have ht := Presheaf.isSheaf_comp_of_isSheaf (Opens.grothendieckTopology _)
    (presentationLimitPresheaf Q S.plus) (TopCommRingCat.isCompleteSeparated.ι ⋙
      forget _root_.TopCommRingCat) (hs.isSheaf Q hQ)
  have h₀ := (isSheaf_iff_isSheaf_of_type _ _).mp ht
  have h₁ : (Presieve.ofArrows U fun i ↦ homOfLE (hu i)).IsSheafFor
      (presentationLimitPresheaf Q S.plus ⋙ TopCommRingCat.isCompleteSeparated.ι ⋙
        forget _root_.TopCommRingCat) := by
    apply h₀.isSheafFor
    intro x hx
    obtain ⟨i, hi⟩ := hc x hx
    exact ⟨U i, homOfLE (hu i), Sieve.ofArrows_mk _ _ i, hi⟩
  exact (isSheafFor_ofArrows_iff_existsUnique_presentationLimitMap Q _).mp h₁ s h

include hW in
/-- Closed embeddings on pairwise intersections allow local lifts of a scalar
to glue into a single lift on any open contained in the image. -/
theorem scalar_glue_on [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    {Z : Opens (spa R.plus)} (hsur : ∀ x ∈ Z, ∃ y, F y = x) (b : B)
    (hl : ∀ x ∈ Z, ∃ V ∈ spaRationalOpens R.plus,
      x ∈ V ∧ V ≤ Z ∧ coeff S Q (V⁻ V) b ∈ Set.range (sectionMap R S hs W Q hQ θ hθ hθp V)) :
    coeff S Q (V⁻ Z) b ∈ Set.range (sectionMap R S hs W Q hQ θ hθ hθp Z) := by
  choose V hV hx hv s h using fun x : Z ↦ hl x.val x.property
  have hh (i j : Z) :
      (presentationLimitMap (P := W) (inf_le_left : V i ⊓ V j ≤ V i)).hom.val (s i) =
      (presentationLimitMap (P := W) (inf_le_right : V i ⊓ V j ≤ V j)).hom.val (s j) := by
    apply (sectionMap_closed_on R S hs W hW Q hQ θ hθ hθp
      (inf_mem_spaRationalOpens (hV i) (hV j))
      (fun x hz ↦ hsur x (hv i hz.1))).injective
    have hi : V⁻ (V i ⊓ V j) ≤ V⁻ (V i) := fun _ hu ↦ hu.1
    have hj : V⁻ (V i ⊓ V j) ≤ V⁻ (V j) := fun _ hu ↦ hu.2
    rw [restrict_sectionMap R S hs W Q hQ θ hθ hθp inf_le_left (s i) hi,
      restrict_sectionMap R S hs W Q hQ θ hθ hθp inf_le_right (s j) hj, h, h,
      restrict_coeff, restrict_coeff]
  obtain ⟨c, hc, -⟩ := glue_on R hr W hW V hv (fun x hz ↦ ⟨⟨x, hz⟩, hx _⟩) s hh
  refine ⟨c, ?_⟩
  let U := fun i ↦ V⁻ (V i)
  have hu (i : Z) : U i ≤ V⁻ Z := fun _ h ↦ hv i h
  obtain ⟨_, _, huniq⟩ := glue_on S hs Q hQ U hu
    (fun y hy ↦ ⟨⟨F y, hy⟩, hx _⟩) (fun i ↦ coeff S Q (U i) b)
    (by intro i j; rw [restrict_coeff, restrict_coeff])
  refine (huniq _ ?_).trans (huniq _ (fun i ↦ restrict_coeff S Q (hu i) b)).symm
  intro i
  rw [← restrict_sectionMap R S hs W Q hQ θ hθ hθp (hv i) c (hu i), hc, h]

variable (P : ℕ → PairOfDefinition A) (v : ℕ → A →+* B) (hc : ∀ n, Continuous (v n))
    (hp : ∀ n a, a ∈ powerBoundedSubring A → v n a ∈ S.plus)

omit [CompleteSpace A] in
include hW in
theorem lift_scalar_on [IsStablyUniform C] (hr : IsSheafyForEveryPresentation R.plus)
    (u : ℕ → A →+* C) (huc : ∀ n, Continuous (u n))
    (hup : ∀ n a, a ∈ powerBoundedSubring A → u n a ∈ R.plus)
    (he : ∀ n, θ.comp (u n) = v n) (hi : IsInducing F)
    (hl : LocallyApproximable S hs Q hQ P v hc hp) {Z : Opens (spa R.plus)}
    (hsur : ∀ x ∈ Z, ∃ y, F y = x) (b : B) :
    coeff S Q (V⁻ Z) b ∈ Set.range (sectionMap R S hs W Q hQ θ hθ hθp Z) := by
  apply scalar_glue_on R S hs W hW Q hQ θ hθ hθp hr hsur b
  intro x hx
  obtain ⟨y, rfl⟩ := hsur x hx
  obtain ⟨U, hy, hd⟩ := hl y b
  obtain ⟨V', hV', hU⟩ := Filter.mem_comap.mp
    (show (U : Set _) ∈ Filter.comap F (𝓝 (F y)) from hi.nhds_eq_comap y ▸ U.isOpen.mem_nhds hy)
  obtain ⟨O, hO, hO', hyO⟩ := mem_nhds_iff.mp hV'
  obtain ⟨q, hq, hyq, hq'⟩ := exists_presentation_mem_spaBasicOpen_le W
    (show F y ∈ (⟨O, hO'⟩ : Opens (spa R.plus)) ⊓ Z from ⟨hyO, hx⟩)
  let V := spaBasicOpen R.plus q.num q.den
  have hV : V ∈ spaRationalOpens R.plus := spaBasicOpen_mem_spaRationalOpens hq
  have h : V⁻ V ≤ U := fun _ hz ↦ hU (hO (hq' hz).1)
  have hz : V ≤ Z := fun _ ht ↦ (hq' ht).2
  have hsur' : ∀ x ∈ V, ∃ y, F y = x := fun x ht ↦ hsur x (hz ht)
  refine ⟨V, hV, hyq, hz, ?_⟩
  rw [← restrict_coeff S Q h b]
  apply closure_minimal _
    ((sectionMap_closed_on R S hs W hW Q hQ θ hθ hθp hV hsur').isClosed_range.preimage
      (presentationLimitMap (P := Q) h).hom.property) hd
  rintro _ ⟨n, Z', hn, z, rfl⟩
  exact factor_on R S hs W hW Q hQ θ hθ hθp hr (P n) (u n) (huc n) (hup n)
    (v n) (hc n) (hp n) (he n) hsur' hn h z

end ScottishTwentyFive.Eventual.Model
end
