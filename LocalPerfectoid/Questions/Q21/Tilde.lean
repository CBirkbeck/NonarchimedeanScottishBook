module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.DirectLimit
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph
public import TauCeti.RingTheory.Huber.Subring
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.RationalSubset.DenseRange

/-! # Adic spectra of dense unions of Tate rings

For a directed tower of Tate rings embedded in a common Tate ring, with
dense union, full plus rings and the induced topologies, restriction gives
a homeomorphism with the inverse limit of the spectra. Every rational
subset descends to one stage. We use the subring union with its inherited
topology and the comparison for its separated completion.
-/

@[expose] public section
noncomputable section

namespace ScottishTwentyOne.Tilde

open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Topology UniformSpace

variable {R A : Type} [CommRing R] [CommRing A] [TopologicalSpace R] [TopologicalSpace A]
    [IsTopologicalRing R] [IsTopologicalRing A] [IsTateRing R] [IsTateRing A]

abbrev Space (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [IsTateRing R] :=
  ↥(spa (powerBoundedSubring R))

theorem plus {φ : A →+* R} (hc : Continuous φ) :
    ∀ a ∈ powerBoundedSubring A, φ a ∈ powerBoundedSubring R := by
  intro a ha
  exact mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp ha).map_of_isTateRing hc.continuousAt)

def pull (φ : A →+* R) (hc : Continuous φ) : Space R → Space A :=
  spaComap φ hc _ _ (plus hc)

/-- A dense topological embedding reflecting the plus ring gives a
homeomorphism of spectra. -/
theorem dense_surj {φ : A →+* R} (hi : IsEmbedding φ) (hd : DenseRange φ)
    (hp : ∀ a, IsPowerBounded (φ a) ↔ IsPowerBounded a) :
    Function.Surjective (pull φ hi.continuous) := by
  let := IsTopologicalAddGroup.rightUniformSpace A
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  let := IsTopologicalAddGroup.rightUniformSpace R
  have : IsUniformAddGroup R := isUniformAddGroup_of_addCommGroup
  have hu := AddMonoidHom.isUniformInducing_of_isInducing hi.isInducing
  have hc : UniformContinuous (Completion.coeRingHom : A →+* Completion A) :=
    Completion.uniformContinuous_coe A
  let ψ := IsDenseInducing.extendRingHom hu hd hc
  have hψ : Continuous ψ := IsDenseInducing.continuous_extendRingHom hu hd hc
  have he : ψ.comp φ = Completion.coeRingHom :=
    RingHom.ext (IsDenseInducing.extendRingHom_eq hu hd hc)
  have hplus : ∀ a ∈ powerBoundedSubring R, ψ a ∈ completionPlus (powerBoundedSubring A) := by
    intro a ha
    rw [completionPlus_def]
    change ψ a ∈ closure
      (((powerBoundedSubring A).map Completion.coeRingHom : Subring (Completion A)) :
      Set (Completion A))
    apply mem_closure_iff.mpr
    intro U hU hu
    obtain ⟨_, ⟨hx, hx'⟩, b, rfl⟩ := (show Dense (Set.range φ) from hd).inter_open_nonempty _
      ((hU.preimage hψ).inter (isOpen_powerBoundedSubring R)) ⟨a, hu, ha⟩
    exact ⟨ψ (φ b), hx, b, mem_powerBoundedSubring.mpr ((hp b).mp (mem_powerBoundedSubring.mp hx')),
      (DFunLike.congr_fun he b).symm⟩
  intro x
  obtain ⟨v, rfl⟩ := (spaCompletionHomeomorph (powerBoundedSubring A)).surjective x
  refine ⟨spaComap ψ hψ _ _ hplus v, Subtype.ext ?_⟩
  rw [pull, spaCompletionHomeomorph_apply, spaComap_val, spaComap_val, spaComap_val,
    ValuationSpectrum.comap_comap, he]

variable {I : Type} [Preorder I] {D : I → Type} [∀ i, CommRing (D i)]
    [∀ i, TopologicalSpace (D i)] [∀ i, IsTopologicalRing (D i)] [∀ i, IsTateRing (D i)]
    (t : ∀ i j, i ≤ j → D i →+* D j) (ht : ∀ i j h, Continuous (t i j h))

/-- Inverse limit, as the subspace of the product of the spectra. -/
abbrev Compatible :=
  {w : ∀ i, Space (D i) | ∀ i j (h : i ≤ j), pull (t i j h) (ht i j h) (w j) = w i}

variable (ι : ∀ i, D i →+* R) (hi : ∀ i, IsEmbedding (ι i))

/-- Every rational open descends to a finite stage. -/
def Descends : Prop :=
  ∀ U ∈ spaRationalFamily (powerBoundedSubring R),
    ∃ i, ∃ V ∈ spaRationalFamily (powerBoundedSubring (D i)), pull (ι i) (hi i).continuous ⁻¹' V = U

theorem comparison [Nonempty I] [IsDirectedOrder I]
    (hcomp : ∀ i j (h : i ≤ j), (ι j).comp (t i j h) = ι i)
    (hp : ∀ i a, IsPowerBounded (ι i a) ↔ IsPowerBounded a)
    (hd : Dense (⋃ i, Set.range (ι i))) :
    (∃ e : Space R ≃ₜ Compatible t ht, ∀ x i, (e x).val i = pull (ι i) (hi i).continuous x) ∧
      Descends ι hi := by
  have hmono : Monotone (fun i ↦ (ι i).range) := by
    rintro i j h _ ⟨a, rfl⟩
    exact ⟨t i j h a, DFunLike.congr_fun (hcomp i j h) a⟩
  let L := ⨆ i, (ι i).range
  have hL : (L : Set R) = ⋃ i, Set.range (ι i) := Subring.coe_iSup_of_directed hmono.directed_le
  have hdL : DenseRange L.subtype := by
    change Dense (Set.range L.subtype)
    rw [show Set.range L.subtype = (L : Set R) by exact Subtype.range_coe, hL]
    exact hd
  have hm (i) (a : D i) : ι i a ∈ L := le_iSup (fun j ↦ (ι j).range) i (Set.mem_range_self a)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := D i₀)
  have hpπ := hπ.map (hi i₀).continuous
  let u := Units.map (ι i₀).toMonoidHom hπ.isUnit.unit
  have : IsTateRing L := L.isTateRing_of_isPseudoUniformizer u hpπ (hm i₀ _) (hm i₀ _)
  have hcL : Continuous L.subtype := continuous_subtypeVal
  have hdense := dense_surj (φ := L.subtype) IsEmbedding.subtypeVal hdL
    (fun _ ↦ L.isPowerBounded_coe_iff hpπ (hm i₀ _))
  let H : Space R ≃ₜ Space L :=
    (isInducing_spaComap_of_denseRange hcL hdL _ _ (plus hcL)).isEmbedding.toHomeomorphOfSurjective
      hdense
  let φ := fun i ↦ (ι i).codRestrict L (hm i)
  have hφ (i) : Continuous (φ i) := (hi i).continuous.subtype_mk _
  have hφt : ∀ i j (h : i ≤ j) a, φ j (t i j h a) = φ i a :=
    fun i j h a ↦ Subtype.ext (DFunLike.congr_fun (hcomp i j h) a)
  have cover : ∀ x : L, ∃ i a, φ i a = x := by
    intro x
    have hx : (x : R) ∈ (L : Set R) := x.property
    rw [hL] at hx
    obtain ⟨i, a, ha⟩ := Set.mem_iUnion.mp hx
    exact ⟨i, a, Subtype.ext ha⟩
  have inj (i) : Function.Injective (φ i) :=
    fun _ _ h ↦ (hi i).injective (congrArg Subtype.val h)
  have : DirectedSystem D (fun i j h ↦ t i j h) := {
    map_self := by intro i a; exact inj i (hφt i i _ a)
    map_map := by
      intro k j i hij hjk x
      apply inj k
      rw [hφt, hφt, hφt] }
  have ker : ∀ i (a b : D i), φ i a = φ i b → ∃ j, ∃ h : i ≤ j, t i j h a = t i j h b :=
    fun i _ _ he ↦ ⟨i, le_rfl, congrArg _ (inj i he)⟩
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := L)
  have hP : ∀ a ∈ P.idealOfDefinition,
      ∃ i, ∃ y : D i, IsTopologicallyNilpotent y ∧ φ i y = a := by
    intro a ha
    obtain ⟨i, y, hy⟩ := cover a
    refine ⟨i, y, ?_, hy⟩
    have hn := (P.isTopologicallyNilpotent_of_mem_idealOfDefinition ha).map hcL
    rw [← hy] at hn
    apply (hi i).isInducing.tendsto_nhds_iff.mpr
    simp only [Function.comp_def, map_pow, map_zero]
    exact hn
  have hlplus : ∀ x ∈ powerBoundedSubring L, ∃ i, ∃ a ∈ powerBoundedSubring (D i), φ i a = x := by
    intro x hx
    obtain ⟨i, a, rfl⟩ := cover x
    exact ⟨i, a, mem_powerBoundedSubring.mpr ((hp i a).mp (mem_powerBoundedSubring.mp
      (plus hcL _ hx))), rfl⟩
  let E := spaDirectLimitHomeomorph (fun i ↦ powerBoundedSubring (D i)) (powerBoundedSubring L)
    hφ (fun i ↦ plus (hφ i)) hφt cover ht (fun i j h ↦ plus (ht i j h)) ker P hP hlplus
  have hcomm (i) (x : Space R) :
      pull (φ i) (hφ i) (pull L.subtype hcL x) = pull (ι i) (hi i).continuous x := by
    apply Subtype.ext
    rw [pull, pull, pull, spaComap_val, spaComap_val, spaComap_val, ValuationSpectrum.comap_comap]
    rfl
  refine ⟨⟨H.trans E, fun x i ↦ ?_⟩, ?_⟩
  · have ex : H x = pull L.subtype hcL x :=
      Topology.IsEmbedding.toHomeomorphOfSurjective_apply _ _ x
    have ex' : (E (H x)).val i = pull (φ i) (hφ i) (H x) :=
      spaDirectLimitHomeomorph_apply_coe (fun i ↦ powerBoundedSubring (D i)) (powerBoundedSubring L)
        hφ (fun i ↦ plus (hφ i)) hφt cover ht (fun i j h ↦ plus (ht i j h)) ker P hP hlplus (H x) i
    exact ex'.trans ((congrArg _ ex).trans (hcomm i x))
  intro U hU
  obtain ⟨W, hW, rfl⟩ := exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange
    hcL hdL _ _ (plus hcL) hU
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hW
  obtain ⟨i, T', s', hT', he⟩ := exists_spaComap_preimage_rationalSubset hφt cover ker
    (fun i ↦ powerBoundedSubring (D i)) (powerBoundedSubring L) hφ (fun i ↦ plus (hφ i)) T s
  rw [he, ← Set.preimage_comp]
  have hTop := hT' (IsTateRing.eq_top_of_isOpen hT)
  exact ⟨i, _, mem_spaRationalFamily_iff.mpr ⟨T', s',
    (IsTateRing.isOpen_iff_eq_top _).mpr hTop, rfl⟩, congrArg (fun f ↦ f ⁻¹' _) (funext
    (hcomm i)).symm⟩

end ScottishTwentyOne.Tilde
end
