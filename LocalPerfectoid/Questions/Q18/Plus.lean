module
public import LocalPerfectoid.Questions.Q18.UniformTower
public import LocalPerfectoid.Questions.Q18.Huber
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.DirectLimit
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.Homeomorph

/-! # The inverse limit for an arbitrary choice of compatible plus rings -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Analytic
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum UniformSpace Topology

variable {A : ℕ → Type} [∀ i, CommRing (A i)] [∀ i, UniformSpace (A i)]
    [∀ i, IsTopologicalRing (A i)] [∀ i, IsTateRing (A i)]
    (σ : ∀ i j : ℕ, i ≤ j → A i →+* A j)
    [DirectedSystem A (σ · · ·)] (hi : ∀ i j h, IsEmbedding (σ i j h))
    {π : A 0} (hπ : IsPseudoUniformizer π)
    (S : ∀ i, Pair (A i))
    (hs : ∀ i j (h : i ≤ j), ∀ x ∈ (S i).plus, σ i j h x ∈ (S j).plus)

def plusRing : Subring (Col σ hi hπ) :=
  ⨆ i, (S i).plus.map (level σ hi hπ i)

theorem plus_mem (i : ℕ) (a : A i) (ha : a ∈ (S i).plus) :
    level σ hi hπ i a ∈ plusRing σ hi hπ S :=
  le_iSup (fun j ↦ (S j).plus.map (level σ hi hπ j)) i (Subring.mem_map.mpr ⟨a, ha, rfl⟩)

include hs in
theorem plus_repr (x : Col σ hi hπ) (hx : x ∈ plusRing σ hi hπ S) :
    ∃ i, ∃ a ∈ (S i).plus, level σ hi hπ i a = x := by
  have h : Monotone fun i ↦ (S i).plus.map (level σ hi hπ i) := by
    rintro i j hij _ ⟨a, ha, rfl⟩
    exact ⟨σ i j hij a, hs i j hij a ha, compat σ hi hπ i j hij a⟩
  rw [plusRing, Subring.mem_iSup_of_directed h.directed_le] at hx
  exact hx

theorem continuous_level (i : ℕ) : Continuous (level σ hi hπ i) := by
  have e : spectralLevel σ hi hπ i ∘ toSpectralTop (A i) = level σ hi hπ i :=
    funext (spectralLevel_apply σ hi hπ i)
  rw [← e]
  exact (spectral_embedding σ hi hπ i).continuous.comp SpectralTop.continuous_toSpectralTop

theorem nilpotent_level (i : ℕ) {a : A i} (ha : IsTopologicallyNilpotent (level σ hi hπ i a)) :
    IsTopologicallyNilpotent a := by
  apply SpectralTop.isTopologicallyNilpotent_toSpectralTop_iff.mp
  apply (spectral_embedding σ hi hπ i).tendsto_nhds_iff.mpr
  simp only [Function.comp_def, map_pow, map_zero, spectralLevel_apply]
  exact ha

/-- The union of the plus rings is open even when they are smaller than
the power-bounded subrings, since it contains π times the full lattice. -/
theorem plus_open : IsOpen (plusRing σ hi hπ S : Set (Col σ hi hπ)) := by
  apply (plusRing σ hi hπ S).toAddSubgroup.isOpen_of_mem_nhds (g := 0)
  apply (basis σ hi hπ).mem_iff.mpr
  refine ⟨1, trivial, ?_⟩
  intro a ha
  obtain ⟨b, hb⟩ := mem_awayNhd.mp ha
  change (unit σ hi hπ : Col σ hi hπ) ^ 1 * b.val = a at hb
  obtain ⟨i, c, hc, he⟩ := (lattice_iff σ hi hπ _).mp b.property
  rw [pow_one, ← he] at hb
  have hm := hπ.map (hi 0 i (Nat.zero_le _)).continuous
  have hu := (mem_powerBoundedSubring.mp hc).isTopologicallyNilpotent_mul
    hm.isTopologicallyNilpotent
  have H := plus_mem σ hi hπ S i _
    ((S i).isRingOfIntegralElements.mem_of_isTopologicallyNilpotent hu)
  rw [map_mul, compat, mul_comm] at H
  rw [← hb]
  exact H

include hs in
theorem plus_integral : IsRingOfIntegralElements (plusRing σ hi hπ S) where
  isOpen := plus_open σ hi hπ S
  isIntegrallyClosedIn := by
    have : ∀ i, IsIntegrallyClosedIn (S i).plus (A i) :=
      fun i ↦ (S i).isRingOfIntegralElements.isIntegrallyClosedIn
    exact TauCeti.DirectLimit.isIntegrallyClosedIn (compat σ hi hπ) (repr σ hi hπ)
      (fun i _ _ he ↦ ⟨i, le_rfl, congrArg _ (injective σ hi hπ i he)⟩)
      (fun i ↦ (S i).plus) hs (plus_mem σ hi hπ S) (plus_repr σ hi hπ S hs)
  le_powerBoundedSubring x hx := by
    obtain ⟨i, a, ha, rfl⟩ := plus_repr σ hi hπ S hs x hx
    exact ScottishTwentyOne.Tilde.plus (continuous_level σ hi hπ i) _
      ((S i).isRingOfIntegralElements.le_powerBoundedSubring ha)

def colPair := Pair.mk _ (plus_integral σ hi hπ S hs)

def limitPair : Pair (Limit σ hi hπ) := (colPair σ hi hπ S hs).completion

theorem limitPair_plus :
    (limitPair σ hi hπ S hs).plus = completionPlus (plusRing σ hi hπ S) :=
  Pair.completion_plus _

def stageHom (i : ℕ) : (S i).Hom (limitPair σ hi hπ S hs) where
  toRingHom := inclusion σ hi hπ i
  continuous_toRingHom := Completion.continuous_coeRingHom.comp (continuous_level σ hi hπ i)
  map_mem_plus a ha := by
    rw [limitPair_plus]
    exact map_mem_completionPlus (plus_mem σ hi hπ S i a ha)

abbrev SpaceLimit :=
  {w : ∀ i, spa (S i).plus | ∀ i j (h : i ≤ j),
    spaComap (σ i j h) (hi i j h).continuous _ _ (hs i j h) (w j) = w i}

/-- Arbitrary compatible plus rings, including integral closures of a
chosen base plus ring. The homeomorphism identifies rational opens
with pullbacks of finite-level rational opens. -/
theorem plus_comparison :
    (∃ e : spa (limitPair σ hi hπ S hs).plus ≃ₜ SpaceLimit σ hi S hs,
       ∀ x i, (e x).val i = (stageHom σ hi hπ S hs i).spaComap x) ∧
    (∀ U ∈ spaRationalFamily (limitPair σ hi hπ S hs).plus, ∃ i,
      ∃ V ∈ spaRationalFamily (S i).plus, (stageHom σ hi hπ S hs i).spaComap ⁻¹' V = U) := by
  let φ := level σ hi hπ
  let L := Col σ hi hπ
  let R := plusRing σ hi hπ S
  let f := (Completion.coeRingHom : L →+* Completion L)
  have hf : Continuous f := Completion.continuous_coeRingHom
  have hd : DenseRange f := Completion.denseRange_coe
  have hplus : ∀ a ∈ R, f a ∈ (limitPair σ hi hπ S hs).plus := by
    rw [limitPair_plus]
    exact fun a ha ↦ map_mem_completionPlus ha
  have hc (i : ℕ) : Continuous (φ i) := (continuous_level σ hi hπ i)
  have hk (i : ℕ) (a b : A i) (he : φ i a = φ i b) :
      ∃ j, ∃ h : i ≤ j, σ i j h a = σ i j h b :=
    ⟨i, le_rfl, congrArg _ (injective σ hi hπ i he)⟩
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := L)
  have hP : ∀ a ∈ P.idealOfDefinition,
      ∃ i, ∃ y : A i, IsTopologicallyNilpotent y ∧ φ i y = a := by
    intro a ha
    obtain ⟨i, y, hy⟩ := repr σ hi hπ a
    refine ⟨i, y, ?_, hy⟩
    apply nilpotent_level σ hi hπ i
    rw [hy]
    exact P.isTopologicallyNilpotent_of_mem_idealOfDefinition ha
  let E := spaDirectLimitHomeomorph (fun i ↦ (S i).plus) R hc (plus_mem σ hi hπ S)
    (compat σ hi hπ) (repr σ hi hπ) (fun i j h ↦ (hi i j h).continuous) hs hk P hP
    (plus_repr σ hi hπ S hs)
  let H := (Homeomorph.setCongr (congrArg spa (limitPair_plus σ hi hπ S hs))).trans
    (spaCompletionHomeomorph R)
  have H_eq (x) : H x = spaComap f hf _ _ hplus x := by
    apply Subtype.ext
    unfold H
    rw [Homeomorph.trans_apply, spaCompletionHomeomorph_apply, spaComap_val, spaComap_val]
    rfl
  have hcomm (i) (x) :
      spaComap (φ i) (hc i) _ _ (plus_mem σ hi hπ S i) (spaComap f hf _ _ hplus x) =
        (stageHom σ hi hπ S hs i).spaComap x := by
    apply Subtype.ext
    rw [spaComap_val, spaComap_val, ValuationSpectrum.comap_comap, Pair.Hom.spaComap_val]
    rfl
  refine ⟨⟨H.trans E, fun x i ↦ ?_⟩, ?_⟩
  · rw [Homeomorph.trans_apply, H_eq]
    unfold E
    rw [spaDirectLimitHomeomorph_apply_coe]
    exact hcomm i x
  intro U hU
  obtain ⟨W, hW, rfl⟩ := exists_mem_spaRationalFamily_spaComap_preimage_eq_of_denseRange
    hf hd _ _ hplus hU
  obtain ⟨T, s, hT, rfl⟩ := mem_spaRationalFamily_iff.mp hW
  obtain ⟨i, T', s', hT', he⟩ := exists_spaComap_preimage_rationalSubset
    (compat σ hi hπ) (repr σ hi hπ) hk (fun i ↦ (S i).plus) R hc (plus_mem σ hi hπ S) T s
  rw [he, ← Set.preimage_comp]
  have hTop := hT' (IsTateRing.eq_top_of_isOpen hT)
  exact ⟨i, _, mem_spaRationalFamily_iff.mpr ⟨T', s',
    (IsTateRing.isOpen_iff_eq_top _).mpr hTop, rfl⟩, congrArg (fun f ↦ f ⁻¹' _) (funext
    (hcomm i)).symm⟩

end ScottishEighteen.Analytic

namespace ScottishEighteen.Frames
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum Matrix
open CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory TauCeti.FiniteEtaleScheme
open scoped FintypeCatDiscrete

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))] {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))
    [UniformSpace A] [IsTopologicalRing A] [IsTateRing A] (S : Pair A)
    {π : A} (hπ : IsPseudoUniformizer π)

theorem transition_plus (i j : ℕ) (h : i ≤ j) :
    ∀ a ∈ (pair x ρ hc S i).plus, map x ρ hc i j h a ∈ (pair x ρ hc S j).plus := by
  rw [← pairMap_ring x ρ hc S]
  exact (pairMap x ρ hc S i j h).map_mem_plus

/-- Plus ring obtained by completing the union of the integral closures
of A⁺ in the finite frame algebras. -/
abbrev totalPair : Pair (Total x ρ hc hπ) :=
  Analytic.limitPair (map x ρ hc) (embedding x ρ hc) (baseunit x ρ hc hπ)
    (pair x ρ hc S) (transition_plus x ρ hc S)

abbrev projection (i : ℕ) : (pair x ρ hc S i).Hom (totalPair x ρ hc S hπ) :=
  Analytic.stageHom (map x ρ hc) (embedding x ρ hc) (baseunit x ρ hc hπ)
    (pair x ρ hc S) (transition_plus x ρ hc S) i

theorem projection_comp (i j : ℕ) (h : i ≤ j) :
    (projection x ρ hc S hπ j).comp (pairMap x ρ hc S i j h) =
      projection x ρ hc S hπ i := by
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp, pairMap_ring]
  exact Analytic.compatible (map x ρ hc) (embedding x ρ hc) (baseunit x ρ hc hπ) i j h

/-- The adic spectrum of the completed frame tower and its rational opens,
with the prescribed plus ring. -/
theorem comparison :
    (∃ e : spa (totalPair x ρ hc S hπ).plus ≃ₜ
      {w : ∀ i, spa (pair x ρ hc S i).plus |
        ∀ i j (h : i ≤ j), (pairMap x ρ hc S i j h).spaComap (w j) = w i},
       ∀ y i, (e y).val i = (projection x ρ hc S hπ i).spaComap y) ∧
    (∀ U ∈ spaRationalFamily (totalPair x ρ hc S hπ).plus, ∃ i,
      ∃ V ∈ spaRationalFamily (pair x ρ hc S i).plus,
        (projection x ρ hc S hπ i).spaComap ⁻¹' V = U) := by
  obtain ⟨⟨e, he⟩, hd⟩ := Analytic.plus_comparison (map x ρ hc) (embedding x ρ hc)
    (baseunit x ρ hc hπ) (pair x ρ hc S) (transition_plus x ρ hc S)
  have hw (i j : ℕ) (h : i ≤ j) (w : spa (pair x ρ hc S j).plus) :
      (pairMap x ρ hc S i j h).spaComap w =
        spaComap (map x ρ hc i j h) (embedding x ρ hc i j h).continuous _ _
          (transition_plus x ρ hc S i j h) w := by
    apply Subtype.ext
    rw [Pair.Hom.spaComap_val, pairMap_ring, spaComap_val]
  have eq : Analytic.SpaceLimit (map x ρ hc) (embedding x ρ hc) (pair x ρ hc S)
      (transition_plus x ρ hc S) = {w : ∀ i, spa (pair x ρ hc S i).plus |
        ∀ i j (h : i ≤ j), (pairMap x ρ hc S i j h).spaComap (w j) = w i} := by
    simp only [Analytic.SpaceLimit, hw]
  exact ⟨⟨e.trans (Homeomorph.setCongr eq), he⟩, hd⟩

end ScottishEighteen.Frames
end
