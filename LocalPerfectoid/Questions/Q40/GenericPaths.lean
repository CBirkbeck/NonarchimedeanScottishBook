module

public import LocalPerfectoid.Questions.Q05.FiveTate
public import LocalPerfectoid.Questions.Q40.GoodReduction
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.DirectLimit
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Completion.RationalSubset

/-!
# Affine generic fibres of an integral tower

Invert p in a directed tower and complete its colimit. The resulting adic
spectrum is homeomorphic to the inverse limit of the finite-stage adic
spectra, including all higher-rank points. No injectivity or regularity
of p is required.
-/

@[expose] public section
noncomputable section

namespace ScottishForty.GoodReduction
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum UniformSpace ScottishFive

variable (p : ℕ) {A D : Type*} [CommRing A] [CommRing D]

/-- Integral model used for the valuation inequalities on a generic fibre. -/
abbrev genericPlus (p : ℕ) (A : Type*) [CommRing A] : Subring (TateModel p A) :=
  (algebraMap A (TateModel p A)).range

private theorem unit_p (A : Type*) [CommRing A] : IsUnit (p : TateModel p A) := by
  rw [← map_natCast (algebraMap A (TateModel p A))]
  exact IsLocalization.Away.algebraMap_isUnit _

/-- Functorial map of the p-inverted stages before completion. -/
def genericMap (f : A →+* D) : TateModel p A →+* TateModel p D :=
  IsLocalization.Away.lift (p : A) (g := (algebraMap D (TateModel p D)).comp f)
    (by rw [map_natCast]; exact unit_p p D)

theorem genericMap_algebraMap (f : A →+* D) (a : A) :
    genericMap p f (algebraMap A (TateModel p A) a) =
      algebraMap D (TateModel p D) (f a) :=
  IsLocalization.Away.lift_eq _ _ a

theorem genericMap_plus (f : A →+* D) :
    ∀ x ∈ genericPlus p A, genericMap p f x ∈ genericPlus p D := by
  rintro _ ⟨a, rfl⟩
  exact ⟨f a, (genericMap_algebraMap p f a).symm⟩

theorem genericMap_continuous (f : A →+* D) : Continuous (genericMap p f) := by
  apply continuous_of_continuousAt_zero
  rw [ContinuousAt, map_zero]
  refine ((TateModel.range_basis p A).tendsto_iff (TateModel.range_basis p D)).mpr
    fun n _ ↦ ⟨n, trivial, fun x hx ↦ ?_⟩
  obtain ⟨a, ha, rfl⟩ := hx
  exact ⟨_, genericMap_plus p f a ha, by rw [map_mul, map_pow, map_natCast]⟩

theorem generic_ext {f g : TateModel p A →+* D}
    (h : ∀ a : A, f (algebraMap A (TateModel p A) a) =
      g (algebraMap A (TateModel p A) a)) : f = g :=
  IsLocalization.ringHom_ext (Submonoid.powers (p : A)) (RingHom.ext h)

variable {B : ℕ → Type*} [∀ i, CommRing (B i)]
    (σ : ∀ i j : ℕ, i ≤ j → B i →+* B j) [DirectedSystem B (σ · · ·)]

local notation "L" => DirectLimit B σ
local notation "ι" => DirectLimit.Ring.of B σ

theorem genericSystem : DirectedSystem (fun i ↦ TateModel p (B i))
    (fun i j h ↦ genericMap p (σ i j h)) where
  map_self := by
    intro i x
    have he : genericMap p (σ i i le_rfl) = RingHom.id _ := by
      apply generic_ext p
      intro a
      rw [genericMap_algebraMap, DirectedSystem.map_self' σ, RingHom.id_apply]
    rw [he]; rfl
  map_map := by
    intro k j i h h' x
    have he : (genericMap p (σ j k h')).comp (genericMap p (σ i j h)) =
        genericMap p (σ i k (h.trans h')) := by
      apply generic_ext p
      intro a
      rw [RingHom.comp_apply, genericMap_algebraMap, genericMap_algebraMap,
        genericMap_algebraMap, DirectedSystem.map_map' σ]
    exact DFunLike.congr_fun he x

theorem generic_compat (i j : ℕ) (h : i ≤ j) (x : TateModel p (B i)) :
    genericMap p (ι j) (genericMap p (σ i j h) x) = genericMap p (ι i) x := by
  have he : (genericMap p (ι j)).comp (genericMap p (σ i j h)) = genericMap p (ι i) := by
    apply generic_ext p
    intro a
    rw [RingHom.comp_apply, genericMap_algebraMap, genericMap_algebraMap,
      genericMap_algebraMap, DirectLimit.Ring.of_f]
  exact DFunLike.congr_fun he x

theorem generic_cover (x : TateModel p L) :
    ∃ i a, genericMap p (ι i) a = x := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : L) x
  rw [map_natCast] at ha
  obtain ⟨i, b, hb⟩ := DirectLimit.exists_eq_mk σ a
  change a = ι i b at hb
  let u := (unit_p p (B i)).unit
  refine ⟨i, algebraMap _ _ b * (↑u⁻¹ : TateModel p (B i)) ^ n, ?_⟩
  apply ((unit_p p L).pow n).mul_right_cancel
  rw [ha, hb, ← genericMap_algebraMap, ← map_natCast (genericMap p (ι i)),
    ← map_pow, ← map_mul, mul_assoc, ← mul_pow, show (↑u⁻¹ : TateModel p (B i)) * p = 1 from
    u.inv_val, one_pow, mul_one]

theorem generic_kernel (i : ℕ) (x y : TateModel p (B i))
    (hxy : genericMap p (ι i) x = genericMap p (ι i) y) :
    ∃ j, ∃ h : i ≤ j, genericMap p (σ i j h) x = genericMap p (σ i j h) y := by
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (p : B i) (x - y)
  rw [map_natCast] at ha
  have hz : algebraMap L (TateModel p L) (ι i a) = 0 := by
    rw [← genericMap_algebraMap, ← ha, map_mul, map_sub, hxy, sub_self, zero_mul]
  obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.map_eq_zero_iff
    (Submonoid.powers (p : L)) _ _).mp hz
  have he : ι i ((p : B i) ^ m * a) = ι i 0 := by
    rw [map_mul, map_pow, map_natCast, map_zero]
    exact hm
  change (⟦⟨i, (p : B i) ^ m * a⟩⟧ : L) = ⟦⟨i, 0⟩⟧ at he
  obtain ⟨j, h, _, hj⟩ := Quotient.eq.mp he
  change σ i j h ((p : B i) ^ m * a) = σ i j h 0 at hj
  refine ⟨j, h, sub_eq_zero.mp ?_⟩
  have hz' := congrArg (genericMap p (σ i j h)) (show
    algebraMap _ (TateModel p (B i)) ((p : B i) ^ m * a) =
      (p : TateModel p (B i)) ^ m * ((x - y) * p ^ n) by
        rw [ha, map_mul, map_pow, map_natCast])
  rw [genericMap_algebraMap, hj, map_zero, map_zero, map_mul, map_mul, map_pow, map_pow,
    map_natCast, map_sub] at hz'
  apply ((unit_p p (B j)).pow n).mul_right_cancel
  apply ((unit_p p (B j)).pow m).mul_left_cancel
  rw [zero_mul, mul_zero]
  exact hz'.symm

theorem generic_plus_cover (x : TateModel p L) (hx : x ∈ genericPlus p L) :
    ∃ i, ∃ a ∈ genericPlus p (B i), genericMap p (ι i) a = x := by
  obtain ⟨b, rfl⟩ := hx
  obtain ⟨i, a, ha⟩ := DirectLimit.exists_eq_mk σ b
  change b = ι i a at ha
  exact ⟨i, _, ⟨a, rfl⟩, by rw [ha, genericMap_algebraMap]⟩

theorem generic_ideal :
    ∀ a ∈ (TateModel.pair p L).idealOfDefinition, ∃ i, ∃ y : TateModel p (B i),
      IsTopologicallyNilpotent y ∧ genericMap p (ι i) y = a := by
  rw [TateModel.pair_ideal]
  intro a ha
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
  have hb : b.val ∈ genericPlus p L := (TateModel.pair_ring p L).le b.property
  obtain ⟨i, y, hy, hby⟩ := generic_plus_cover p σ b hb
  have hu : IsPowerBounded y := by
    apply mem_powerBoundedSubring.mp
    apply (TateModel.pair p (B i)).le_powerBoundedSubring
    rw [TateModel.pair_ring]
    exact hy
  have hp := (isPseudoUniformizer_algebraMap_of_hasBasis
    (TateModel.basis p (B i))).isTopologicallyNilpotent
  rw [map_natCast] at hp
  exact ⟨i, _, hu.isTopologicallyNilpotent_mul hp, by
    rw [map_mul, map_natCast, hby, mul_comm, Subring.coe_mul, Subring.coe_natCast]⟩

/-- The stage map into the completed generic fibre of the integral colimit. -/
def genericLevel (i : ℕ) : TateModel p (B i) →+* Completion (TateModel p L) :=
  Completion.coeRingHom.comp (genericMap p (ι i))

theorem genericLevel_continuous (i : ℕ) : Continuous (genericLevel p σ i) :=
  Completion.continuous_coeRingHom.comp (genericMap_continuous p (ι i))

theorem genericLevel_plus (i : ℕ) :
    ∀ x ∈ genericPlus p (B i), genericLevel p σ i x ∈ completionPlus (genericPlus p L) :=
  fun x hx ↦ map_mem_completionPlus (genericMap_plus p (ι i) x hx)

theorem genericLevel_comp (i j : ℕ) (h : i ≤ j) :
    (genericLevel p σ j).comp (genericMap p (σ i j h)) = genericLevel p σ i :=
  RingHom.ext fun x ↦ congrArg Completion.coeRingHom (generic_compat p σ i j h x)

/-- The ring maps from the stages have dense union of images. -/
theorem generic_dense : Dense (⋃ i, Set.range (genericLevel p σ i)) := by
  apply Completion.denseRange_coe.mono
  rintro _ ⟨x, rfl⟩
  obtain ⟨i, a, rfl⟩ := generic_cover p σ x
  exact Set.mem_iUnion.mpr ⟨i, a, rfl⟩

/-- Transition on adic spectra by restriction of valuations. -/
abbrev genericTransition (i j : ℕ) (h : i ≤ j) :
    spa (genericPlus p (B j)) → spa (genericPlus p (B i)) :=
  spaComap (genericMap p (σ i j h)) (genericMap_continuous p (σ i j h)) _ _
    (genericMap_plus p (σ i j h))

/-- The completed affine generic fibre is the inverse limit on underlying
adic spectra, with all compatible higher-rank valuations. -/
def genericPaths :
    spa (completionPlus (genericPlus p L)) ≃ₜ
      {w : ∀ i, spa (genericPlus p (B i)) |
        ∀ i j (h : i ≤ j), genericTransition p σ i j h (w j) = w i} := by
  have := genericSystem p σ
  exact (spaCompletionHomeomorph (genericPlus p L)).trans <|
    spaDirectLimitHomeomorph (fun i ↦ genericPlus p (B i)) (genericPlus p L)
      (fun i ↦ genericMap_continuous p (ι i)) (fun i ↦ genericMap_plus p (ι i))
      (generic_compat p σ) (generic_cover p σ)
      (fun i j h ↦ genericMap_continuous p (σ i j h))
      (fun i j h ↦ genericMap_plus p (σ i j h))
      (generic_kernel p σ) (TateModel.pair p L) (generic_ideal p σ) (generic_plus_cover p σ)

/-- The coordinate at stage i is the pullback along its canonical map. -/
@[simp]
theorem genericPaths_apply (x : spa (completionPlus (genericPlus p L))) (i : ℕ) :
    (genericPaths p σ x).val i = spaComap (genericLevel p σ i)
      (genericLevel_continuous p σ i) _ _ (genericLevel_plus p σ i) x := by
  apply Subtype.ext
  unfold genericPaths
  erw [Homeomorph.trans_apply, spaDirectLimitHomeomorph_apply_coe, spaCompletionHomeomorph_apply,
    spaComap_val, spaComap_val, ValuationSpectrum.comap_comap, spaComap_val]
  rfl

/-- Rational opens on the completed generic fibre already occur at
one finite stage. -/
theorem generic_rational {U : Set (spa (completionPlus (genericPlus p L)))}
    (hU : U ∈ spaRationalFamily (completionPlus (genericPlus p L))) :
    ∃ i, ∃ V ∈ spaRationalFamily (genericPlus p (B i)),
      U = (fun x ↦ (genericPaths p σ x).val i) ⁻¹' V := by
  obtain ⟨T, s, hT, he⟩ := mem_spaRationalFamily_iff.mp
    (spaCompletionHomeomorph_image_mem_spaRationalFamily (genericPlus p L) hU)
  obtain ⟨i, T', s', hT', he'⟩ := exists_spaComap_preimage_rationalSubset
    (generic_compat p σ) (generic_cover p σ) (generic_kernel p σ)
    (fun i ↦ genericPlus p (B i)) (genericPlus p L)
    (fun i ↦ genericMap_continuous p (ι i)) (fun i ↦ genericMap_plus p (ι i)) T s
  refine ⟨i, _, mem_spaRationalFamily_iff.mpr ⟨T', s',
    (IsTateRing.isOpen_iff_eq_top _).mpr (hT' (IsTateRing.eq_top_of_isOpen hT)), rfl⟩, ?_⟩
  have H := (spaCompletionHomeomorph (genericPlus p L)).preimage_image U
  rw [he, he'] at H
  refine H.symm.trans ?_
  ext x
  simp only [Set.mem_preimage]
  unfold genericPaths
  erw [Homeomorph.trans_apply, spaDirectLimitHomeomorph_apply_coe]

end ScottishForty.GoodReduction
end
