module
public import LocalPerfectoid.Questions.Q16.Quotient
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.NormedField
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Comap
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Spectral
public import TauCeti.RingTheory.Perfectoid.Field
public import TauCeti.RingTheory.Huber.Perfect
public import TauCeti.RingTheory.Perfectoid.RationalLocalization.CharP
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.Rational.StableUniform
public import TauCeti.AlgebraicGeometry.AdicSpace.Affinoid.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-! # The affinoid perfectoid chart attached to a profinite set

For a profinite space T over a characteristic p perfectoid field K the
ring of continuous K-valued functions on T is perfectoid. Every
continuous valuation bounded by the integral subring is evaluation at a
point followed by the field valuation, even if the initial valuation
takes values in a group of arbitrary rank. Pullback gives a fully
faithful realization over the perfectoid point in Tau Ceti's category
of adic spaces. We apply it to splitting covers of the Stone space
and to the equalizer test for affinoid targets.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.ProfiniteChart
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Topology
open scoped Classical

section Points

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {T : Type*} [TopologicalSpace T] [CompactSpace T]

scoped instance ultra : IsUltrametricDist C(T, K) := by
  apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
  intro x y
  refine ((x + y).norm_le ((norm_nonneg _).trans (le_max_left ..))).mpr fun t ↦ ?_
  exact (IsUltrametricDist.norm_add_le_max (x t) (y t)).trans
    (max_le_max (x.norm_coe_le_norm t) (y.norm_coe_le_norm t))

scoped instance tate : IsTateRing C(T, K) := IsTateRing.of_normedAlgebra K _

omit [IsUltrametricDist K] in
theorem powMul : IsPowMul (‖·‖ : C(T, K) → ℝ) := by
  intro f n hn
  apply le_antisymm
  · refine ((f ^ n).norm_le (by positivity)).mpr fun t ↦ ?_
    rw [pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (f.norm_coe_le_norm t) n
  · by_contra! h
    have hf : 0 < ‖f‖ := by
      by_contra! h'
      have := le_antisymm h' (norm_nonneg f)
      rw [this, zero_pow (by omega)] at h
      exact (norm_nonneg _).not_gt h
    apply (lt_irrefl ‖f‖)
    refine (f.norm_lt_iff hf).mpr fun t ↦ ?_
    by_contra! h'
    apply h.not_ge
    apply (pow_le_pow_left₀ (norm_nonneg _) h' n).trans
    simpa [norm_pow] using (f ^ n).norm_coe_le_norm t

scoped instance uniform : IsUniform C(T, K) := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := C(T, K))
  exact IsUniform.of_isPowMul hπ powMul

theorem integral_iff (f : C(T, K)) :
    f ∈ powerBoundedSubring C(T, K) ↔ ∀ t, ‖f t‖ ≤ 1 := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := C(T, K))
  exact mem_powerBoundedSubring.trans
    ((hπ.isPowerBounded_iff_norm_le_one powMul).trans (f.norm_le zero_le_one))

variable (K T) in
omit [CompactSpace T] in
theorem perfect (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharP K p]
    [IsPerfectoidField p K] : PerfectRing C(T, K) p := by
  have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp inferInstance
  refine ⟨⟨fun f g h ↦ ?_, fun f ↦ ?_⟩⟩
  · ext t
    apply (PerfectRing.bijective_frobenius (R := K) (p := p)).1
    simpa using congrArg (fun x : C(T, K) ↦ x t) h
  · have hc : Continuous (frobeniusEquiv K p).symm :=
      (frobeniusEquiv K p).toEquiv.continuous_symm_iff.mpr (isOpenMap_frobenius p)
    refine ⟨⟨_, hc.comp f.continuous⟩, ?_⟩
    ext t
    rw [pow_apply]
    exact frobeniusEquiv_symm_pow_p K p (f t)

variable (K T) in
/-- Continuous function rings, including the ring of the empty chart. -/
theorem perfectoid (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharP K p]
    [IsPerfectoidField p K] : IsPerfectoidTateRing p C(T, K) := by
  rcases isEmpty_or_nonempty T with hT | hT
  · exact isPerfectoidTateRing_of_subsingleton p _
  have : CharP C(T, K) p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr (by
    rw [← map_natCast (algebraMap K C(T, K)), CharP.cast_eq_zero K p, map_zero])
  exact isPerfectoidTateRing_iff_perfectRing.mpr (perfect K T p)

variable (K T) in
theorem stable (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharP K p]
    [IsPerfectoidField p K] : IsStablyUniform C(T, K) := by
  have := perfect K T p
  apply isStablyUniform_of_perfectRing (p := p)
  rw [← map_natCast (algebraMap K C(T, K)), CharP.cast_eq_zero K p, map_zero]

/-- Evaluation into the actual adic spectrum. -/
def point (t : T) : spa (powerBoundedSubring C(T, K)) :=
  ⟨comap (ContinuousMap.evalAlgHom K K t).toRingHom (normSpaPoint K).val,
    comap_mem_spa (continuous_eval_const t) (fun f hf ↦ mem_powerBoundedSubring.mpr
      (isPowerBounded_iff_norm_le_one.mpr ((integral_iff f).mp hf t))) (normSpaPoint K).property⟩

theorem vle_point (t : T) (f g : C(T, K)) :
    (point (K := K) t).val.toValuativeRel.vle f g ↔ ‖f t‖ ≤ ‖g t‖ := by
  change (comap (ContinuousMap.evalAlgHom K K t).toRingHom
    (normSpaPoint K).val).toValuativeRel.vle f g ↔ _
  rw [comap_vle]
  exact vle_iff_norm_le_of_mem_spa (normSpaPoint K).property (f t) (g t)

section Clopens

omit [IsUltrametricDist K]

/-- Idempotent of a clopen subspace. -/
def chi (K : Type*) [NontriviallyNormedField K] {U : Set T} (h : IsClopen U) : C(T, K) :=
  ⟨_, h.continuous_indicator (f := fun _ ↦ (1 : K)) continuous_const⟩

omit [CompactSpace T] in
theorem chi_apply {U : Set T} (h : IsClopen U) (t : T) :
    chi K h t = if t ∈ U then 1 else 0 := by
  by_cases ht : t ∈ U <;> simp [chi, ht]

omit [CompactSpace T] in
theorem chi_mul {U : Set T} (h : IsClopen U) : chi K h * chi K h = chi K h := by
  ext t
  simp only [mul_apply, chi_apply]
  split <;> simp

variable {Γ : Type*} [LinearOrderedCommMonoidWithZero Γ] [Nontrivial Γ] (v : Valuation C(T, K) Γ)

/-- A valuation selects a point through the clopens on which it is nonzero. -/
theorem exists_center :
    ∃ t : T, ∀ U : Set T, ∀ h : IsClopen U, t ∈ U → v (chi K h) ≠ 0 := by
  by_contra! h
  choose U h ht hz using h
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U (fun t ↦ (h t).isOpen)
    (fun t _ ↦ Set.mem_iUnion.mpr ⟨t, ht t⟩)
  have he : ∏ i ∈ s, (1 - chi K (h i)) = 0 := by
    ext t
    change ContinuousMap.evalAlgHom K K t _ = (0 : K)
    rw [map_prod]
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hs (Set.mem_univ t))
    obtain ⟨hi', hti⟩ := Set.mem_iUnion.mp hi
    apply Finset.prod_eq_zero hi'
    rw [map_sub, map_one]
    change 1 - chi K (h i) t = 0
    rw [chi_apply, ite_eq_left hti, sub_self]
  have hv : v (∏ i ∈ s, (1 - chi K (h i))) = 1 := by
    rw [map_prod]
    exact Finset.prod_eq_one fun i _ ↦ (v.map_sub_of_right_eq_zero (hz i)).trans (map_one v)
  exact (zero_ne_one : (0 : Γ) ≠ 1) ((map_zero v).symm.trans (he ▸ hv))

variable [T2Space T] [TotallyDisconnectedSpace T]

/-- A continuous valuation kills all functions vanishing at its center. -/
theorem exists_support (hv : v.IsContinuous) :
    ∃ t : T, ∀ f : C(T, K), f t = 0 → v f = 0 := by
  obtain ⟨t, ht⟩ := exists_center v
  refine ⟨t, fun f hft ↦ ?_⟩
  by_contra hf
  have ho := (Valuation.isContinuous_iff_forall_ne_zero v).mp hv f hf
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp ho (0 : C(T, K))
    (by change v 0 < v f; rw [map_zero]; exact pos_iff_ne_zero.mpr hf)
  obtain ⟨U, hU, hUt, hUs⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    ((isOpen_lt f.continuous.norm (continuous_const (y := ε))).mem_nhds
      (x := t) (by simpa [hft] using hε))
  have hsmall : ‖chi K hU * f‖ < ε := by
    refine ((chi K hU * f).norm_lt_iff hε).mpr fun y ↦ ?_
    rw [mul_apply, chi_apply]
    split
    · next hy => simpa only [one_mul] using show ‖f y‖ < ε from hUs hy
    · simpa using hε
  have hl : v (chi K hU * f) < v f := he (by rwa [Metric.mem_ball, dist_zero_right])
  have h1 : v (chi K hU) = 1 := by
    apply mul_left_cancel₀ (ht U hU hUt)
    rw [← map_mul, chi_mul, mul_one]
  rw [map_mul, h1, one_mul] at hl
  exact lt_irrefl _ hl

end Clopens

variable [T2Space T] [TotallyDisconnectedSpace T]

theorem surjective_point : Function.Surjective (point (K := K) (T := T)) := by
  intro x
  let v := x.val.valuation
  obtain ⟨t, ht⟩ := exists_support v
    ((isContinuous_def x.val).mp ((mem_spa_iff _ x.val).mp x.property).1)
  let ι := algebraMap K C(T, K)
  have hc : comap ι x.val ∈ spa (powerBoundedSubring K) := by
    refine comap_mem_spa (continuous_algebraMap K C(T, K)) (fun a ha ↦ ?_) x.property
    refine (integral_iff _).mpr fun _ ↦ ?_
    simpa using
      isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp ha)
  have he (f : C(T, K)) : x.val.valuation f = x.val.valuation (ι (f t)) := by
    have h : v (f - ι (f t)) = 0 := ht _ (by simp [ι])
    simpa only [add_sub_cancel] using v.map_add_of_right_eq_zero (x := ι (f t)) h
  refine ⟨t, Subtype.ext (ext' fun f g ↦ ?_)⟩
  rw [vle_point, ← valuation_le_iff, he f, he g, valuation_le_iff]
  simpa only [comap_vle] using (vle_iff_norm_le_of_mem_spa hc (f t) (g t)).symm

omit [T2Space T] [TotallyDisconnectedSpace T] in
theorem point_mem_supp (t : T) (f : C(T, K)) :
    f ∈ (point (K := K) t).val.supp ↔ f t = 0 := by
  rw [mem_supp_iff, vle_point]
  simp

theorem injective_point : Function.Injective (point (K := K) (T := T)) := by
  intro s t h
  by_contra hst
  obtain ⟨U, hU, hUs, hUt⟩ := isTopologicalBasis_isClopen.mem_nhds_iff.mp
    (isClosed_singleton.isOpen_compl.mem_nhds (x := s) (show s ∈ ({t}ᶜ : Set T) from hst))
  have ht : t ∉ U := fun ht ↦ hUt ht rfl
  have h0 := (point_mem_supp t (chi K hU)).mpr (by simp [chi_apply, ht])
  rw [← h, point_mem_supp, chi_apply, ite_eq_left hUs] at h0
  exact one_ne_zero h0

variable (K T) in
/-- The entire adic space is the given profinite set. -/
def homeomorph : T ≃ₜ spa (powerBoundedSubring C(T, K)) := by
  let e := Equiv.ofBijective (point (K := K) (T := T)) ⟨injective_point, surjective_point⟩
  have hc : Continuous e.symm := by
    apply isTopologicalBasis_isClopen.continuous_iff.mpr
    intro U hU
    have h : e.symm ⁻¹' U = {v | chi K hU ∉ v.val.supp} := by
      ext x
      obtain ⟨t, rfl⟩ := e.surjective x
      rw [Set.mem_preimage, Equiv.symm_apply_apply]
      change t ∈ U ↔ chi K hU ∉ (point (K := K) t).val.supp
      rw [point_mem_supp, chi_apply]
      by_cases ht : t ∈ U <;> simp [ht]
    rw [h]
    exact isOpen_setOf_notMem_supp _ _
  exact hc.homeoOfEquivCompactToT2.symm

@[simp] theorem homeomorph_apply (t : T) : homeomorph K T t = point t := rfl

end Points

section Maps

abbrev pair (A : Type*) [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsHuberRing A] :
    Pair A := ⟨_, isRingOfIntegralElements_powerBoundedSubring A⟩

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {S : Type*} [TopologicalSpace S] [CompactSpace S]

variable (K T) in
/-- The structure map on the Huber pairs. -/
def constants : Pair.Hom (pair K) (pair C(T, K)) where
  toRingHom := algebraMap K C(T, K)
  continuous_toRingHom := continuous_algebraMap K C(T, K)
  map_mem_plus a ha := (integral_iff _).mpr fun _ ↦ by
    simpa using isPowerBounded_iff_norm_le_one.mp (mem_powerBoundedSubring.mp ha)

variable (K) in
/-- Pullback on Huber pairs along an arbitrary continuous map. -/
def pull (f : C(S, T)) : Pair.Hom (pair C(T, K)) (pair C(S, K)) where
  toRingHom := (ContinuousMap.compRightAlgHom K K f).toRingHom
  continuous_toRingHom := ContinuousMap.compRightAlgHom_continuous K K f
  map_mem_plus g hg := (integral_iff _).mpr fun s ↦ (integral_iff g).mp hg (f s)

theorem pull_constants (f : C(S, T)) :
    (pull K f).comp (constants K T) = constants K S := by
  apply Pair.Hom.ext
  rw [Pair.Hom.toRingHom_comp]
  ext a s
  change (algebraMap K C(T, K) a) (f s) = (algebraMap K C(S, K) a) s
  simp

theorem pull_point (f : C(S, T)) (s : S) :
    (pull K f).spaComap (point s) = point (f s) := by
  refine Subtype.ext (ext' fun a b ↦ ?_)
  rw [Pair.Hom.spaComap_val, comap_vle, vle_point, vle_point]
  rfl

variable [T2Space T] [TotallyDisconnectedSpace T]

theorem pull_injective : Function.Injective (pull K (S := S) (T := T)) := by
  intro f g h
  ext s
  apply injective_point (K := K)
  rw [← pull_point, ← pull_point, h]

variable [T2Space S] [TotallyDisconnectedSpace S]

/-- Every continuous homomorphism of the Huber pairs over the base field
is the pullback by its map on points. -/
theorem exists_pull (φ : Pair.Hom (pair C(T, K)) (pair C(S, K)))
    (hφ : φ.comp (constants K T) = constants K S) :
    ∃ f : C(S, T), pull K f = φ := by
  let f : C(S, T) := ⟨_, (homeomorph K T).symm.continuous.comp
    (φ.continuous_spaComap.comp (homeomorph K S).continuous)⟩
  have hf (s : S) : point (K := K) (f s) = φ.spaComap (point s) := by
    exact (homeomorph K T).apply_symm_apply _
  refine ⟨f, Pair.Hom.ext ?_⟩
  ext g s
  let c := g (f s)
  have hzero : g - algebraMap K C(T, K) c ∈ (point (K := K) (f s)).val.supp :=
    (point_mem_supp _ _).mpr (by simp [c])
  rw [hf, Pair.Hom.spaComap_val, mem_supp_iff, comap_vle, map_zero, ← mem_supp_iff,
    point_mem_supp, map_sub] at hzero
  have hc : φ.toRingHom (algebraMap K C(T, K) c) = algebraMap K C(S, K) c := by
      have H := congrArg (fun ψ ↦ ψ.toRingHom c) hφ
      rw [Pair.Hom.toRingHom_comp] at H
      exact H
  rw [hc, sub_apply] at hzero
  change c = φ.toRingHom g s
  simpa using (sub_eq_zero.mp hzero).symm

end Maps

section Adic

open CategoryTheory TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.AdicSpace

universe u
variable (K : Type u) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (p : ℕ) [Fact p.Prime] [CharP K p] [IsPerfectoidField p K]
    (T : Type u) [TopologicalSpace T] [CompactSpace T]

include p in
theorem sheafy : IsSheafyForEveryPresentation (pair C(T, K)).plus := by
  have := stable K T p
  exact isSheafyForEveryPresentation_of_isStablyUniform (pair C(T, K)).isRingOfIntegralElements

include p in
theorem sheafy_base : IsSheafyForEveryPresentation (pair K).plus := by
  have : PerfectRing K p := isPerfectoidField_iff_perfectRing.mp inferInstance
  have := isStablyUniform_of_perfectRing (CharP.cast_eq_zero K p)
  exact isSheafyForEveryPresentation_of_isStablyUniform (pair K).isRingOfIntegralElements

/-- The affinoid perfectoid chart over the given base field. -/
abbrev chart : AdicSpace := ofPair (pair C(T, K)) (sheafy K p T)

/-- The base point. -/
abbrev base : AdicSpace := ofPair (pair K) (sheafy_base K p)

theorem isAffinoid : (chart K p T).obj.isAffinoid := isAffinoid_ofPair _ _

theorem analytic : (chart K p T).IsAnalytic := IsAnalytic.ofPair _ _

def projection : chart K p T ⟶ base K p :=
  comapOfPair (sheafy_base K p) (sheafy K p T) (constants K T)

variable {T} {S : Type u} [TopologicalSpace S] [CompactSpace S]

def map (f : C(S, T)) : chart K p S ⟶ chart K p T :=
  comapOfPair (sheafy K p T) (sheafy K p S) (pull K f)

theorem map_projection (f : C(S, T)) :
    map K p f ≫ projection K p T = projection K p S := by
  rw [map, projection, projection, ← comapOfPair_comp, pull_constants]

variable [T2Space T] [TotallyDisconnectedSpace T] [T2Space S] [TotallyDisconnectedSpace S]

variable (T) in
/-- Points of the actual affinoid chart, with their topology. -/
def points : T ≃ₜ (chart K p T).obj :=
  (homeomorph K T).trans (ofPairHomeomorph _ (sheafy K p T)).symm

theorem map_points (f : C(S, T)) (s : S) :
    (map K p f).hom.base (points K p S s) = points K p T (f s) := by
  have h := comapOfPair_base_ofPairHomeomorph_symm (sheafy K p T) (sheafy K p S)
    (pull K f) (point s)
  rw [pull_point] at h
  exact h

/-- Full faithfulness on morphisms of adic spaces over the perfectoid point. -/
theorem existsUnique_map (φ : chart K p S ⟶ chart K p T)
    (hφ : φ ≫ projection K p T = projection K p S) :
    ∃! f : C(S, T), map K p f = φ := by
  let ψ := ofPairHomEquiv (sheafy K p T) (sheafy K p S) φ
  have hψ : ψ.comp (constants K T) = constants K S := by
    have h := congrArg (ofPairHomEquiv (sheafy_base K p) (sheafy K p S)) hφ
    rw [ofPairHomEquiv_comp (sheafy_base K p) (sheafy K p T) (sheafy K p S),
      projection, projection, ofPairHomEquiv_comapOfPair, ofPairHomEquiv_comapOfPair] at h
    exact h
  obtain ⟨f, hf⟩ := exists_pull ψ hψ
  refine ⟨f, ?_, fun g hg ↦ ?_⟩
  · exact (congrArg (comapOfPair (sheafy K p T) (sheafy K p S)) hf).trans
      (comapOfPair_ofPairHomEquiv _ _ _)
  · apply pull_injective (K := K)
    rw [hf]
    dsimp only [ψ]
    rw [← hg, map, ofPairHomEquiv_comapOfPair]

omit [T2Space T] [TotallyDisconnectedSpace T] in
theorem map_id : map K p (ContinuousMap.id T) = 𝟙 (chart K p T) := by
  have h : pull K (ContinuousMap.id T) = Pair.Hom.id (pair C(T, K)) := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_id]
    ext g t
    rfl
  rw [map, h, comapOfPair_id]

omit [T2Space T] [TotallyDisconnectedSpace T] [T2Space S] [TotallyDisconnectedSpace S] in
theorem map_comp {R : Type u} [TopologicalSpace R] [CompactSpace R] (f : C(R, S)) (g : C(S, T)) :
    map K p (g.comp f) = map K p f ≫ map K p g := by
  have h : pull K (g.comp f) = (pull K f).comp (pull K g) := by
    apply Pair.Hom.ext
    rw [Pair.Hom.toRingHom_comp]
    ext z s
    rfl
  rw [map, h, comapOfPair_comp _ (sheafy K p S)]
  rfl

end Adic

section Probes

open CategoryTheory TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.AdicSpace
open ScottishSixteen.Support

variable (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F] [CompleteSpace F]
    (p : ℕ) [Fact p.Prime] [CharP F p] [IsPerfectoidField p F]

scoped instance (S : Set ℕ) : CompactSpace (piece S) :=
  isCompact_iff_compactSpace.mp (piece_closed S).isCompact

/-- The closed profinite probes used for the support test. -/
def probe (S : Set ℕ) : chart F p (piece S) ⟶ chart F p K :=
  map F p ⟨Subtype.val, continuous_subtypeVal⟩

theorem probe_points (S : Set ℕ) (s : piece S) :
    (probe F p S).hom.base (points F p (piece S) s) = points F p K s.val :=
  map_points F p ⟨Subtype.val, continuous_subtypeVal⟩ s

/-- The splitting lemma for actual morphisms between perfectoid charts. -/
theorem section_of_surjective {V : Type} [TopologicalSpace V] [CompactSpace V]
    [T2Space V] [TotallyDisconnectedSpace V] (φ : chart F p V ⟶ chart F p K)
    (hφ : φ ≫ projection F p K = projection F p V) (hs : Function.Surjective φ.hom.base) :
    ∃ s : chart F p K ⟶ chart F p V, s ≫ φ = 𝟙 _ ∧
      s ≫ projection F p V = projection F p K := by
  obtain ⟨f, rfl, -⟩ := existsUnique_map F p φ hφ
  have hf : Function.Surjective f := by
    intro t
    obtain ⟨x, hx⟩ := hs (points F p K t)
    obtain ⟨s, rfl⟩ := (points F p V).surjective x
    rw [map_points] at hx
    exact ⟨s, (points F p K).injective hx⟩
  obtain ⟨g, hg, hfg⟩ := split_cover f f.continuous hf
  let u : C(K, V) := ⟨g, hg⟩
  have h : f.comp u = ContinuousMap.id K := ContinuousMap.ext (congrFun hfg)
  refine ⟨map F p u, ?_, map_projection F p u⟩
  rw [← map_comp, h, map_id]

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [CompleteSpace A] [T0Space A] [IsHuberRing A]
    {P : Pair A} {hP : IsSheafyForEveryPresentation P.plus}

/-- Maps into any complete sheafy affinoid are detected by finite probes. -/
theorem ext_of_finite_probes (a b : chart F p K ⟶ ofPair P hP)
    (h : ∀ S : Set ℕ, S.Finite → probe F p S ≫ a = probe F p S ≫ b) :
    a = b := by
  apply (ofPairHomEquiv hP (sheafy F p K)).injective
  apply Pair.Hom.ext
  apply RingHom.ext
  intro g
  apply ContinuousMap.ext
  refine congrFun (denseRange_pure.equalizer (ContinuousMap.continuous _)
    (ContinuousMap.continuous _) ?_)
  funext n
  let S := ({n} : Set ℕ)
  let s : piece S := ⟨pt n, pt_piece.mpr (Set.mem_singleton _)⟩
  have he := congrArg (ofPairHomEquiv hP (sheafy F p (piece S))) (h S (Set.finite_singleton _))
  rw [ofPairHomEquiv_comp hP (sheafy F p K) (sheafy F p (piece S)),
    ofPairHomEquiv_comp hP (sheafy F p K) (sheafy F p (piece S)), probe, map,
    ofPairHomEquiv_comapOfPair] at he
  have h' := congrArg (fun ψ ↦ ψ.toRingHom g s) he
  rw [Pair.Hom.toRingHom_comp, Pair.Hom.toRingHom_comp] at h'
  exact h'

/-- The geometric equalizer test of Problem 16 for arbitrary affinoid targets. -/
theorem localEqualizer_affinoid (a b : chart F p K ⟶ ofPair P hP)
    (h : ∀ S : Set ℕ, S.Finite → probe F p S ≫ a = probe F p S ≫ b) :
    LocalEqualizer (probe F p) a b := by
  obtain rfl := ext_of_finite_probes F p a b h
  exact ⟨K, inferInstance, inferInstance, id, continuous_id, Function.bijective_id,
    fun _ ↦ ⟨fun _ ↦ ⟨_, continuous_subtypeVal, rfl⟩, fun _ ↦ rfl⟩⟩

end Probes

end ScottishSixteen.ProfiniteChart
end
