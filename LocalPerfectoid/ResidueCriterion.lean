module

public import LocalPerfectoid.AdicFibreSpace
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Integral
public import TauCeti.RingTheory.Perfectoid.PseudoUniformizerRoots.Existence

/-!
# Scottish Book 21 — simultaneous approximation at all points

The completed residue field condition alone leaves a compatibility problem.
In characteristic p the precise additional condition for a complete uniform
Tate ring is that the unique roots of each power-bounded element in all the
completed residue fields admit a single global approximation, at one fixed
pseudo-uniformizer precision. For a sheafy pair this also characterizes the
existence of a perfectoid atlas. The first criterion below, formulated using
the error of the p-th power, applies in mixed characteristic as well.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
  TauCeti.AdicSpace LocalPerfectoid.Fibres
set_option maxHeartbeats 1200000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A] (S : Pair A) (p : ℕ)

/-- One global approximation to each element, at all points of any rank. -/
def SimultaneousPowers (π : A) : Prop :=
  ∀ a : powerBoundedSubring A, ∃ b : powerBoundedSubring A, ∀ x : spa S.plus,
    x.val.valuation ((a : A) - (b : A)^p) ≤ x.val.valuation (π^p)

/-- Approximate the roots themselves inside the completed valued fields. -/
def SimultaneousRoots (π : A) : Prop :=
  ∀ a : powerBoundedSubring A, ∃ b : powerBoundedSubring A, ∀ x : spa S.plus,
    ∀ y : (residueFieldValuation x.val).Completion,
      y ^ p = residueFieldCompletionMap x.val (a : A) →
      Valued.v (y - residueFieldCompletionMap x.val (b : A)) ≤ x.val.valuation π

def PerfectoidResidues : Prop :=
  ∀ x : spa S.plus,
    letI := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
      ((mem_spa_iff _ _).mp x.property).1
    IsPerfectoidTateRing p (residueFieldValuation x.val).Completion

variable [hp : Fact p.Prime] [CompleteSpace A] [T2Space A] [IsUniform A]

theorem perfectoid_of_simultaneous_powers (π : powerBoundedSubring A)
    (hπ : IsPseudoUniformizer (π : A)) (hd : π ^ p ∣ (p : powerBoundedSubring A))
    (h : SimultaneousPowers S p π) : IsPerfectoidTateRing p A := by
  refine IsPerfectoidTateRing.of_surjective π hπ hd fun a => ?_
  obtain ⟨b,hb⟩ := h a
  have hu := hπ.isUnit.pow p
  let c := ((a : A) - (b : A)^p) * ↑hu.unit⁻¹
  have hm : c ∈ S.plus := by
    apply S.isRingOfIntegralElements.mem_of_forall_vle_one
    intro v hv
    rw [← valuation_le_iff,map_one]
    unfold c
    rw [map_mul]
    apply (mul_le_mul_left (hb ⟨v,hv⟩) (v.valuation (↑hu.unit⁻¹ : A))).trans
    rw [← map_mul,hu.mul_val_inv,map_one]
  refine ⟨b,⟨c,S.isRingOfIntegralElements.le_powerBoundedSubring hm⟩,Subtype.ext ?_⟩
  change (a : A) - (b : A)^p = (π : A)^p * c
  unfold c
  rw [mul_left_comm,hu.mul_val_inv,mul_one]

/-- A valuation criterion at any characteristic, without a residue-field assumption.
The plus ring is arbitrary. -/
theorem problem21_powers : IsPerfectoidTateRing p A ↔
    ∃ π : powerBoundedSubring A, IsPseudoUniformizer (π : A) ∧
      π ^ p ∣ (p : powerBoundedSubring A) ∧ SimultaneousPowers S p π := by
  refine ⟨fun h => ?_,fun ⟨π,hπ,hd,hs⟩ => perfectoid_of_simultaneous_powers S p π hπ hd hs⟩
  obtain ⟨w⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  refine ⟨w.rootPB 1,by rw [w.coe_rootPB]; exact w.isPseudoUniformizer_root 1,w.rootPB_pow_dvd 1,fun a => ?_⟩
  obtain ⟨b,hb⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
  obtain ⟨c,hc⟩ := (pow_dvd_pow (w.rootPB 0) hp.out.two_le).trans
    ((w.rootPB_pow_dvd 0).trans hb)
  have he : (a : A) - (b : A)^p = ((w.rootPB 1 : A)^p) * ((c:A) * w.root 0) := by
    have h0 : a - b^p = w.rootPB 1 ^ p * (c * w.rootPB 0) := by
      rw [w.rootPB_succ_pow 0,hc,sq]
      ring
    rw [← w.coe_rootPB 0]
    exact congrArg Subtype.val h0
  have ht := S.isRingOfIntegralElements.mem_of_isTopologicallyNilpotent
    ((mem_powerBoundedSubring.mp c.property).isTopologicallyNilpotent_mul
      w.isPseudoUniformizer_root_zero.isTopologicallyNilpotent)
  refine ⟨b,fun x => ?_⟩
  rw [he,map_mul]
  exact mul_le_of_le_one_right' (valuation_le_one_of_mem_spa x.property ht)

variable [CharP A p]

/-- In characteristic p one may prescribe the precision in advance. -/
theorem problem21_fixed_precision (π : A) (hπ : IsPseudoUniformizer π) :
    IsPerfectoidTateRing p A ↔ SimultaneousPowers S p π := by
  constructor
  · intro h a
    let _ := IsPerfectoidTateRing.perfectRing (p := p) (R := A)
    obtain ⟨b,hb⟩ := surjective_frobenius A p a
    rw [frobenius_def] at hb
    have hm : b ∈ powerBoundedSubring A := mem_powerBoundedSubring.mpr
      (IsPowerBounded.of_pow hp.out.ne_zero (by rw [hb]; exact mem_powerBoundedSubring.mp a.property))
    exact ⟨⟨b,hm⟩,fun x => by
      change x.val.valuation ((a:A) - b^p) ≤ _
      rw [hb,sub_self,map_zero]
      exact zero_le⟩
  let w : powerBoundedSubring A :=
    ⟨π,mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent
      hπ.isTopologicallyNilpotent)⟩
  have hp0 : (p : powerBoundedSubring A) = 0 := by
    apply (powerBoundedSubring A).subtype_injective
    rw [map_natCast,map_zero,CharP.cast_eq_zero]
  exact perfectoid_of_simultaneous_powers S p w hπ (by rw [hp0]; exact dvd_zero _)

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsUniform A] in
theorem residue_estimate_iff (x : spa S.plus) (a b π : A)
    (y : (residueFieldValuation x.val).Completion)
    (hy : y ^ p = residueFieldCompletionMap x.val a) :
    Valued.v (y - residueFieldCompletionMap x.val b) ≤ x.val.valuation π ↔
      x.val.valuation (a - b ^ p) ≤ x.val.valuation (π ^ p) := by
  let _ := charP_of_map p (residueFieldCompletionMap x.val)
  rw [← pow_le_pow_iff_left₀ (zero_le) (zero_le) hp.out.ne_zero,
    ← map_pow, sub_pow_char, hy, ← map_pow, ← map_sub, valued_residueFieldCompletionMap, map_pow]

omit [IsUniformAddGroup A] [CompleteSpace A] [T2Space A] [IsUniform A] in
theorem unique_residue_root (hr : PerfectoidResidues S p) (x : spa S.plus) (a : A) :
    ∃! y : (residueFieldValuation x.val).Completion,
      y ^ p = residueFieldCompletionMap x.val a := by
  let _ := (isAnalyticPoint_of_isTateRing x.val).isTateRing_residueFieldCompletion
    ((mem_spa_iff _ _).mp x.property).1
  let _ := charP_of_map p (residueFieldCompletionMap x.val)
  have h := isPerfectoidTateRing_iff_perfectRing.mp (hr x)
  obtain ⟨y,hy⟩ := h.bijective_frobenius.surjective (residueFieldCompletionMap x.val a)
  exact ⟨y,hy,fun _ hz => h.bijective_frobenius.injective (hz.trans hy.symm)⟩

/-- Assuming the field test, approximating the unique roots simultaneously
at one prescribed precision is necessary and sufficient. -/
theorem problem21_ring (hr : PerfectoidResidues S p) (π : A) (hπ : IsPseudoUniformizer π) :
    IsPerfectoidTateRing p A ↔ SimultaneousRoots S p π := by
  rw [problem21_fixed_precision S p π hπ]
  constructor
  · intro h a
    obtain ⟨b,hb⟩ := h a
    exact ⟨b,fun x y hy => (residue_estimate_iff S p x a b π y hy).mpr (hb x)⟩
  intro h a
  obtain ⟨b,hb⟩ := h a
  refine ⟨b,fun x => ?_⟩
  obtain ⟨y,hy,-⟩ := unique_residue_root S p hr x a
  exact (residue_estimate_iff S p x a b π y hy).mp (hb x y hy)

/-- For a sheafy Huber pair this characterizes perfectoidness of the adic
space itself. Charts of an atlas are allowed to have arbitrary plus rings. -/
theorem problem21_space (hs : IsSheafyForEveryPresentation S.plus)
    (hr : PerfectoidResidues S p) (π : A) (hπ : IsPseudoUniformizer π) :
    PerfectoidAtlas (ofPair S hs).obj ↔ SimultaneousRoots S p π := by
  rw [← problem21_ring S p hr π hπ]
  exact ⟨fun h => isPerfectoidTateRing_iff_perfectRing.mpr (perfect_of_atlas p S hs h),
    atlas_of_perfectoid S hs⟩

end
end LocalPerfectoid.ScottishBook
