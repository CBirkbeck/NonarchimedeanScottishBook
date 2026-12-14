module

public import TauCeti.RingTheory.Huber.LocalizationTopology.Away
public import TauCeti.RingTheory.Perfectoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# The Gauss topology on an additive monoid algebra

Use the ring of definition consisting of the polynomials with power-bounded
coefficients. Its localization at a scalar pseudo-uniformizer consists of all
polynomials. The resulting Tate topology is uniform convergence of coefficients.
-/

@[expose] public section
namespace LocalPerfectoid.PerfectPoly
noncomputable section
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology AddMonoidAlgebra
open scoped Pointwise
set_option maxHeartbeats 950000

variable (A M : Type*) [CommRing A] [AddCommMonoid M]

omit [AddCommMonoid M] in
theorem lift_coeff {C : Type*} [CommRing C] (f : A[M]) (g : C → A)
    (h : ∀ m, ∃ a, g a = f.coeff m) (hg : g 0 = 0) :
    ∃ l : C[M], ∀ m, g (l.coeff m) = f.coeff m := by
  classical
  choose c hc using h
  let t := fun m => if m ∈ f.coeff.support then c m else 0
  have ht : ∀ m, t m ≠ 0 → m ∈ f.coeff.support := by
    intro m hm
    by_contra hn
    exact hm (ite_eq_right hn)
  refine ⟨⟨Finsupp.onFinset f.coeff.support t ht⟩,fun m => ?_⟩
  change g (t m) = f.coeff m
  by_cases hm : m ∈ f.coeff.support
  · rw [show t m = c m from ite_eq_left hm,hc]
  · rw [show t m = 0 from ite_eq_right hm,hg, Finsupp.notMem_support_iff.mp hm]

variable [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]

abbrev inc := mapRingHom M (powerBoundedSubring A).subtype

local instance intAlg : Algebra (AddMonoidAlgebra (powerBoundedSubring A) M) A[M] :=
  (inc A M).toAlgebra

theorem inc_inj : Function.Injective (inc A M) := by
  intro x y h
  apply AddMonoidAlgebra.ext
  apply Finsupp.ext
  intro m
  apply Subtype.ext
  simpa only [inc,coeff_mapRingHom,Subring.subtype_apply] using congrArg (fun f : A[M] => f.coeff m) h

theorem integral_iff (f : A[M]) : f ∈ (inc A M).range ↔
    ∀ m, f.coeff m ∈ powerBoundedSubring A := by
  constructor
  · rintro ⟨x,rfl⟩ m
    rw [inc,coeff_mapRingHom]
    exact (x.coeff m).property
  intro h
  obtain ⟨l, hl⟩ := lift_coeff A M f (powerBoundedSubring A).subtype
    (fun m => ⟨⟨_,h m⟩,rfl⟩) (map_zero _)
  refine ⟨l, AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)⟩
  rw [inc,coeff_mapRingHom,hl]

def param : powerBoundedSubring A :=
  let w := (IsTateRing.exists_isPseudoUniformizer (A := A)).choose
  ⟨w,mem_powerBoundedSubring.mpr (IsPowerBounded.of_isTopologicallyNilpotent
    (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec.isTopologicallyNilpotent)⟩

theorem param_pseudo : IsPseudoUniformizer (param A : A) :=
  (IsTateRing.exists_isPseudoUniformizer (A := A)).choose_spec

def t : AddMonoidAlgebra (powerBoundedSubring A) M := singleZeroRingHom (param A)

theorem inc_s (x : powerBoundedSubring A) :
    inc A M (singleZeroRingHom x) = singleZeroRingHom (x : A) :=
  mapRingHom_single _ _ _

omit [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A] in
theorem coeff_s (a : A) (x : A[M]) (m : M) :
    (singleZeroRingHom a * x).coeff m = a * x.coeff m :=
  coeff_single_zero_mul x a m

local instance away : IsLocalization.Away (t A M) A[M] := by
  apply IsLocalization.Away.mk
  · change IsUnit (inc A M (singleZeroRingHom (param A)))
    rw [inc_s]
    exact (param_pseudo A).isUnit.map _
  · intro f
    obtain ⟨n,hn⟩ := (isBounded_finite (f.coeff.support.finite_toSet.image f.coeff)).exists_pow_mul_subset
      (param_pseudo A).isTopologicallyNilpotent ((isOpen_powerBoundedSubring A).mem_nhds
        (powerBoundedSubring A).zero_mem)
    refine ⟨n,?_⟩
    change ∃ a, f * (inc A M (singleZeroRingHom (param A))) ^ n = inc A M a
    rw [inc_s,mul_comm,← map_pow]
    apply Exists.imp _ ((integral_iff A M (singleZeroRingHom ((param A : A)^n) * f)).mpr
      (fun m => ?_))
    · exact fun _ h => h.symm
    rw [coeff_s]
    by_cases hm : m ∈ f.coeff.support
    · exact hn (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_image_of_mem _ hm))
    · rw [Finsupp.notMem_support_iff.mp hm,mul_zero]
      exact (powerBoundedSubring A).zero_mem
  · intro a b h
    exact ⟨0, by rw [inc_inj A M h]⟩

@[instance_reducible] def uniformSpace : UniformSpace A[M] := awayUniformSpace (t A M) A[M]
attribute [local instance] uniformSpace

theorem isUniformAddGroup : IsUniformAddGroup A[M] :=
  isUniformAddGroup_awayUniformSpace (π := t A M)
theorem isTopologicalRing : IsTopologicalRing A[M] :=
  isTopologicalRing_awayTopology (π := t A M)
attribute [local instance] isUniformAddGroup isTopologicalRing
theorem isTateRing : IsTateRing A[M] :=
  isTateRing_of_hasBasis (hasBasis_nhds_zero_awayTopology (π := t A M))

theorem basis_pow :
    (𝓝 (0 : A[M])).HasBasis (fun _ : ℕ => True) fun n =>
      ((awayNhd (t A M) A[M] n) : Set A[M]) :=
  hasBasis_nhds_zero_awayTopology

theorem coeff_away (f : A[M]) (n : ℕ) :
    f ∈ awayNhd (t A M) A[M] n ↔
      ∀ m, f.coeff m ∈ (param A : A)^n • (powerBoundedSubring A : Set A) := by
  rw [mem_awayNhd]
  change (∃ a, inc A M ((singleZeroRingHom (param A)) ^ n * a) = f) ↔ _
  simp only [map_mul, map_pow, inc_s]
  simp only [← map_pow (singleZeroRingHom (R := A) (M := M))]
  constructor
  · rintro ⟨a,rfl⟩ m
    rw [coeff_s,inc,coeff_mapRingHom]
    exact ⟨_,(a.coeff m).property,rfl⟩
  intro h
  obtain ⟨l,hl⟩ := lift_coeff A M f (fun x : powerBoundedSubring A => (param A : A)^n * x)
    (fun m => by obtain ⟨x,hx,he⟩ := h m; exact ⟨⟨x,hx⟩,he⟩) (mul_zero _)
  refine ⟨l,AddMonoidAlgebra.ext (Finsupp.ext fun m => ?_)⟩
  rw [coeff_s,inc,coeff_mapRingHom]
  exact hl m

theorem hasBasis [IsUniform A] :
    (𝓝 (0 : A[M])).HasBasis (fun U => U ∈ 𝓝 (0 : A)) (fun U => { f | ∀ m, f.coeff m ∈ U }) := by
  obtain ⟨P,hP⟩ := isUniform_iff_exists_pairOfDefinition_ringOfDefinition_eq.mp ‹IsUniform A›
  have h := (param_pseudo A).hasBasis_nhds_zero P
  rw [hP] at h
  refine (basis_pow A M).to_hasBasis (fun n _ => ⟨_,h.mem_of_mem (i := n) trivial,
    fun f hf => (coeff_away A M f n).mpr hf⟩) ?_
  intro U hU
  obtain ⟨n,_,hn⟩ := h.mem_iff.mp hU
  exact ⟨n,trivial,fun f hf m => hn ((coeff_away A M f n).mp hf m)⟩

end
end LocalPerfectoid.PerfectPoly
