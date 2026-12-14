module

public import LocalPerfectoid.Questions.Q32.Quot32Finite
public import LocalPerfectoid.Questions.Q32.Quot32
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.UniversalProperty
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.ClosedIdeal

/-!
# Principal presentation of a reduced finite algebra by a one-dimensional disc

Choose a primitive element of the reduced algebra and rescale it to be
power bounded. Density of the polynomials and a continuous linear section
identify the kernel with the extended polynomial kernel.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook.Quot32
open Topology TauCeti.Huber MvPowerSeries TauCeti.MvPowerSeries Polynomial
local notation:max "Disc" K:max => MvPowerSeries.IsRestricted.subring (R := K) (fun _ : Fin 1 => 1)

section Dense
variable {K P T B : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [CommRing P] [Algebra K P]
    [CommRing T] [TopologicalSpace T] [IsTopologicalRing T] [Algebra K T] [ContinuousSMul K T]
    [CommRing B] [TopologicalSpace B] [IsTopologicalRing B]
    [Algebra K B] [ContinuousSMul K B] [T2Space B] [Module.Finite K B]

/-- The polynomial relations generate all analytic relations when the target
is finite and ideals in the source are closed. -/
theorem present_of_dense (u : P →ₐ[K] T) (hu : DenseRange u)
    (q : T →ₐ[K] B) (hq : Continuous q) (hs : Function.Surjective (q.comp u))
    (hcl : ∀ I : Ideal T, IsClosed (I : Set T)) :
    IsOpenQuotientMap q ∧
      RingHom.ker q.toRingHom = (RingHom.ker (q.comp u).toRingHom).map u.toRingHom := by
  obtain ⟨g,hg⟩ := Module.projective_lifting_property (q.comp u).toLinearMap LinearMap.id hs
  let l := u.toLinearMap.comp g
  have hl : Continuous l := l.continuous_of_finiteDimensional
  have hqg (x : B) : q (l x) = x := LinearMap.congr_fun hg x
  let I := (RingHom.ker (q.comp u).toRingHom).map u.toRingHom
  refine ⟨⟨fun x => ⟨l x,hqg x⟩,hq,?_⟩, le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr le_rfl)⟩
  · rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero]
    intro U hU
    have ht := hl.tendsto 0
    rw [map_zero] at ht
    exact Filter.mem_of_superset (ht hU) (fun x hx => (hqg x) ▸ (show q (l x) ∈ U from hx))
  · have h (x : T) : x - l (q x) ∈ I := by
      refine hu.induction_on (p := fun y => y - l (q y) ∈ I) x
        ((hcl I).preimage (continuous_id.sub (hl.comp hq))) ?_
      intro y
      have hm : y - g (q (u y)) ∈ RingHom.ker (q.comp u).toRingHom := by
        rw [RingHom.mem_ker,map_sub]
        exact sub_eq_zero.mpr (hqg _).symm
      change u y - u (g (q (u y))) ∈ I
      rw [← map_sub]
      exact Ideal.mem_map_of_mem u.toRingHom hm
    intro x hx
    have he : q x = 0 := RingHom.mem_ker.mp hx
    change x ∈ I
    simpa [he] using h x

end Dense

variable (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K]
    [CompleteSpace K] (B : Type) [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [T2Space B] [CompleteSpace B]
    [Algebra K B] [ContinuousSMul K B] [Module.Finite K B]

def discX : Disc K := ⟨MvPowerSeries.X 0,isRestricted_X _ _⟩

omit [CompleteSpace K] in
theorem disc_dense : DenseRange (Polynomial.aeval (R := K) (discX K)) := by
  let c := fun _ : Fin 1 => (1 : ℝ)
  intro x
  refine closure_mono ?_ (denseRange_polynomialToRestricted (R := K) (c := c) x)
  rintro _ ⟨p,rfl⟩
  induction p using MvPolynomial.induction_on with
  | C r =>
    exact ⟨Polynomial.C r, (Polynomial.aeval_C _ r).trans
      ((polynomialToRestricted c).commutes r).symm⟩
  | add p q hp hq =>
    obtain ⟨a,ha⟩ := hp
    obtain ⟨b,hb⟩ := hq
    exact ⟨a+b,by rw [map_add,ha,hb,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨a,ha⟩ := hp
    have hi : i = 0 := Subsingleton.elim ..
    exact ⟨a * Polynomial.X,by rw [map_mul,ha,aeval_X,map_mul,hi,polynomialToRestricted_X]; rfl⟩

omit [IsUniformAddGroup B] [CompleteSpace B] [T2Space B] [CompleteSpace K] in
theorem bounded_generator [PerfectField K] [IsReduced B] :
    ∃ x : B, IsPowerBounded x ∧ Function.Surjective (Polynomial.aeval (R := K) x) := by
  obtain ⟨x,hx⟩ := monogenic K B
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := K)
  have ht := (IsPseudoUniformizer.map (continuous_algebraMap K B) hπ).isTopologicallyNilpotent.mul_const x
  rw [zero_mul] at ht
  obtain ⟨n,hn⟩ := (ht.eventually_mem ((isOpen_powerBoundedSubring B).mem_nhds (zero_mem _))).exists
  let c := π ^ n
  let d := (hπ.isUnit.pow n).unit
  let y := algebraMap K B c * x
  have hy : IsPowerBounded y := by
    rw [show y = _ from congrArg (· * x) (map_pow (algebraMap K B) π n)]
    exact mem_powerBoundedSubring.mp hn
  let s := Polynomial.aeval (R := K) (Polynomial.C (↑d⁻¹ : K) * Polynomial.X)
  have he : (Polynomial.aeval y).comp s = Polynomial.aeval x := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply, show s Polynomial.X = _ from Polynomial.aeval_X _, map_mul,
      Polynomial.aeval_C, Polynomial.aeval_X, Polynomial.aeval_X]
    change algebraMap K B (↑d⁻¹ : K) * (algebraMap K B (d : K) * x) = x
    rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
  refine ⟨y,hy,fun z => ?_⟩
  obtain ⟨p,hp⟩ := hx z
  exact ⟨s p,(DFunLike.congr_fun he p).trans hp⟩

/-- Any reduced finite algebra over an infinite perfect complete nonarchimedean
field is an open principal quotient of the unit disc. -/
theorem disc_presentation [PerfectField K] [IsReduced B] :
    ∃ (q : Disc K →+* B) (a : Disc K), IsOpenQuotientMap q ∧
      q.comp (algebraMap K _) = algebraMap K B ∧ RingHom.ker q = Ideal.span {a} := by
  obtain ⟨x,hx,hg⟩ := bounded_generator K B
  let b : Fin 1 → B := fun _ => x
  have hb : ∀ i, IsPowerBounded (b i) := fun _ => hx
  have hK := continuous_algebraMap K B
  let q : Disc K →ₐ[K] B :=
    { restrictedLift hK hb with commutes' := restrictedLift_algebraMap hK hb }
  let u := Polynomial.aeval (R := K) (discX K)
  have he : q.comp u = Polynomial.aeval x := by
    apply Polynomial.algHom_ext
    rw [AlgHom.comp_apply,show u Polynomial.X = discX K from Polynomial.aeval_X _,
      Polynomial.aeval_X]
    exact restrictedLift_X hK hb 0
  obtain ⟨ho,hker⟩ := present_of_dense u (disc_dense K) q (continuous_restrictedLift hK hb)
    (he.symm ▸ hg) (fun I => inferInstance)
  obtain ⟨a, ha⟩ := (IsPrincipalIdealRing.principal (RingHom.ker (q.comp u).toRingHom)).principal
  refine ⟨q.toRingHom,u a,ho,RingHom.ext q.commutes,?_⟩
  rw [hker,ha,Ideal.map_span,Set.image_singleton]
  rfl

end LocalPerfectoid.ScottishBook.Quot32
