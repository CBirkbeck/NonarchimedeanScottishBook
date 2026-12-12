import LocalPerfectoid.AdicTowerGap
import LocalPerfectoid.FibreStableResults
import LocalPerfectoid.ScottishBook

/-!
# Perfectoid neighbourhoods on a principal Zariski open

The covering charts are the rational opens |πⁿ| ≤ |t|. Every point on
the principal open lies in such a chart, even for valuations of higher rank.
The models are isomorphisms of restricted pre-adic spaces.
-/

open CategoryTheory TopologicalSpace
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition
  TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.Sparse LocalPerfectoid.Fibres

namespace LocalPerfectoid.ScottishBook

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
  [IsTopologicalRing A] [IsTateRing A]

/-- The principal open D(t), defined by the support of each valuation. -/
def nonvanishing (t : A) : Set ↥(spa (powerBoundedSubring A)) :=
  {v | t ∉ v.val.supp}

/-- Every point of the principal open has an ambient rational neighbourhood
contained in that open and isomorphic to a nonempty perfectoid affinoid. -/
def PerfectoidOn (p : ℕ) (P : PairOfDefinition A) (t : A) : Prop :=
  let B := powerBoundedSubring A
  let X := presentationLimitPreAdicSpace P B
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring
  PreAdicSpace.isPreAdic X ∧
  ∀ v ∈ nonvanishing t, ∃ U ∈ spaRationalOpens B,
    v ∈ U ∧ (U : Set ↥(spa B)) ⊆ nonvanishing t ∧
    HasPerfectoidModel p (X.restrict (Opens.isOpenEmbedding (X := X.toTopCat) U))

omit [IsUniformAddGroup A] in
theorem PerfectoidOn.isOpen {p : ℕ} {P : PairOfDefinition A} {t : A}
    (h : PerfectoidOn p P t) : IsOpen (nonvanishing t) := by
  refine isOpen_iff_forall_mem_open.mpr ?_
  intro v hv
  obtain ⟨U,_,hu,hsub,_⟩ := h.2 v hv
  exact ⟨U,hsub,U.isOpen,hu⟩

theorem perfectoidOn_of_charts {p : ℕ} [Fact p.Prime] [CharP A p]
    (P : PairOfDefinition A) (t : A)
    (h : ∀ c : RationalChart A, IsUnit (c.ι P t) → c.Perfectoid P p) :
    PerfectoidOn p P t := by
  let Ap := powerBoundedSubring A
  refine ⟨isPreAdic_presentationLimitPreAdicSpace P Ap
    (isRingOfIntegralElements_powerBoundedSubring A).isPowerBounded_of_mem
    P.le_powerBoundedSubring,?_⟩
  intro v hv
  obtain ⟨w,hw⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n,hn⟩ := ((mem_spa_iff _ _).mp v.property).1.exists_pow_vlt_of_isTopologicallyNilpotent
    hw.isTopologicallyNilpotent (show t ∉ v.val.supp from hv)
  let L : Finset A := {w^n}
  have hL : Ideal.span (L : Set A) = ⊤ := by
    rw [show (L : Set A) = {w^n} from Finset.coe_singleton _]
    exact Ideal.span_singleton_eq_top.mpr (hw.isUnit.pow _)
  let c : RationalChart A := ⟨t,L,hL⟩
  have hU : v ∈ spaBasicOpen Ap L t := by
    let := v.val.toValuativeRel
    refine mem_spaBasicOpen.mpr ((mem_rationalSubset_iff _ _ _ _).mpr
      ⟨v.property,?_,fun hx => hv ((mem_supp_iff _ _).mpr hx)⟩)
    intro a ha
    have ha' : a = w^n := Finset.mem_singleton.mp ha
    subst a
    exact hn.vle
  refine ⟨spaBasicOpen Ap L t, spaBasicOpen_mem_spaRationalOpens (by simp [hL]),hU,?_,?_⟩
  · intro x hx h0
    exact ((mem_rationalSubset_iff _ _ _ _).mp (mem_spaBasicOpen.mp hx)).2.2
      ((mem_supp_iff _ _).mp h0)
  · exact model_of_ratLoc Fact.out P L t hL (c.hden P) (h c (c.isUnit_ι P)) v hU

/-- A sheafy stably uniform Tate domain with a dense perfectoid principal
open and with no perfectoid structure on the given topological ring. -/
def DensePerfectoidOpen (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R),
    IsStablyUniform R ∧ IsUniform R ∧ IsSheafyRing R ∧
    (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    ∃ t : R, t ≠ 0 ∧ IsOpen (nonvanishing t) ∧ Dense (nonvanishing t) ∧
      (∃ z : spa (powerBoundedSubring R), (nonvanishing t)ᶜ = {z}) ∧
      ∀ P : PairOfDefinition R, PerfectoidOn p P t

/-- Removing a single Zariski closed point gives a dense open with
a perfectoid rational atlas. This does not force the ambient ring to be
perfectoid, even for a stably uniform domain. -/
theorem problem4 (p : ℕ) [Fact p.Prime] (hp : Odd p) : DensePerfectoidOpen p := by
  obtain ⟨K,_,_,_,_⟩ := exists_scalar_field p
  obtain ⟨F,_,_,_,⟨g⟩⟩ := GaussMap.exists_complete K ℚ
  have : CharP F p := charP_of_injective_ringHom g.C.injective p
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  let _ := tate g (Allowed p)
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have h := stable g p
  have hn := not_perfectoid g hp
  have ha (P : PairOfDefinition (B g p)) : PerfectoidOn p P (T g p) :=
    perfectoidOn_of_charts P _ (fun c => perfectoid_away g c P)
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := B g p)
  refine ⟨B g p,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    h,IsStablyUniform.isUniform,isSheafyRing_of_isStablyUniform,⟨_,(zeroPt g p).property⟩,?_,
    T g p,T_ne_zero g p,(ha P).isOpen,dense_T g p,⟨zeroPt g p,?_⟩,ha⟩
  · rintro ⟨q,hq,hperf⟩
    exact hn ((perfectoid_prime_eq (B g p) p hq).symm ▸ hperf)
  · ext v
    change (¬ T g p ∉ v.val.supp) ↔ v = zeroPt g p
    rw [not_not]
    exact ⟨eq_zeroPt g v,fun he => he.symm ▸ zeroPt_T g p⟩

theorem problem4_three : DensePerfectoidOpen 3 := problem4 3 (by decide)

end LocalPerfectoid.ScottishBook
