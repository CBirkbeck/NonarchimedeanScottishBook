import LocalPerfectoid.FibreStable
import LocalPerfectoid.AdicFibreResidue
import LocalPerfectoid.StableDescent
import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Support

/-!
# Scottish Book 6 and the stable uniformity test in 21

One complete stably uniform Tate domain witnesses both failures. In the
splitting obstruction only the retraction and scalar multiplication laws
are needed. Even additivity and continuity may be dropped. The field test
uses completions at all continuous valuations. It includes all points of
the adic spectrum, including valuations of higher rank.
-/

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum
open LocalPerfectoid.Sparse LocalPerfectoid.Fibres

namespace LocalPerfectoid.ScottishBook

universe u

/-- Even the scalar law and retraction law alone are impossible over a
perfectoid Tate ring, at any prime. -/
def NoPerfectoidSplitting (R : Type) [CommRing R] : Prop :=
  ∀ (E : Type u) [CommRing E] [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
    [IsTateRing E] [CompleteSpace E] [T2Space E] (q : ℕ) [Fact q.Prime] [IsPerfectoidTateRing q E]
    (f : R →+* E) (s : E → R),
    (∀ b, s (f b) = b) → (∀ b y, s (f b * y) = b * s y) → False

/-- In particular this rules out a continuous linear retraction of a continuous
algebra map to any perfectoid Tate ring. -/
theorem NoPerfectoidSplitting.no_banach_split {R : Type} [CommRing R] [TopologicalSpace R]
    (h : NoPerfectoidSplitting.{u} R) (E : Type u) [CommRing E] [UniformSpace E]
    [IsUniformAddGroup E] [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E]
    (q : ℕ) [Fact q.Prime] [IsPerfectoidTateRing q E] [Algebra R E]
    (s : E →L[R] R) (hs : Function.LeftInverse s (algebraMap R E)) : False :=
  h E q (algebraMap R E) s hs (fun b y => by rw [← Algebra.smul_def,map_smul,smul_eq_mul])

theorem gauss_no_perfectoid_split {K F : Type} [NontriviallyNormedField K]
    [NontriviallyNormedField F] (g : GaussMap K ℚ F) {p : ℕ} [Fact p.Prime]
    [CharP F p] (hp : Odd p) : NoPerfectoidSplitting.{u} (B g p) := by
  intro E _ _ _ _ _ _ _ q hq he f s hs hl
  have : Nontrivial E := (Function.LeftInverse.injective hs).nontrivial
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  have := charP_of_map p f
  have : p = q := perfectoid_prime_eq E p hq.out
  subst q
  have : PerfectRing E p := IsPerfectoidTateRing.perfectRing
  exact no_split g hp f s hs hl

/-- No cover by perfectoid completed rational localisations, for any one
presentation and any index set in the base universe. -/
def NoPerfectoidCover (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R] [TopologicalSpace R]
    [IsTopologicalRing R] [IsTateRing R] : Prop :=
  ∀ (P : PairOfDefinition R) (ι : Type) (L : ι → Finset R) (d : ι → R),
    (∀ i, IsOpen (Ideal.span (L i : Set R) : Set R)) →
    (∀ i, ∃ h : P.HasDenominatorPower (L i) (d i) (Localization.Away (d i)),
      IsPerfectoidTateRing p (ratLoc P (L i) (d i) h)) →
    spa (powerBoundedSubring R) ≠ ⋃ i, rationalSubset (powerBoundedSubring R) (L i) (d i)

/-- The full field test and the two failures on the same ring. -/
def StableFieldExample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R),
    IsStablyUniform R ∧ IsUniform R ∧ IsSheafyRing R ∧
    (spa (powerBoundedSubring R)).Nonempty ∧
    (¬ ∃ q : ℕ, q.Prime ∧ IsPerfectoidTateRing q R) ∧
    NoPerfectoidCover p R ∧ NoPerfectoidSplitting.{u} R ∧
    ∀ (v : Spv R) (hv : v.IsContinuous),
      letI := (isAnalyticPoint_of_isTateRing v).isTateRing_residueFieldCompletion hv
      IsPerfectoidTateRing p (residueFieldValuation v).Completion

theorem problem6_and_21 (p : ℕ) [Fact p.Prime] (hp : Odd p) : StableFieldExample.{u} p := by
  obtain ⟨K,_,_,_,_⟩ := exists_scalar_field p
  obtain ⟨F,_,_,_,⟨g⟩⟩ := GaussMap.exists_complete K ℚ
  have : CharP F p := charP_of_injective_ringHom g.C.injective p
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  let _ := tate g (Allowed p)
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have h := stable g p
  have hn := not_perfectoid g hp
  have hd := isRingOfIntegralElements_powerBoundedSubring (B g p)
  refine ⟨B g p,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    h,IsStablyUniform.isUniform,isSheafyRing_of_isStablyUniform,?_,?_,?_,
    gauss_no_perfectoid_split g hp,gauss_perfectoid_residue g hp⟩
  · exact Set.ne_empty_iff_nonempty.mp fun he =>
      (not_subsingleton_iff_nontrivial.mpr (inferInstance : Nontrivial (B g p)))
        ((spa_eq_empty_iff_subsingleton _ hd).mp he)
  · rintro ⟨q,hq,hperf⟩
    exact hn ((perfectoid_prime_eq (B g p) p hq).symm ▸ hperf)
  · intro P ι L d hL hloc hcov
    exact hn (problem2_stably_uniform P hd P.le_powerBoundedSubring L d hL hloc hcov)

/-- A parameter-free example for 6 and the stable uniformity test in 21. -/
theorem problem6_and_21_three : StableFieldExample.{u} 3 :=
  problem6_and_21 3 (by decide)

end LocalPerfectoid.ScottishBook
