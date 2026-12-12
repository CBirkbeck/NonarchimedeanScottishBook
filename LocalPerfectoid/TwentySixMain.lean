module

public import LocalPerfectoid.TwentySixPerfectoid
public import LocalPerfectoid.TwentySixField
public import LocalPerfectoid.TwentySixLift
public import LocalPerfectoid.TwentySixSections
public import LocalPerfectoid.TwentySixSheaf
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Spectral

@[expose] public section

open CategoryTheory TopologicalSpace TauCeti
namespace ScottishTwentySix

universe u
noncomputable section

/-!
# Problem 26. Failure of the cohomological affinoid criterion

We use the ordinary analytic structure sheaf and the site of all opens.
Our example is quasi-compact, quasi-separated and not affinoid. Every
quasi-coherent module is flasque. In particular all locally finitely
presented modules, hence all coherent modules, are acyclic.
-/

/-- A perfectoid affinoid is in particular an affinoid adic space. -/
theorem IsPerfectoidAffinoid.isAffinoid {p : ℕ} {X : PreAdicSpace.{u}}
    (hX : IsPerfectoidAffinoid p X) : X.isAffinoid := by
  obtain ⟨A, _, _, _, _, _, _, _, _, S, _, P, hP, e⟩ := hX
  exact (PreAdicSpace.isAffinoid_iff_exists_complete X).mpr
    ⟨A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, S, P, hP, e⟩

/-- The ordinary sheaf of analytic rings, forgetting commutativity only
for the input type of Mathlib's category of sheaves of modules. -/
abbrev analyticRing (X : AdicSpace.{u}) : TopCat.Sheaf RingCat.{u} X.obj.toTopCat :=
  (sheafCompose (Opens.grothendieckTopology X.obj.toTopCat)
    (forget₂ CommRingCat.{u} RingCat.{u})).obj (structureSheaf X.obj X.property)

/-- The abelian sheaf underlying a module over the analytic structure sheaf. -/
abbrev abelianSheaf {X : AdicSpace.{u}} (M : SheafOfModules.{u} (analyticRing X)) :
    TopCat.Sheaf AddCommGrpCat.{u} X.obj.toTopCat :=
  (SheafOfModules.toSheaf _).obj M

namespace Data
variable {K : Type u} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (d : Data K)

abbrev exampleSpace : AdicSpace.{u} := ⟨d.space, d.adic⟩

omit [CompleteSpace K] in
theorem spectral : SpectralSpace d.space := by
  have : CompactSpace d.locus := d.compact
  exact d.locus.isOpen.isOpenEmbedding_subtypeVal.spectralSpace

theorem open_in_affinoid (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] :
    ∃ Y : PreAdicSpace.{u}, IsPerfectoidAffinoid p Y ∧
      ∃ i : d.space ⟶ Y, PreAdicSpace.IsOpenImmersion i := by
  have : Perfectoid.IsPerfectoidTateRing p K := Perfectoid.IsPerfectoidTateRing.of_perfectRing
  exact ⟨_, isPerfectoidAffinoid_model p d.pod d.S d.pod_le (Data.sheaf _),
    (model d.pod d.S d.pod_le).ofRestrict d.locus.isOpenEmbedding, inferInstance⟩

theorem module_cohomology (M : SheafOfModules.{u} (analyticRing d.exampleSpace))
    (h : M.IsQuasicoherent) :
    (abelianSheaf M).IsFlasque ∧
    ∀ n : ℕ, Subsingleton (Sheaf.H.{u} (abelianSheaf M) (n + 1)) ∧
    ∀ U : Opens d.space, Subsingleton (Sheaf.H'.{u} (abelianSheaf M) (n + 1) U) := by
  have : IrreducibleSpace d.space := d.irreducible
  have hr := quasicoherent_restrictions (structureSheaf d.space d.adic) d.restriction_iso M
  exact ⟨flasque_local _ hr, fun n ↦ ⟨acyclic_local _ hr n, acyclic_open_local _ hr n⟩⟩

end Data

/-- Strong form. The space is spectral and open in an affinoid perfectoid
space, and all quasi-coherent modules have vanishing positive cohomology
on every open. Non-affinoidness refers to all Huber pairs. -/
theorem exists_quasicoherent :
    ∃ X : AdicSpace.{0}, IsPerfectoidSpace 2 X.obj ∧
      CompactSpace X.obj ∧ SpectralSpace X.obj ∧ IrreducibleSpace X.obj ∧
      ¬ X.obj.isAffinoid ∧
      (∃ Y : PreAdicSpace.{0}, IsPerfectoidAffinoid 2 Y ∧
        ∃ i : X.obj ⟶ Y, PreAdicSpace.IsOpenImmersion i) ∧
      ∀ M : SheafOfModules.{0} (analyticRing X), M.IsQuasicoherent →
        (abelianSheaf M).IsFlasque ∧
        ∀ n : ℕ, Subsingleton (Sheaf.H.{0} (abelianSheaf M) (n + 1)) ∧
        ∀ U : Opens X.obj, Subsingleton (Sheaf.H'.{0} (abelianSheaf M) (n + 1) U) := by
  obtain ⟨K, _, _, _, _, _, f, hf⟩ := exists_field
  obtain ⟨d⟩ := data_of_embedding f hf
  exact ⟨d.exampleSpace, d.perfectoid 2, d.compact, d.spectral, d.irreducible,
    d.not_affinoid, d.open_in_affinoid 2, d.module_cohomology⟩

end
end ScottishTwentySix

namespace ScottishBookQuestions
open ScottishTwentySix

/-- Problem 26 in a stronger form, asking for acyclicity of every locally
finitely presented module on a quasi-compact perfectoid space that is not
affinoid. -/
def Question26 : Prop :=
  ∃ (p : ℕ) (X : AdicSpace.{0}), IsPerfectoidSpace p X.obj ∧
    CompactSpace X.obj ∧ ¬ X.obj.isAffinoid ∧
    ∀ M : SheafOfModules.{0} (analyticRing X), M.IsFinitePresentation →
      ∀ n : ℕ, Subsingleton (Sheaf.H.{0} (abelianSheaf M) (n + 1))

theorem question26 : Question26 := by
  obtain ⟨X, hp, hc, _, _, hn, _, h⟩ := exists_quasicoherent
  exact ⟨2, X, hp, hc, hn, fun M _ n ↦ ((h M inferInstance).2 n).1⟩

end ScottishBookQuestions
