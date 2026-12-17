module
public import LocalPerfectoid.Questions.Q16.OrbitCharts
public import LocalPerfectoid.Questions.Q16.LocalAtlas

/-! # Coverage via translates of local sections -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {G : Type} [Group G] {X : Sheaf J (Type 1)} {ρ : G →* End X}
    {ι : Type} {A : ι → C} (s : ∀ i, Chart ρ (A i))

/-- Any sieve containing all local hits of a section by the charts covers.
This tests only sections of the original sheaf. -/
def Covers : Prop :=
  ∀ (U : C) (x : X.obj.obj (op U)) (S : Sieve U),
    (∀ (V : C) (f : V ⟶ U) i (u : V ⟶ A i) (hu : (s i).sieve u),
      translates ρ (X.obj.map f.op x) ((s i).x u hu) ∈ J V → S f) → S ∈ J U

theorem covers_iff : Covers s ↔ Lifts A (fun i ↦ (s i).arrow) := by
  constructor
  · intro hc U a
    let R : Sieve U := {
      arrows _ f := ∃ i, ∃ g, sectionMap J f ≫ a = sectionMap J g ≫ (s i).arrow
      downward_closed := by
        rintro V W f ⟨i, g, hg⟩ k
        refine ⟨i, k ≫ g, ?_⟩
        rw [← section_comp_assoc, hg, section_comp_assoc] }
    refine ⟨R, ?_, fun _ _ h ↦ h⟩
    have : Presheaf.IsLocallySurjective J (π ρ).hom :=
      (Sheaf.isLocallySurjective_iff_epi (π ρ)).mpr inferInstance
    refine J.transitive (Presheaf.imageSieve_mem J (π ρ).hom (value a)) _ ?_
    intro V f hf
    obtain ⟨x, hx⟩ := hf
    apply hc V x
    intro W k i u hu he
    refine ⟨i, u, value.injective ?_⟩
    rw [value_comp, value_comp, Chart.value_arrow, (s i).res u hu, op_comp,
      Functor.map_comp, ConcreteCategory.comp_apply, ← hx, ← (π ρ).hom.naturality_apply]
    exact (eq_iff ρ _ _).mpr he
  · intro L U x S hS
    let a : represent J U ⟶ space ρ := value.symm ((π ρ).hom.app _ x)
    obtain ⟨R, hR, H⟩ := L U a
    refine J.transitive hR _ ?_
    intro V f hf
    obtain ⟨i, u, hu⟩ := H V f hf
    refine J.superset_covering ?_ (J.pullback_stable u (s i).cover)
    intro W k hk
    apply hS W (k ≫ f) i (k ≫ u) hk
    rw [← eq_iff, (π ρ).hom.naturality_apply, ← (s i).res _ hk]
    have he := congrArg (fun m ↦ value (sectionMap J k ≫ m)) hu
    rw [section_comp_assoc, section_comp_assoc, value_comp, value_comp, Chart.value_arrow,
      show value a = _ from value.apply_symm_apply _] at he
    exact he

theorem Covers.effective (h : Covers s) :
    EffectiveEpiFamily (fun i ↦ represent J (A i)) (fun i ↦ (s i).arrow) :=
  ((covers_iff s).mp h).effective

end ScottishSixteen.Support.Orbit
end
