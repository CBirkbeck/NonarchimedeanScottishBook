module
public import LocalPerfectoid.Questions.Q16.LeastAtlas
public import LocalPerfectoid.Questions.Q16.OrbitColimit

/-! # Kernel intersections on a fixed atlas -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Orbit
open CategoryTheory Opposite Site

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C}
    {X Y : Sheaf J (Type 1)} {ι : Type} {A : ι → C} {v : ∀ i, represent J (A i) ⟶ X}

theorem Lifts.post_epi (L : Lifts A v) (q : X ⟶ Y) [Epi q] :
    Lifts A (fun i ↦ v i ≫ q) := by
  intro U a
  let R : Sieve U := {
    arrows := fun V f ↦ ∃ i, ∃ b : V ⟶ A i, sectionMap J f ≫ a = sectionMap J b ≫ v i ≫ q
    downward_closed := by
      rintro V W f ⟨i, b, hb⟩ g
      exact ⟨i, g ≫ b, by rw [← section_comp_assoc, ← section_comp_assoc, hb]⟩ }
  have : Presheaf.IsLocallySurjective J q.hom :=
    (Sheaf.isLocallySurjective_iff_epi _).mpr inferInstance
  refine ⟨R, ?_, fun _ _ h ↦ h⟩
  refine J.transitive (Presheaf.imageSieve_mem J q.hom (value a)) R ?_
  rintro V f ⟨x, hx⟩
  let b : represent J V ⟶ X := value.symm x
  have hb : b ≫ q = sectionMap J f ≫ a := by
    apply value.injective
    rw [post, value_comp, show value b = x from value.apply_symm_apply _]
    exact hx
  obtain ⟨S, hS, H⟩ := L V b
  refine J.superset_covering ?_ hS
  intro W g hg
  obtain ⟨i, k, hk⟩ := H W g hg
  exact ⟨i, k, by rw [← section_comp_assoc, ← hb, ← Category.assoc, hk, Category.assoc]⟩

variable {G : Type} [Group G] {U V Z : C}

theorem Least.pair (D : Sheaf J (Type 1) → Prop) (ρ : G →* End X)
    (u : represent J U ⟶ X) (w : represent J V ⟶ X) (s : Z ⟶ U) (t : Z ⟶ V) :
    (Response.taut (D := D) (ρ := ρ) (value u)).res s = (Response.taut (value w)).res t ↔
      sectionMap J s ≫ u ≫ Least.π D ρ = sectionMap J t ≫ w ≫ Least.π D ρ := by
  have ht {B : C} (e : represent J B ⟶ X) (a : Z ⟶ B) :
      (Response.taut (D := D) (ρ := ρ) (value e)).res a =
        Response.taut (value (sectionMap J a ≫ e)) := by
    ext f
    rw [value_comp]
    exact (f.map.hom.naturality_apply a.op _).symm
  rw [ht, ht, Response.kernel, ← Category.assoc, ← Category.assoc, ← value.injective.eq_iff,
    post _ (Least.π D ρ), post _ (Least.π D ρ), Least.eq_iff]
  rfl

end ScottishSixteen.Support.Orbit

namespace ScottishSixteen.Support.Perf
open CategoryTheory Site Orbit

variable {p : ℕ} [Fact p.Prime] {G : Type} [Group G] {ι : Type} {A : ι → Aff p}

/-- The least relation on the given atlas is the intersection of all
invariant kernels. Its representability is a sufficient condition. -/
theorem Etale.least_fixed {X : Sheaf (proTopology p) (Type 1)} (ρ : G →* End X)
    (v : ∀ i, pRep p (A i) ⟶ X) [EffectiveEpiFamily (fun i ↦ pRep p (A i)) v]
    (h : ∀ i j, ResponseRelation (Response.taut (D := Etale.Diamond) (ρ := ρ) (value (v i)))
      (Response.taut (value (v j)))) :
    Etale.Diamond (Least.space Etale.Diamond ρ) := by
  refine ⟨ι, A, _, ((Etale.lifts v).post_epi (Least.π Etale.Diamond ρ)).effective, fun i j ↦ ?_⟩
  simpa only [ResponseRelation, Etale.Kernel, pMap, Least.pair] using h i j

theorem least_fixed {X : Sheaf (vTopology p) (Type 1)} (ρ : G →* End X)
    (v : ∀ i, vRep p (A i) ⟶ X) (hv : Perf.Covers A v)
    (h : ∀ i j, ResponseRelation (Response.taut (D := Diamond) (ρ := ρ) (value (v i)))
      (Response.taut (value (v j)))) :
    Diamond (Least.space Diamond ρ) := by
  refine ⟨ι, A, _, (covers_iff_lifts _).mpr
    (((covers_iff_lifts v).mp hv).post_epi (Least.π Diamond ρ)), fun i j ↦ ?_⟩
  simpa only [ResponseRelation, DiamondRelation, vMap, Least.pair] using h i j

end ScottishSixteen.Support.Perf
end
