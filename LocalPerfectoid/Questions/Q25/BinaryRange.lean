module
public import LocalPerfectoid.Questions.Q25.OpenPair
public import LocalPerfectoid.Questions.Q25.SquareHom

/-! # Composing and cancelling squares of open subsets -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local Descent

set_option maxHeartbeats 2200000

namespace Binary

variable {X Y Z W U V A B C D : PreAdicSpace.{0}}

theorem nested (h : X ⟶ Y) (a : A ⟶ Y) (p : B ⟶ A) (u : U ⟶ X) (m : W ⟶ U)
    (f : U ⟶ A) [IsOpenImmersion u] [IsOpenImmersion a]
    (ha : Set.range u.base = h.base ⁻¹' Set.range a.base) (hf : f ≫ a = u ≫ h) :
    Set.range m.base = f.base ⁻¹' Set.range p.base ↔
      Set.range (m ≫ u).base = h.base ⁻¹' Set.range (p ≫ a).base := by
  have e (x : U) : a.base (f.base x) = h.base (u.base x) := congrArg (fun q ↦ q.base x) hf
  have ec (x : U) : u.base x ∈ Set.range (m ≫ u).base ↔ x ∈ Set.range m.base :=
    ⟨fun ⟨y,hy⟩ ↦ ⟨y,u.isOpenEmbedding.injective hy⟩,by rintro ⟨z,rfl⟩;exact ⟨z,rfl⟩⟩
  have ed (x : U) : u.base x ∈ h.base ⁻¹' Set.range (p ≫ a).base ↔
      x ∈ f.base ⁻¹' Set.range p.base :=
    ⟨fun ⟨y,hy⟩ ↦ ⟨y,a.isOpenEmbedding.injective (hy.trans (e x).symm)⟩,
      fun ⟨z,hz⟩ ↦ ⟨z,(congrArg a.base hz).trans (e x)⟩⟩
  constructor
  · intro H
    apply Set.Subset.antisymm
    · rintro _ ⟨x,rfl⟩
      exact (ed _).mpr (H ▸ Set.mem_range_self x)
    intro x hx
    have hr : x ∈ Set.range u.base := by
      rw [ha]
      obtain ⟨z,hz⟩ := hx
      exact ⟨p.base z,hz⟩
    obtain ⟨y,rfl⟩ := hr
    rw [ec,H]
    exact (ed y).mp hx
  intro H
  ext x
  rw [←ec,←ed,H]

theorem union_range (h : X ⟶ Y) (a : A ⟶ Y) (l : B ⟶ A) (r : C ⟶ A)
    (u : U ⟶ X) (v : V ⟶ X)
    (hu : Set.range u.base = h.base ⁻¹' Set.range (l ≫ a).base)
    (hv : Set.range v.base = h.base ⁻¹' Set.range (r ≫ a).base)
    (hc : ∀ x : A, x ∈ Set.range l.base ∨ x ∈ Set.range r.base) :
    Set.range u.base ∪ Set.range v.base = h.base ⁻¹' Set.range a.base := by
  rw [hu,hv,←Set.preimage_union]
  congr 1
  ext y
  constructor
  · rintro (⟨z,rfl⟩ | ⟨z,rfl⟩)
    · exact ⟨l.base z,rfl⟩
    exact ⟨r.base z,rfl⟩
  rintro ⟨z,rfl⟩
  rcases hc z with ⟨b,rfl⟩ | ⟨c,rfl⟩
  · exact Or.inl ⟨b,rfl⟩
  exact Or.inr ⟨c,rfl⟩

theorem inter_range (a : A ⟶ Y) (l : B ⟶ A) (r : C ⟶ A) (p : D ⟶ B)
    [IsOpenImmersion a] (hd : Set.range (p ≫ l).base = Set.range l.base ∩ Set.range r.base) :
    Set.range ((p ≫ l) ≫ a).base = Set.range (l ≫ a).base ∩ Set.range (r ≫ a).base := by
  change Set.range (a.base ∘ (p ≫ l).base) =
    Set.range (a.base ∘ l.base) ∩ Set.range (a.base ∘ r.base)
  rw [Set.range_comp,Set.range_comp,Set.range_comp,hd,
    Set.image_inter a.isOpenEmbedding.injective]

end Binary

end ScottishTwentyFive.Eventual.Rigid
end
