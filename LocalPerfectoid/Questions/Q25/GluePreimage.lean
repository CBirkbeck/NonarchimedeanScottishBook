module
public import LocalPerfectoid.Questions.Q25.BinaryRange

/-! # Geometric gluing over a binary cover -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local Descent

set_option maxHeartbeats 2200000

namespace Binary

variable {X Y Z W U V A B C D : PreAdicSpace.{0}}

/-- An affinoid model with the right two open restrictions represents the
full preimage. The comparison is over the given base morphism. -/
theorem glue_preimage (h : X ⟶ Y) (a : A ⟶ Y) (l : B ⟶ A) (r : C ⟶ A) (p : D ⟶ B)
    (u : U ⟶ X) (v : V ⟶ X) (m : W ⟶ U) (n : W ⟶ V)
    (f : U ⟶ B) (g : V ⟶ C) (e : Z ⟶ A) (i : U ⟶ Z) (j : V ⟶ Z)
    [IsOpenImmersion a] [IsOpenImmersion l] [IsOpenImmersion u] [IsOpenImmersion v]
    [IsOpenImmersion m] [IsOpenImmersion i] [IsOpenImmersion j]
    (hX : isSheafy X) (hZ : isSheafy Z)
    (hc : ∀ x : A, x ∈ Set.range l.base ∨ x ∈ Set.range r.base)
    (hd : Set.range (p ≫ l).base = Set.range l.base ∩ Set.range r.base)
    (hu : Set.range u.base = h.base ⁻¹' Set.range (l ≫ a).base)
    (hv : Set.range v.base = h.base ⁻¹' Set.range (r ≫ a).base)
    (hw : Set.range (m ≫ u).base = h.base ⁻¹' Set.range ((p ≫ l) ≫ a).base)
    (hm : m ≫ u = n ≫ v) (hn : m ≫ i = n ≫ j)
    (hf : f ≫ l ≫ a = u ≫ h) (hg : g ≫ r ≫ a = v ≫ h)
    (hi : Set.range i.base = e.base ⁻¹' Set.range l.base)
    (hj : Set.range j.base = e.base ⁻¹' Set.range r.base)
    (hei : f ≫ l = i ≫ e) (hej : g ≫ r = j ≫ e) :
    ∃ k : Z ⟶ X, IsOpenImmersion k ∧ Set.range k.base = h.base ⁻¹' Set.range a.base ∧
      e ≫ a = k ≫ h := by
  have hz (z : Z) : z ∈ Set.range i.base ∨ z ∈ Set.range j.base := by
    rw [hi,hj]
    exact hc (e.base z)
  have hl : Set.range m.base = f.base ⁻¹' Set.range p.base := by
    apply (nested h (l ≫ a) p u m f hu hf).mpr
    rwa [Category.assoc] at hw
  have hx : Set.range u.base ∩ Set.range v.base ⊆ Set.range (m ≫ u).base := by
    rw [hu,hv,hw,inter_range a l r p hd,Set.preimage_inter]
  have hz' : Set.range i.base ∩ Set.range j.base ⊆ Set.range (m ≫ i).base := by
    rw [(nested e l p i m f hi hei).mp hl,hi,hj,hd,Set.preimage_inter]
  obtain ⟨k,hk,ki,kj,hr⟩ := pair_open i j u v hZ hX hz fun x y ↦
    ⟨pair_agree i j u v m n hn hm hz' x y,pair_agree u v i j m n hm hn hx x y⟩
  refine ⟨k,hk,hr.trans (union_range h a l r u v hu hv hc),pair_ext i j hZ hz ?_ ?_⟩
  · rw [←Category.assoc,←hei,Category.assoc,hf,←Category.assoc,ki]
  rw [←Category.assoc,←hej,Category.assoc,hg,←Category.assoc,kj]

end Binary

end ScottishTwentyFive.Eventual.Rigid
end
