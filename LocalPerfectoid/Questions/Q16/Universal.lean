module

public import LocalPerfectoid.Questions.Q16.Quotient

/-! # An effective gluing as the ambient quotient of an interchange -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support

open CategoryTheory

variable {C : Type*} [Category* C] {A B E X : C} {T : Set ℕ → C}
    {c : ∀ S, T S ⟶ B} {I : Sys}

theorem Sheets.interchange (Q : Sheets c I)
    {j k : E ⟶ A} {l r : A ⟶ X} (po : IsPushout j k l r)
    {σ : X ⟶ X} (hl : l ≫ σ = r) (hr : r ≫ σ = l)
    (a b : B ⟶ A) (u : A ⟶ Q.Q) (ha : a ≫ u = Q.left) (hb : b ≫ u = Q.right)
    (he : ∀ {Y : C} (f g : A ⟶ Y), a ≫ f = a ≫ g → b ≫ f = b ≫ g → f = g)
    (hs : ∀ {Y : C} (f : A ⟶ Y), j ≫ f = k ≫ f ↔ I ⊆ agreement c (a ≫ f) (b ≫ f)) :
    ∃ q : X ⟶ Q.Q, UniversalQuotient (fun _ ↦ True) σ q ∧
      (a ≫ l) ≫ q = Q.left ∧ (b ≫ l) ≫ q = Q.right := by
  have hu : j ≫ u = k ≫ u := (hs u).mpr (by rw [ha, hb, Q.kernel])
  let q := po.desc u u hu
  have hq : l ≫ q = u := po.inl_desc _ _ _
  have hq' : r ≫ q = u := po.inr_desc _ _ _
  refine ⟨q, ⟨?_, ?_⟩, by rw [Category.assoc, hq, ha], by rw [Category.assoc, hq, hb]⟩
  · exact po.hom_ext (by rw [← Category.assoc, hl, hq', hq]) (by rw [← Category.assoc, hr, hq, hq'])
  intro Y _ f hf
  have e : r ≫ f = l ≫ f := by rw [← hl, Category.assoc, hf]
  have h : j ≫ l ≫ f = k ≫ l ≫ f := by rw [← Category.assoc, po.w, Category.assoc, e]
  obtain ⟨g, ⟨hg, hg'⟩, uniq⟩ := Q.extend _ _ ((hs _).mp h)
  have he' : u ≫ g = l ≫ f :=
    he _ _ (by rw [← Category.assoc, ha, hg]) (by rw [← Category.assoc, hb, hg'])
  refine ⟨g, po.hom_ext (by rw [← Category.assoc, hq, he'])
    (by rw [← Category.assoc, hq', he', e]), ?_⟩
  intro w hw
  apply uniq
  have hew : u ≫ w = l ≫ f := by rw [← hq, Category.assoc, hw]
  exact ⟨by rw [← ha, Category.assoc, hew], by rw [← hb, Category.assoc, hew]⟩

end ScottishSixteen.Support
end
