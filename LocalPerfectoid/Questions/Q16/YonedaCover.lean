module

public import LocalPerfectoid.Questions.Q16.Faithful

/-! # Covering an associated sheaf by its affine charts -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Site Set Opposite

variable {p : ℕ} [Fact p.Prime] {X Y : Aff p}

abbrev presheaf (p : ℕ) [Fact p.Prime] := (Aff p)ᵒᵖ ⥤ Type 1

theorem value_map {P : presheaf p} (e : rep X ⟶ P) (g : Y ⟶ X) :
    value (vMap p g ≫ (sheaf (vTopology p)).map e) =
      (toSheafify (vTopology p) P).app (op Y) (e.app _ ⟨g⟩) := by
  let J := vTopology p
  let t : (rep Y).obj (op Y) := ⟨𝟙 Y⟩
  let h := uliftYoneda.{1}.map g ≫ e
  have h₁ := ConcreteCategory.congr_hom (NatTrans.congr_app (toSheafify_naturality J h) (op Y)) t
  change (toSheafify J P).app (op Y) (e.app _ ⟨𝟙 Y ≫ g⟩) =
    value ((sheaf J).map h) at h₁
  dsimp only [h] at h₁
  rw [Category.id_comp, (sheaf J).map_comp] at h₁
  exact h₁.symm

theorem of_sections {P : presheaf p} {ι : Type} {A : ι → Aff p}
    (v : ∀ i, rep (A i) ⟶ P)
    (hv : ∀ (Z : Aff p) (x : P.obj (op Z)), ∃ i, ∃ g : Z ⟶ A i, (v i).app (op Z) ⟨g⟩ = x) :
    Covers A (fun i ↦ (sheaf (vTopology p)).map (v i)) := by
  intro W a
  obtain ⟨I, hI, Z, q, hq, hc⟩ := Site.finite_of_mem (underlying p)
    (Presheaf.imageSieve_mem (vTopology p) (toSheafify (vTopology p) P) (U := op W)
      (value (X := W) (Y := (sheaf (vTopology p)).obj P) a))
  refine ⟨I, hI, Z, q, ?_, hc⟩
  intro j
  obtain ⟨x, hx⟩ := hq j
  obtain ⟨i, g, rfl⟩ := hv (Z j) x
  refine ⟨i, g, value.injective ?_⟩
  rw [value_map, value_comp]
  exact hx.symm

theorem represented_self (X : Aff p) :
    Represented (𝟙 (vRep p X)) (𝟙 (vRep p X)) := by
  refine ⟨X.space, 𝟙 _, 𝟙 _, ?_, fun _ _ ↦ rfl, ?_⟩
  · intro z
    exact ⟨X, 𝟙 _, inferInstance, z, rfl⟩
  · intro W a b h
    rw [Category.comp_id, Category.comp_id] at h
    obtain rfl := vMap_injective h
    refine ⟨(Perf.forget p).map a, ⟨Category.comp_id _, Category.comp_id _⟩, ?_⟩
    exact fun g hg ↦ (Category.comp_id g).symm.trans hg.1

theorem hasPresentation_affinoid (X : Aff p) : HasPresentation (vRep p X) := by
  refine ⟨Unit, fun _ ↦ X, fun _ ↦ 𝟙 _, ?_, fun _ _ ↦ represented_self X⟩
  have h := of_sections (A := fun _ : Unit ↦ X) (fun _ ↦ 𝟙 (rep X))
    (fun _ x ↦ ⟨(), x.down, rfl⟩)
  simp only [CategoryTheory.Functor.map_id] at h
  exact h

theorem pushout_joint {A B C D : Type 1} {s : C ⟶ A} {t : C ⟶ B} {l : A ⟶ D} {r : B ⟶ D}
    (sq : IsPushout s t l r) (d : D) : (∃ a, l a = d) ∨ (∃ b, r b = d) := by
  by_contra! h
  let f : D ⟶ ULift.{1} Prop := TypeCat.ofHom fun x ↦ ⟨x = d⟩
  let g : D ⟶ ULift.{1} Prop := TypeCat.ofHom fun _ ↦ ⟨False⟩
  have hfg : f = g := by
    apply sq.hom_ext
    · apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      exact eq_false (h.1 x)
    · apply ConcreteCategory.hom_ext
      intro x
      apply ULift.ext
      exact eq_false (h.2 x)
  exact (congrArg ULift.down (ConcreteCategory.congr_hom hfg d)).mp rfl

variable (p) (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    (I : Sys) (hI : SupportIdeal I)

theorem gluing_cover :
    Covers (fun _ : Bool ↦ profinite p F K) (fun b ↦ if b then (vGluing p F I hI).right
      else (vGluing p F I hI).left) := by
  let e := (Site.sub (inc p F) I).ι
  let v (b : Bool) := if b then pushout.inr e e else pushout.inl e e
  have hv (Z : Aff p) (x : (pushout e e).obj (op Z)) :
      ∃ b, ∃ g : Z ⟶ profinite p F K, (v b).app (op Z) ⟨g⟩ = x := by
    rcases pushout_joint ((IsPushout.of_hasPushout e e).map
        ((evaluation _ (Type 1)).obj (op Z))) x with ⟨a, ha⟩|⟨b, hb⟩
    · exact ⟨false, a.down, ha⟩
    · exact ⟨true, b.down, hb⟩
  have h := of_sections (A := fun _ : Bool ↦ profinite p F K) v hv
  have he : (fun b ↦ if b then (vGluing p F I hI).right else (vGluing p F I hI).left) =
      (fun b ↦ (sheaf (vTopology p)).map (v b)) := by funext b; cases b <;> rfl
  erw [he]
  exact h

end ScottishSixteen.Support.Perf
end
