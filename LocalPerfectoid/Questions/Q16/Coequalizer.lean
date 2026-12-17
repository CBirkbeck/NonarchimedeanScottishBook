module

public import LocalPerfectoid.Questions.Q16.Rows
public import LocalPerfectoid.Questions.Q16.Effective

/-! # The coequalizer in the full subcategory of diamonds -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Site Set ScottishSixteen.Twisted

theorem coequalizer_iff {C : Type*} [Category* C] (D : ObjectProperty C)
    {V : D.FullSubcategory} (σ : V ⟶ V) :
    HasCoequalizer σ (𝟙 V) ↔
    ∃ (Q : C) (_ : D Q) (r : V.obj ⟶ Q), UniversalQuotient D σ.hom r := by
  constructor
  · intro h
    let Q := coequalizer σ (𝟙 V)
    let q := coequalizer.π σ (𝟙 V)
    have he : σ ≫ q = q := (coequalizer.condition σ (𝟙 V)).trans (Category.id_comp _)
    refine ⟨Q.obj, Q.property, q.hom, congrArg (fun g ↦ g.hom) he, ?_⟩
    intro Z hZ u hu
    let Z' : D.FullSubcategory := ⟨Z, hZ⟩
    let u' : V ⟶ Z' := ObjectProperty.homMk u
    have hu' : σ ≫ u' = 𝟙 V ≫ u' :=
      (D.hom_ext (show (σ ≫ u').hom = u'.hom from hu)).trans (Category.id_comp _).symm
    let f := coequalizer.desc u' hu'
    have hf : q ≫ f = u' := coequalizer.π_desc _ _
    refine ⟨f.hom, congrArg (fun g ↦ g.hom) hf, ?_⟩
    intro g hg
    let g' : Q ⟶ Z' := ObjectProperty.homMk g
    have h' : q ≫ g' = u' := D.hom_ext hg
    exact congrArg (fun z ↦ z.hom) (show g' = f from coequalizer.hom_ext (h'.trans hf.symm))
  · rintro ⟨Z, hZ, q, hq, h⟩
    let Z' : D.FullSubcategory := ⟨Z, hZ⟩
    let q' : V ⟶ Z' := ObjectProperty.homMk q
    have he : σ ≫ q' = 𝟙 V ≫ q' :=
      (D.hom_ext (show (σ ≫ q').hom = q'.hom from hq)).trans (Category.id_comp _).symm
    refine HasColimit.mk ⟨Cofork.ofπ q' he, Cofork.IsColimit.mk' _ ?_⟩
    intro s
    have hs : σ ≫ s.π = s.π := s.condition.trans (Category.id_comp _)
    have hx := h s.pt.obj s.pt.property s.π.hom (congrArg (fun g ↦ g.hom) hs)
    let f : Z' ⟶ s.pt := ObjectProperty.homMk hx.exists.choose
    exact ⟨f, D.hom_ext hx.exists.choose_spec,
      fun hm ↦ D.hom_ext (hx.unique (congrArg (fun g ↦ g.hom) hm) hx.exists.choose_spec)⟩

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F] [IsUltrametricDist F]
    [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

abbrev diamonds : ObjectProperty (Sheaf (vTopology p) (Type 1)) := Diamond

def source (I : Sys) : (diamonds p).FullSubcategory :=
  ⟨(space p).obj (actionSpace F p I), (action_pro p F I).diamond⟩

def actionMap {I : Sys} (σ : actionSpace F p I ⟶ actionSpace F p I) :
    source p F I ⟶ source p F I := ObjectProperty.homMk ((space p).map σ)

theorem hasCoequalizer_iff (I : Sys) (hI : SupportIdeal I)
    (σ : actionSpace F p I ⟶ actionSpace F p I)
    (hl : sheet F p I false ≫ σ = sheet F p I true)
    (hr : sheet F p I true ≫ σ = sheet F p I false) :
    HasCoequalizer (actionMap p F σ) (𝟙 (source p F I)) ↔ HasTop (orth I) :=
  (coequalizer_iff (diamonds p) _).trans (diamond_criteria p F I hI σ hl hr).2

theorem involution_no_coequalizer :
    ∃ τ : source p F boundedRows ⟶ source p F boundedRows,
      τ ≫ τ = 𝟙 _ ∧ τ ≠ 𝟙 _ ∧ ¬ HasCoequalizer τ (𝟙 _) := by
  obtain ⟨σ, hσ, hl, hr⟩ := involution F p boundedRows
  let τ := actionMap p F σ
  have hs : τ ≫ τ = 𝟙 _ := by
    apply ObjectProperty.hom_ext
    change (space p).map σ ≫ (space p).map σ = 𝟙 _
    rw [← (space p).map_comp, hσ, (space p).map_id]
  have hn : ¬ HasCoequalizer τ (𝟙 _) :=
    fun h ↦ orth_boundedRows_not_top ((hasCoequalizer_iff p F _ boundedRows_ideal σ hl hr).mp h)
  refine ⟨τ, hs, ?_, hn⟩
  intro h
  apply hn
  rw [h]
  infer_instance

end ScottishSixteen.Support.Perf
end
