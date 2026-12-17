module

public import LocalPerfectoid.Questions.Q16.ProSite

/-! # Closed inclusions of profinite perfectoid charts are pro-étale

Take the inverse limit of the clopen neighbourhoods of the closed image.
The argument is tested against all perfectoid affinoids.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory Limits Opposite Set ScottishSixteen.ProfiniteChart

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]
    {S : Type} [TopologicalSpace S] [CompactSpace S]
    {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]
    (i : C(S, T))

theorem mono_embed (hi : Function.Injective i) : Mono (embed p F i) where
  right_cancellation {Z} a b h := mono_restriction F p i (pull_surjective F i hi)
    (P := Z.integral) (hP := Z.sheafy) a b h

namespace ClopenSystem

abbrev Index := (Finset {U : Set T // IsClopen U ∧ range i ⊆ U})ᵒᵖ

def region (d : Index i) : Set T := ⋂ U ∈ d.unop, U.val

omit [CompactSpace S] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T] in
theorem clopen (d : Index i) : IsClopen (region i d) :=
  isClopen_biInter_finset fun U _ ↦ U.property.1

instance (d : Index i) : CompactSpace (region i d) :=
  isCompact_iff_compactSpace.mp (clopen i d).isClosed.isCompact

omit [CompactSpace S] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T] in
theorem mem (d : Index i) (z : S) : i z ∈ region i d :=
  mem_iInter₂.mpr fun U _ ↦ U.property.2 (mem_range_self z)

theorem limit_range (t : T) (h : ∀ d, t ∈ region i d) : t ∈ range i := by
  by_contra ht
  obtain ⟨U, hu, hm, hs⟩ := exists_isClopen_mem_of_isOpen
    (isCompact_range i.continuous).isClosed.isOpen_compl ht
  let u : {V : Set T // IsClopen V ∧ range i ⊆ V} :=
    ⟨Uᶜ, hu.compl, fun x hx hx' ↦ hs hx' hx⟩
  exact (mem_iInter₂.mp (h (op {u})) u (Finset.mem_singleton_self _)) hm

def restrict {d e : Index i} (f : d ⟶ e) : C(region i d, region i e) :=
  ⟨fun z ↦ ⟨z.val, mem_iInter₂.mpr fun U hU ↦ mem_iInter₂.mp z.property U
    (leOfHom f.unop hU)⟩, continuous_subtypeVal.subtype_mk _⟩

def enter (d : Index i) : C(S, region i d) :=
  ⟨fun z ↦ ⟨i z, mem i d z⟩, i.continuous.subtype_mk _⟩

def incl (d : Index i) : C(region i d, T) := ⟨Subtype.val, continuous_subtypeVal⟩

def diagram : Index i ⥤ Aff p where
  obj d := profinite p F (region i d)
  map f := embed p F (restrict i f)
  map_id d := by
    change embed p F (restrict i (𝟙 d)) = 𝟙 _
    exact embed_id p F
  map_comp f g := (embed_comp p F (restrict i f) (restrict i g)).symm

def cone : Cone (diagram p F i) where
  pt := profinite p F S
  π := {
    app := fun d ↦ embed p F (enter i d)
    naturality := by
      intro d e f
      change 𝟙 _ ≫ embed p F (enter i e) =
        embed p F (enter i d) ≫ embed p F (restrict i f)
      rw [Category.id_comp, embed_comp]
      rfl }

theorem limit (hi : Function.Injective i) : Nonempty (IsLimit (cone p F i)) := by
  let t : Index i := op ∅
  let b (c : Cone (diagram p F i)) := c.π.app t ≫ embed p F (incl i t)
  have hb (c : Cone (diagram p F i)) (d : Index i) :
      c.π.app d ≫ embed p F (incl i d) = b c := by
    let f : d ⟶ t := (homOfLE (Finset.empty_subset d.unop)).op
    have hh := c.w f
    change c.π.app d ≫ embed p F (restrict i f) = c.π.app t at hh
    unfold b
    erw [← hh, Category.assoc, embed_comp]
    rfl
  have H (c : Cone (diagram p F i)) : ∃ u : c.pt ⟶ profinite p F S, u ≫ embed p F i = b c := by
    apply factor p F _ i hi
    intro z
    apply limit_range
    intro d
    rw [← hb c d]
    erw [coord_embed]
    exact (coord p F (c.π.app d) z).property
  choose u hu using H
  refine ⟨⟨u, ?_, ?_⟩⟩
  · intro c d
    have := mono_embed p F (incl i d) Subtype.val_injective
    erw [← cancel_mono (embed p F (incl i d)), hb]
    change (u c ≫ embed p F (enter i d)) ≫ _ = _
    rw [Category.assoc, embed_comp]
    exact hu c
  · intro c v hv
    have := mono_embed p F i hi
    erw [← cancel_mono (embed p F i), hu]
    have h' : v ≫ embed p F (enter i t) = c.π.app t := hv t
    unfold b
    erw [← h', Category.assoc, embed_comp]
    rfl

end ClopenSystem

open ClopenSystem

theorem pro_embed (hi : Function.Injective i) : AffinoidProEtale (embed p F i) := by
  refine ⟨Index i, inferInstance, inferInstance, diagram p F i, cone p F i, Iso.refl _,
    fun d ↦ embed p F (incl i d), ClopenSystem.limit p F i hi, ?_, ?_, ?_⟩
  · intro d
    let f := (Perf.forget p).map (embed p F (incl i d))
    have : PreAdicSpace.IsOpenImmersion f.hom :=
      open_immersion_of_clopen F p (clopen i d)
    exact AdicSpace.IsEtaleLocalDescription.of_isOpenImmersion f (analytic F p T)
  · intro d e f
    exact embed_comp p F (restrict i f) (incl i e)
  · intro d
    exact (embed_comp p F (enter i d) (incl i d)).trans (Category.id_comp _).symm

end ScottishSixteen.Support.Perf
end
