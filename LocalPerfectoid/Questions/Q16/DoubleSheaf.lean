module

public import LocalPerfectoid.Questions.Q16.SiteGluing
public import LocalPerfectoid.Questions.Q16.SupportCuts

/-! # Closed two-sheet descent over a perfectoid point

We compute maps into any sheaf on the affinoid perfectoid v-site
from the double of the Stone space along the nonprincipal remainder.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory ScottishSixteen.ProfiniteChart ScottishSixteen.Twisted
open Site

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

abbrev vRep (X : Aff p) := represent (vTopology p) X
abbrev vMap {X Y : Aff p} (g : X ⟶ Y) := sectionMap (vTopology p) g

variable {S T : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [TotallyDisconnectedSpace S]
    [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]

omit [T2Space S] [TotallyDisconnectedSpace S] [T2Space T] [TotallyDisconnectedSpace T] in
theorem embed_comp {R : Type} [TopologicalSpace R] [CompactSpace R] (u : C(R, S)) (v : C(S, T)) :
    embed p F u ≫ embed p F v = embed p F (v.comp u) :=
  (map_comp F p u v).symm

omit [T2Space T] [TotallyDisconnectedSpace T] in
theorem embed_id :
    embed p F (ContinuousMap.id T) = 𝟙 _ := map_id F p

theorem coord_embed {X : Aff p} (g : X ⟶ profinite p F S) (i : C(S, T)) (z) :
    coord p F (g ≫ embed p F i) z = i (coord p F g z) := by
  have he := map_points F p i (coord p F g z)
  unfold coord at he
  erw [Homeomorph.apply_symm_apply] at he
  exact (congrArg (points F p T).symm he).trans ((points F p T).symm_apply_apply _)

omit [T2Space S] [TotallyDisconnectedSpace S] in
theorem factor {X : Aff p} (g : X ⟶ profinite p F T) (i : C(S, T))
    (hi : Function.Injective i) (hg : ∀ z, coord p F g z ∈ Set.range i) :
    ∃ e : X ⟶ profinite p F S, e ≫ embed p F i = g :=
  (closed_factor F p i hi (P := X.integral) (hP := X.sheafy) g hg).exists

theorem probe_factor {X : Aff p} (g : X ⟶ profinite p F K) {A : Set ℕ}
    (hg : ∀ z, coord p F g z ∈ piece A) : ∃ e : X ⟶ closed p F A, e ≫ inc p F A = g :=
  factor p F g (⟨Subtype.val, continuous_subtypeVal⟩ : C(piece A, K))
    Subtype.val_injective (fun z ↦ ⟨⟨_, hg z⟩, rfl⟩)

def branch (b : Bool) : C(K, Double) := if b then right else left

theorem branch_coord (b : Bool) :
    embed p F (branch b) ≫ embed p F Twisted.coord = 𝟙 _ := by
  rw [embed_comp]
  cases b <;> exact embed_id p F

theorem branch_common :
    inc p F ∅ ≫ embed p F left = inc p F ∅ ≫ embed p F right := by
  let i : C(piece ∅, K) := ⟨Subtype.val, continuous_subtypeVal⟩
  change embed p F i ≫ _ = embed p F i ≫ _
  rw [embed_comp, embed_comp, show left.comp i = right.comp i from
    ContinuousMap.ext fun t ↦ (left_eq_right_iff _).mpr t.property]

theorem branch_cover : Sieve.ofArrows _ (fun b ↦ embed p F (branch b)) ∈
    vTopology p (profinite p F Double) := by
  apply cover p F (fun _ ↦ K)
  · intro b x y h
    cases b <;> exact congrArg Twisted.coord h
  · intro t
    rcases covering t with ht | ht
    · exact ⟨false, _, ht⟩
    · exact ⟨true, _, ht⟩

variable {Y : Sheaf (vTopology p) (Type 1)}

theorem double_ext (a b : vRep p (profinite p F Double) ⟶ Y)
    (hl : vMap p (embed p F left) ≫ a = vMap p (embed p F left) ≫ b)
    (hr : vMap p (embed p F right) ≫ a = vMap p (embed p F right) ≫ b) : a = b :=
  Site.cover_ext _ (branch_cover p F) a b (fun i ↦ by cases i; exact hl; exact hr)

theorem compatible {X : Aff p} (g : X ⟶ profinite p F K)
    (h : g ≫ embed p F left = g ≫ embed p F right)
    (a b : vRep p (profinite p F K) ⟶ Y)
    (ha : vMap p (inc p F ∅) ≫ a = vMap p (inc p F ∅) ≫ b) :
    vMap p g ≫ a = vMap p g ≫ b := by
  have hx (z) : coord p F g z ∈ piece ∅ := (left_eq_right_iff _).mp
    ((coord_embed p F g left z).symm.trans ((congrArg (fun e ↦ coord p F e z) h).trans
      (coord_embed p F g right z)))
  obtain ⟨k, rfl⟩ := probe_factor p F g hx
  unfold vMap at *
  rw [← section_comp, Category.assoc, Category.assoc, ha]

theorem double_extend (a b : vRep p (profinite p F K) ⟶ Y)
    (ha : vMap p (inc p F ∅) ≫ a = vMap p (inc p F ∅) ≫ b) :
    ∃! u : vRep p (profinite p F Double) ⟶ Y,
      vMap p (embed p F left) ≫ u = a ∧ vMap p (embed p F right) ≫ u = b := by
  let x (i : Bool) := if i then b else a
  have he (i j : Bool) (X : Aff p) (g k : X ⟶ profinite p F K)
      (h : g ≫ embed p F (branch i) = k ≫ embed p F (branch j)) :
      vMap p g ≫ x i = vMap p k ≫ x j := by
    have h' := congrArg (· ≫ embed p F Twisted.coord) h
    rw [Category.assoc, Category.assoc, branch_coord, branch_coord, Category.comp_id,
      Category.comp_id] at h'
    subst k
    cases i <;> cases j
    · rfl
    · exact compatible p F g h a b ha
    · exact (compatible p F g h.symm a b ha).symm
    · rfl
  obtain ⟨u, hu, _⟩ := Site.extend _ (branch_cover p F) x he
  refine ⟨u, ⟨hu false, hu true⟩, ?_⟩
  rintro v ⟨hl, hr⟩
  exact double_ext p F v u (hl.trans (hu false).symm) (hr.trans (hu true).symm)

end ScottishSixteen.Support.Perf
end
