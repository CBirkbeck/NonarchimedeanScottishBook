module

public import LocalPerfectoid.Questions.Q16.ClosedPro

/-! # Closed two-sheet descent over a perfectoid point

We compute maps into any sheaf on the affinoid perfectoid pro-étale site
from the double of the Stone space along the nonprincipal remainder.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti CategoryTheory ScottishSixteen.ProfiniteChart ScottishSixteen.Twisted
open Site

variable (p : ℕ) [Fact p.Prime] (F : Type) [NontriviallyNormedField F]
    [IsUltrametricDist F] [CompleteSpace F] [CharP F p] [TauCeti.Perfectoid.IsPerfectoidField p F]

variable {T : Type} [TopologicalSpace T] [CompactSpace T] [T2Space T] [TotallyDisconnectedSpace T]

theorem pro_joint {ι : Type} [Finite ι] (S : ι → Type)
    [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]
    [∀ i, T2Space (S i)] [∀ i, TotallyDisconnectedSpace (S i)]
    (u : ∀ i, C(S i, T)) (hu : ∀ i, Function.Injective (u i))
    (hs : ∀ t, ∃ i, t ∈ Set.range (u i)) :
    Sieve.ofArrows _ (fun i ↦ embed p F (u i)) ∈ proTopology p (profinite p F T) := by
  refine pro_cover _ (fun i ↦ pro_embed p F _ (hu i)) ?_
  intro x
  obtain ⟨t, rfl⟩ := (points F p T).surjective x
  obtain ⟨i, y, rfl⟩ := hs t
  exact ⟨i, points F p (S i) y, map_points F p (u i) y⟩

theorem pro_closed_ext {X : Aff p} {Y : Sheaf (proTopology p) (Type 1)}
    (g : X ⟶ profinite p F T) {ι : Type} [Finite ι] (D : ι → Set T)
    (hd : ∀ i, IsClosed (D i)) (hg : ∀ t, ∃ i, t ∈ D i)
    (a b : pRep p X ⟶ Y)
    (h : ∀ (W : Aff p) (f : W ⟶ X) (i : ι), (∀ z, coord p F (f ≫ g) z ∈ D i) →
      pMap p f ≫ a = pMap p f ≫ b) : a = b := by
  have hcmp (i) : CompactSpace (D i) := isCompact_iff_compactSpace.mp (hd i).isCompact
  let j (i) : C(D i, T) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hs := pro_joint p F (fun i ↦ D i) j (fun _ ↦ Subtype.val_injective)
    (fun t ↦ by obtain ⟨i, hi⟩ := hg t; exact ⟨i, ⟨_, hi⟩, rfl⟩)
  apply value.injective
  apply (Y.property.isSheafFor _ ((proTopology p).pullback_stable g hs)).isSeparatedFor.ext
  rintro W f ⟨U, k, m, ⟨i⟩, he⟩
  rw [← value_comp, ← value_comp]
  apply congrArg value
  apply h W f i
  intro z
  rw [← he, coord_embed]
  exact (coord p F k z).property

theorem pro_branch_cover : Sieve.ofArrows _ (fun b ↦ embed p F (branch b)) ∈
    proTopology p (profinite p F Double) := by
  apply pro_joint p F (fun _ ↦ K)
  · intro b x y h
    cases b <;> exact congrArg Twisted.coord h
  · intro t
    rcases covering t with ht | ht
    · exact ⟨false, _, ht⟩
    · exact ⟨true, _, ht⟩

variable {Y : Sheaf (proTopology p) (Type 1)}

theorem pro_double_ext (a b : pRep p (profinite p F Double) ⟶ Y)
    (hl : pMap p (embed p F left) ≫ a = pMap p (embed p F left) ≫ b)
    (hr : pMap p (embed p F right) ≫ a = pMap p (embed p F right) ≫ b) : a = b :=
  Site.cover_ext _ (pro_branch_cover p F) a b (fun i ↦ by cases i; exact hl; exact hr)

theorem pro_compatible {X : Aff p} (g : X ⟶ profinite p F K)
    (h : g ≫ embed p F left = g ≫ embed p F right)
    (a b : pRep p (profinite p F K) ⟶ Y)
    (ha : pMap p (inc p F ∅) ≫ a = pMap p (inc p F ∅) ≫ b) :
    pMap p g ≫ a = pMap p g ≫ b := by
  have hx (z) : coord p F g z ∈ piece ∅ := (left_eq_right_iff _).mp
    ((coord_embed p F g left z).symm.trans ((congrArg (fun e ↦ coord p F e z) h).trans
      (coord_embed p F g right z)))
  obtain ⟨k, rfl⟩ := probe_factor p F g hx
  unfold pMap at *
  rw [← section_comp, Category.assoc, Category.assoc, ha]

theorem pro_double_extend (a b : pRep p (profinite p F K) ⟶ Y)
    (ha : pMap p (inc p F ∅) ≫ a = pMap p (inc p F ∅) ≫ b) :
    ∃! u : pRep p (profinite p F Double) ⟶ Y,
      pMap p (embed p F left) ≫ u = a ∧ pMap p (embed p F right) ≫ u = b := by
  let x (i : Bool) := if i then b else a
  have he (i j : Bool) (X : Aff p) (g k : X ⟶ profinite p F K)
      (h : g ≫ embed p F (branch i) = k ≫ embed p F (branch j)) :
      pMap p g ≫ x i = pMap p k ≫ x j := by
    have h' := congrArg (· ≫ embed p F Twisted.coord) h
    rw [Category.assoc, Category.assoc, branch_coord, branch_coord, Category.comp_id,
      Category.comp_id] at h'
    subst k
    cases i <;> cases j
    · rfl
    · exact pro_compatible p F g h a b ha
    · exact (pro_compatible p F g h.symm a b ha).symm
    · rfl
  obtain ⟨u, hu, _⟩ := Site.extend _ (pro_branch_cover p F) x he
  refine ⟨u, ⟨hu false, hu true⟩, ?_⟩
  rintro v ⟨hl, hr⟩
  exact pro_double_ext p F v u (hl.trans (hu false).symm) (hr.trans (hu true).symm)

end ScottishSixteen.Support.Perf
end
