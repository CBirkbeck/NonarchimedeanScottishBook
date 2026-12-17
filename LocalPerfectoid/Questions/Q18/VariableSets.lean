module
public import LocalPerfectoid.Questions.Q18.RankFrames

/-! # Varying finite label sets on the analytic étale site -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {U V W X Y Z : Etale S} {P : (Etale S)ᵒᵖ ⥤ Type}

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

/-- Descent proceeds by ordinary opens, then finite étale surjections, then
rational opens. No choice of common geometric point enters. -/
theorem set_model_vary (hp : Presieve.IsSheaf (etaleSite S) P)
    (h : ∀ p : (overBase S).obj, ∃ (Y : Etale S) (y : (space Y).obj) (M : Type) (_ : Finite M),
      Y.obj.hom.hom.base y = p ∧ Nonempty (SetLabels P Y M)) :
    Nonempty (Model (A := std S) P (idEtale S)) := by
  apply rational_global hp
  intro p
  obtain ⟨Y, y, M, hM, rfl, ⟨e⟩⟩ := h p
  obtain ⟨A, B, l, s, V, ha, hl, hV, hpnt, hs, hq, hf⟩ := Chart.dominance (A := std S) (etale Y) y
  have : PreAdicSpace.IsOpenImmersion (morphism l).hom := hl.immersion
  have he : IsEtaleLocalDescription (morphism s ≫ morphism l) :=
    (IsEtaleLocalDescription.of_isFiniteEtale
    (isFiniteEtale_comapOfPair _ _ _ hs)).comp_isOpenImmersion
      (morphism l) (IsAnalytic.ofPair _ _)
  have := stable hs

  have hmodel : Nonempty (Model P he) := by
    apply global he hp
    intro a
    obtain ⟨T, u, v, hu, hy, hv⟩ := hf (B.point.symm a)
    let i : object ((etale (object he)).isOpenImmersion_comp u) ⟶ object he := over u rfl
    let j : object ((etale (object he)).isOpenImmersion_comp u) ⟶ Y := over v hv
    have hi : Imm i := hu
    refine ⟨B.point.symm ⁻¹' Set.range (base i),
      hi.base_open.isOpen_range.preimage B.point.symm.continuous, hy, ?_⟩
    intro W _ hW C _ t ht
    let b := arrow (restrict he t ht.immersion) he t rfl
    have hr : Set.range (base b) ⊆ Set.range (base i) := by
      change Set.range (map t).base ⊆ _
      rw [ht.image]
      intro p hp
      have hx : B.point.symm (B.point p) ∈ Set.range (base i) := hW hp
      rwa [Homeomorph.symm_apply_apply] at hx
    obtain ⟨k, -⟩ := factor b hr
    exact SetLabels.trivial _ (e.pull (k ≫ j))
  obtain ⟨N⟩ := hmodel
  let r : overBase A.pair ⟶ overBase S := morphism l
  have : PreAdicSpace.IsOpenImmersion r.hom := hl.immersion
  obtain ⟨B, C, u, x, hb, hx⟩ := normalize_pair r (T := A.pair) hs hq he N
  obtain ⟨D, z, hz⟩ := above_standard r (P := P) (u := u) (x := x)
    hp hb hx

  have hl' := IsEtaleLocalDescription.of_isOpenImmersion (morphism l) (IsAnalytic.ofPair _ _)
  exact ⟨A, l, V, hl', hl, hpnt, ⟨⟨chart A.pair D, baseMap A.pair D,
    Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _, etale ((probe r).obj (op D)), z,
    universal_of_above (A := A) (B := chart A.pair B) (C := chart A.pair D)
      (s := baseMap A.pair B) (t := baseMap A.pair D) (l := l)
      (he := etale ((probe r).obj (op B))) (hg := etale ((probe r).obj (op D))) hl.immersion
      (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _) hb
      (Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _) hp hz hl'⟩⟩⟩

theorem set_represented_vary (hp : Presieve.IsSheaf (etaleSite S) P)
    (h : ∀ p : (overBase S).obj, ∃ (Y : Etale S) (y : (space Y).obj) (M : Type) (_ : Finite M),
      Y.obj.hom.hom.base y = p ∧ Nonempty (SetLabels P Y M)) :
    ∃ (Y : Chart) (u : Hom (std S) Y) (hy : IsEtaleLocalDescription (morphism u)),
      u.IsFiniteEtale ∧ ∃ z : P.obj (op (object hy)), ∀ Z : Etale S, Works Z P z := by
  obtain ⟨⟨Y, u, hu, hy, z, hz⟩⟩ := set_model_vary hp h
  have he : IsEtaleLocalDescription (morphism u) := by
    simpa only [Category.comp_id] using hy
  have e : object he = object hy := by
    congr 1
  let i := eqToIso e
  refine ⟨Y, u, he, hu, P.map i.hom.op z, ?_⟩
  intro Z w
  let a : Z ⟶ object (idEtale S) := over Z.obj.hom (Category.comp_id _)
  let π : object hy ⟶ object (idEtale S) := over (morphism u) rfl
  obtain ⟨b, ⟨-, hb⟩, hu'⟩ := hz a w
  refine ⟨b ≫ i.inv, ?_, ?_⟩
  · change P.map (b ≫ i.inv).op (P.map i.hom.op z) = w
    rw [← types_comp_apply, ← P.map_comp, ← op_comp, Category.assoc, Iso.inv_hom_id,
      Category.comp_id b]
    exact hb
  · intro t ht
    have hπ : (t ≫ i.hom) ≫ π = a := ext (by
      exact (Category.comp_id _).symm.trans (Over.w ((t ≫ i.hom) ≫ π).hom))
    have ht' : t ≫ i.hom = b := hu' _ ⟨hπ, by
      rw [op_comp, P.map_comp, types_comp_apply]; exact ht⟩
    rw [← ht', Category.assoc, Iso.hom_inv_id, Category.comp_id]

def VariableFree (L : AbSheaf (S := S)) (p n : ℕ) : Prop :=
  ∀ x : (overBase S).obj, ∃ (Y : Etale S) (y : (space Y).obj) (d : ℕ),
    Y.obj.hom.hom.base y = x ∧ Nonempty (Trivialization L Y (Vectors p d n))

variable {L : AbSheaf (S := S)} {p n : ℕ}

theorem represented_rank [Fact p.Prime] (h : VariableFree L p n) :
    ∃ (Y : Chart) (u : Hom (std S) Y) (hy : IsEtaleLocalDescription (morphism u)),
      u.IsFiniteEtale ∧ ∃ z : RankFrame L p n (object hy), ∀ Z : Etale S,
        Works Z (rankFrames L p n) (Y := object hy) z := by
  apply set_represented_vary (rank_sheaf L p n)
  intro t
  obtain ⟨Y, y, d, hy, ⟨e⟩⟩ := h t
  exact ⟨Y, y, Bases p d n, inferInstance, hy, ⟨rankLabels e⟩⟩

end ScottishEighteen.Affinoid.Site
end
