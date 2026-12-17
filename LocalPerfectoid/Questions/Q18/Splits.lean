module

public import LocalPerfectoid.Questions.Q18.AdditiveLabels
public import LocalPerfectoid.Questions.Q18.ConnectedSplit

/-! # Finite local systems split over a connected finite étale cover -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open AlgebraicGeometry
open scoped TensorProduct
variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {L : AbSheaf (S := S)} {M : Type} [AddCommGroup M] [Finite M]
    {A B C D : Chart} {P : (Etale S)ᵒᵖ ⥤ Type}

attribute [local instance] Affinoid.topology Affinoid.module Affinoid.uniformGroup
  Affinoid.topRing Affinoid.tate Affinoid.comp Affinoid.t2 Affinoid.stable

theorem meeting {s : Hom (std S) A} (hs : s.IsFiniteEtale)
    (hq : Function.Surjective (map s).base) (he : IsEtaleLocalDescription (morphism s))
    (Z : Etale S) (y : (space Z).obj) :
    ∃ (W : Etale S) (_ : W ⟶ object he) (_ : W ⟶ Z), Nonempty (space W).obj := by
  let l : Hom (std S) (std S) := Pair.Hom.id S
  have hl : PreAdicSpace.IsOpenImmersion (map l) := by unfold l; rw [Chart.map_id]; infer_instance
  have hy : Z.obj.hom.hom.base y ∈ Set.range (map l).base := by
    unfold l
    rw [Chart.map_id, Chart.id_range]; trivial
  obtain ⟨V, F, D, v, f, q, i, k, hF, hD, hv, hf, hi, hk, ⟨d, -⟩, hq', he'⟩ := test_chart hl
    (etale Z) y hy
  have ha : Good l (morphism (i.comp q)) :=
    ⟨V, F, v, f, q, morphism i, hF, hv, hf, hi, hq', morphism_comp i q⟩
  obtain ⟨E, u, j, hu, -, hsur, sq⟩ := Chart.pull_full (i.comp q) s hs
  have hd : IsEtaleLocalDescription (morphism u ≫ morphism (i.comp q)) := by
    have h := (ha.pull hs sq).et
    have hid : morphism l = 𝟙 _ := InducedCategory.hom_ext (Chart.map_id (std S))
    rwa [hid, Category.comp_id] at h
  have h₁ : morphism j ≫ morphism s = morphism u ≫ morphism (i.comp q) := sq.w.symm
  have h₂ : (morphism u ≫ k) ≫ Z.obj.hom = morphism u ≫ morphism (i.comp q) := by
    have hid : morphism l = 𝟙 _ := InducedCategory.hom_ext (Chart.map_id (std S))
    rw [Category.assoc, he', hid, Category.comp_id, morphism_comp]
  obtain ⟨e, -⟩ := hsur hq d
  exact ⟨object hd, over (morphism j) h₁, over (morphism u ≫ k) h₂, ⟨e⟩⟩

theorem split_of_labels (h : FiniteLocal L M)
    {s : Hom (std S) A} (hs : s.IsFiniteEtale) (hq : Function.Surjective (map s).base)
    (he : IsEtaleLocalDescription (morphism s)) [ConnectedSpace A.X] {N : Type}
    (e : Labels L (object he) N) : SplitByFinite L M := by
  let T : Covers S := ⟨Over.mk (morphism s), (covers_iff S _).mpr
    (isFiniteEtale_comapOfPair _ _ _ hs)⟩
  obtain ⟨a⟩ : Nonempty A.X := inferInstance
  obtain ⟨Z, z, -, ⟨d⟩⟩ := h ((map s).base a)
  obtain ⟨W, u, v, ⟨w⟩⟩ := meeting hs hq he Z z
  have : ConnectedSpace (space (object he)).obj := inferInstanceAs (ConnectedSpace A.X)
  let φ := compare e.additive d u v w
  exact ⟨T, ⟨a⟩, ⟨relabel e.additive φ⟩⟩

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    [ConnectedSpace (Spec (.of R))]

include x

/-- Any finite local system in the small analytic étale topology
is already trivial on a connected, surjective finite étale cover. -/
theorem split (h : FiniteLocal L M) : SplitByFinite L M := by
  obtain ⟨Y, g, hy, hg, z, hz⟩ := represented h
  let _ := g.toRingHom.toAlgebra
  have : Module.Finite R Y.R := hg.finite
  have : Algebra.Etale R Y.R := hg.etale
  obtain ⟨D, hD, hs, hS⟩ := connected_split x S Y.R
  obtain ⟨n, ⟨e⟩⟩ := hS.nonempty_algEquiv_fun
  let s : Hom (std S) (chart S D) := baseMap S D
  have ht : s.IsFiniteEtale := Pair.finiteAlgebra.isFiniteEtale_algebraHom _ _
  have hd : IsEtaleLocalDescription (morphism s) := .of_isFiniteEtale (Affinoid.etale S D)
  obtain ⟨W, p, q, _, ⟨H⟩, sq⟩ := sheets_pull (A := chart S D) (B := std S) (C := Y)
    (g := g) (l := s) hg rfl (Pair.finiteAlgebra.algebraHom_toRingHom _ _) e
  obtain ⟨a⟩ := labels (Y := object hy) (T := object hd) (L := L) z hz H sq
  exact split_of_labels h ht hs hd a

end ScottishEighteen.Affinoid.Site
end
