module
public import LocalPerfectoid.Questions.Q18.FiniteSets

/-! # Analytic representation of the frame sheaf without connectedness -/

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

variable {L : AbSheaf (S := S)} {p d n : ℕ}

/-- A pointwise basis in a fixed trivialization is a frame on the entire test. -/
theorem frame_of_pointwise (e : Trivialization L Y (Vectors p d n)) (a : U ⟶ Y)
    (w : Fin d → Sections L U)
    (h : ∀ x, IsBasis p n (fun j ↦ e.coordinates a (w j) x)) : FrameTest L p d n U w := by
  intro V b g m hn hm
  obtain ⟨x⟩ := hn
  obtain ⟨σ, hσ⟩ := h (base b x)
  let r := compare g e (𝟙 V) (b ≫ a) x
  refine ⟨σ.trans r.symm, fun j ↦ ?_⟩
  change m j = r.symm (σ _)
  apply r.injective
  rw [r.apply_symm_apply, ← hσ]
  change e.coordinates (b ≫ a) (g.sectionMap (𝟙 V) (m j)) x = _
  rw [← hm, e.natural]

abbrev Bases (p d n : ℕ) := {m : Fin d → Vectors p d n // IsBasis p n m}

def readBasis (e : Trivialization L Y (Vectors p d n)) (a : U ⟶ Y)
    (w : FullFrame L p d n U) : LocallyConstant (space U).obj (Bases p d n) where
  toFun x := ⟨_, test_point e a w x⟩
  isLocallyConstant := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro x
    have h := Filter.eventually_all.mpr fun j ↦
      (e.coordinates a (w.val j)).isLocallyConstant.eventually_eq x
    exact h.mono fun _ hy ↦ Subtype.ext (funext hy)

def writeBasis (e : Trivialization L Y (Vectors p d n)) (a : U ⟶ Y)
    (v : LocallyConstant (space U).obj (Bases p d n)) : FullFrame L p d n U := by
  let w j := (e.coordinates a).symm (LocallyConstant.map (fun b ↦ b.val j) v)
  refine ⟨w, frame_of_pointwise e a w (fun x ↦ ?_)⟩
  have he : (fun j ↦ e.coordinates a (w j) x) = (v x).val := by
    funext j
    unfold w
    rw [AddEquiv.apply_symm_apply]
    rfl
  rw [he]
  exact (v x).property

def frameLabels (e : Trivialization L Y (Vectors p d n)) :
    SetLabels (frames L p d n) Y (Bases p d n) where
  coordinates a := {
    toFun := readBasis e a
    invFun := writeBasis e a
    left_inv := by
      intro w
      refine Subtype.ext <| funext fun j ↦ ?_
      apply (e.coordinates a).injective
      change e.coordinates a ((e.coordinates a).symm _) = _
      rw [AddEquiv.apply_symm_apply]
      rfl
    right_inv := by
      intro v
      refine LocallyConstant.ext fun x ↦ Subtype.ext (funext fun j ↦ ?_)
      change e.coordinates a ((e.coordinates a).symm _) x = _
      rw [AddEquiv.apply_symm_apply]
      rfl }
  natural a b w x := Subtype.ext <| funext fun j ↦
    e.natural a b ((show FullFrame L p d n _ from w).val j) x

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

theorem represented_frame [Fact p.Prime] (h : FiniteLocal L (Vectors p d n)) :
    ∃ (Y : Chart) (u : Hom (std S) Y) (hy : IsEtaleLocalDescription (morphism u)),
      u.IsFiniteEtale ∧ ∃ z : FullFrame L p d n (object hy), ∀ Z : Etale S,
        Works Z (frames L p d n) (Y := object hy) z := by
  apply set_represented (M := Bases p d n) (frames_sheaf L p d n)
  intro t
  obtain ⟨Y, y, hy, ⟨e⟩⟩ := h t
  exact ⟨Y, y, hy, ⟨frameLabels e⟩⟩

end ScottishEighteen.Affinoid.Site
end
