module

public import LocalPerfectoid.Questions.Q18.FullFrame

/-! # Testing frames at points -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Affinoid.Site

open CategoryTheory Opposite TauCeti TauCeti.Huber TauCeti.AdicSpace
open TauCeti.ValuationSpectrum TopologicalSpace Patch
open Chart (Hom Open map morphism point_map map_comp)
open Frames FibreSite AlgebraicGeometry

variable {R : Type} [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] [IsStablyUniform R] {S : Pair R}
    {L : AbSheaf (S := S)} {U V Z : Etale S} {p d n : ℕ}
    [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]
    {T W C : Covers S}

abbrev obj (T : Covers S) := (inclusion S).obj T
abbrev lift {T W : Covers S} (a : T ⟶ W) := (inclusion S).map a

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
theorem label_open {Y : Etale S} (e : Trivialization L Y (Vectors p d n)) (a : U ⟶ Y)
    (w : Fin d → Sections L U) (x : (space U).obj) :
    ∃ O : Opens (space U).obj, IsClosed (O : Set (space U).obj) ∧ x ∈ O ∧
      ∀ ⦃V : Etale S⦄ (b : V ⟶ U), Set.range (base b) ⊆ O →
        ∀ j, L.obj.map b.op (w j) = e.sectionMap (b ≫ a) (e.coordinates a (w j) x) := by
  let D := ⋂ j, {y | e.coordinates a (w j) y = e.coordinates a (w j) x}
  have h : IsClopen D := isClopen_iInter_of_finite fun j ↦
    (e.coordinates a (w j)).isLocallyConstant.isClopen_fiber _
  refine ⟨⟨D, h.2⟩, h.1, Set.mem_iInter.mpr fun j ↦ rfl, ?_⟩
  intro V b hb j
  apply (e.coordinates _).injective
  apply LocallyConstant.ext
  intro y
  rw [e.natural, e.section_eq]
  exact Set.mem_iInter.mp (show base b y ∈ D from hb (Set.mem_range_self _)) j

omit [IsUniformAddGroup R] [CompleteSpace R] [T2Space R] in
theorem test_point {Y : Etale S} (e : Trivialization L Y (Vectors p d n)) (a : U ⟶ Y)
    (w : FullFrame L p d n U) (x : (space U).obj) :
    IsBasis p n (fun j ↦ e.coordinates a (w.val j) x) := by
  obtain ⟨O, -, hx, ho⟩ := label_open e a w.val x
  let b := inc U O
  apply w.property b (e.pull (b ≫ a)) _ ⟨⟨x, hx⟩⟩
  intro j
  rw [ho b (by unfold b; rw [range_inc])]
  change e.sectionMap (b ≫ a) _ = e.sectionMap (𝟙 _ ≫ b ≫ a) _
  rw [Category.id_comp]

theorem finite_open (V : Covers S) (O : Opens (space (obj V)).obj)
    (h : IsClosed (O : Set (space (obj V)).obj)) :
    ∃ (D : Covers S) (u : D ⟶ V), Imm (lift u) ∧ Set.range (base (lift u)) = O := by
  let i := V.obj.left.ofRestrict O
  have hi := clopen_finite V.obj.left (etale_cover S V).isAnalytic_source O h
  let D : Covers S := ⟨Over.mk (i ≫ V.obj.hom), (covers_iff S _).mpr (composite S V i hi)⟩
  let u : D ⟶ V := ObjectProperty.homMk (Over.homMk i rfl)
  exact ⟨D, u, inc_imm (obj V) O, range_inc (obj V) O⟩

variable {Ω : Type} [Field Ω] [IsSepClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    [ConnectedSpace (Spec (.of R))]

theorem point_basis (e : Trivialization L (obj T) (Vectors p d n))
    (a : W ⟶ T) (w : Frame (geometricFibre S x) (onFinite x L) p d n W)
    (y : (space (obj W)).obj) :
    IsBasis p n (fun j ↦ e.coordinates (lift a) (w.val j) y) := by
  let m := fun j ↦ e.coordinates (lift a) (w.val j) y
  obtain ⟨O, hc, hy, ho⟩ := label_open e (lift a) w.val y
  obtain ⟨D, u, _, hu⟩ := finite_open W O hc
  have hd : Nonempty D.obj.left.obj := by
    obtain ⟨d, -⟩ := hu.ge hy
    exact ⟨d⟩
  obtain ⟨d⟩ := (inhabited_iff S x D).mpr hd
  obtain ⟨σ, hσ⟩ := (restrictFrame u w).property d
  let f := e.pull (lift u ≫ lift a)
  refine ⟨σ.trans (fibreEquiv x f d).symm, fun j ↦ ?_⟩
  change m j = (fibreEquiv x f d).symm (σ _)
  apply (fibreEquiv x f d).injective
  rw [AddEquiv.apply_symm_apply, ← hσ]
  have hh : L.obj.map (lift u).op (w.val j) = f.sectionMap (𝟙 _) (m j) := by
    rw [ho _ hu.le]
    change _ = e.sectionMap (𝟙 _ ≫ lift u ≫ lift a) _
    rw [Category.id_comp]
  exact congrArg (fun z ↦ germ (geometricFibre S x) (onFinite x L).obj D d z) hh.symm

theorem basis_frame (e : Trivialization L (obj T) (Vectors p d n))
    (m : Fin d → Vectors p d n) (hm : IsBasis p n m) :
    ∃ w : Frame (geometricFibre S x) (onFinite x L) p d n T, ∀ j, w.val j = e.sectionMap (𝟙 _)
    (m j) := by
  obtain ⟨σ, hσ⟩ := hm
  refine ⟨⟨fun j ↦ e.sectionMap (𝟙 _) (m j), fun t ↦ ⟨σ.trans (fibreEquiv x e t), ?_⟩⟩, fun _ ↦ rfl⟩
  intro j
  exact congrArg (fibreEquiv x e t) (hσ j)

end ScottishEighteen.Affinoid.Site
end
