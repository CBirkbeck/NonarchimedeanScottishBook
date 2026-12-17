module
public import LocalPerfectoid.Questions.Q18.FrameLabels
public import LocalPerfectoid.Questions.Q18.TestLifts

/-! # Local lifting and reduction of analytic frames -/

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

variable {L K : AbSheaf (S := S)} {p d n : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
theorem cast_single (p d n : ℕ) (j : Fin d) :
    modMap p n ∘ (Pi.single j 1 : Vectors p d (n + 1)) = Pi.single j 1 := by
  funext i
  rw [Function.comp_apply, Pi.single_apply, Pi.single_apply]
  split <;> simp only [map_one, map_zero]

theorem basis_image (r : Vectors p d (n + 1) →+ Vectors p d n) (hr : Function.Surjective r)
    {m : Fin d → Vectors p d (n + 1)} (hm : IsBasis p (n + 1) m) :
    IsBasis p n (fun j ↦ r (m j)) := by
  obtain ⟨u, hu⟩ := hm
  obtain ⟨g, hg⟩ := matrix_of_surjection (modMap p n) (r.comp u.toAddMonoidHom)
    (hr.comp u.surjective)
  refine ⟨act g, fun j ↦ ?_⟩
  change r (m j) = _
  rw [hu, ← cast_single p d n j]
  exact hg _

theorem basis_preimage (r : Vectors p d (n + 1) →+ Vectors p d n) (hr : Function.Surjective r)
    {m : Fin d → Vectors p d n} (hm : IsBasis p n m) :
    ∃ w : Fin d → Vectors p d (n + 1), IsBasis p (n + 1) w ∧ ∀ j, r (w j) = m j := by
  obtain ⟨u, hu⟩ := hm
  let l := u.symm.toAddMonoidHom.comp r
  obtain ⟨g, hg⟩ := matrix_of_surjection (modMap p n) l (u.symm.surjective.comp hr)
  obtain ⟨a, ha⟩ := project_surjective d (Nat.le_succ _) g⁻¹
  refine ⟨fun j ↦ act a (Pi.single j 1), ⟨act a, fun _ ↦ rfl⟩, fun j ↦ u.symm.injective ?_⟩
  change l (act a _) = u.symm _
  rw [hg, hu, u.symm_apply_apply]
  have e : modMap p n ∘ act a (Pi.single j 1) =
      act (Frames.project p d n (n + 1) (Nat.le_succ _) a)
        (modMap p n ∘ (Pi.single j 1 : Vectors p d (n + 1))) := act_cast _ _ _
  rw [e, ha, ← act_mul, mul_inv_cancel, act_one, cast_single]

omit [Fact p.Prime] in
theorem const_frame (e : Trivialization L U (Vectors p d n))
    {m : Fin d → Vectors p d n} (hm : IsBasis p n m) :
    FrameTest L p d n U (fun j ↦ e.sectionMap (𝟙 U) (m j)) := by
  apply frame_of_pointwise e (𝟙 U)
  intro x
  simp only [Trivialization.section_eq]
  exact hm

variable [IsUniformAddGroup R] [CompleteSpace R] [T2Space R]

theorem reduce_test (h : FiniteLocal L (Vectors p d (n + 1)))
    (f : L ⟶ K) (hf : HasLocalLifts f) (w : FullFrame L p d (n + 1) U) :
    FrameTest K p d n U (fun j ↦ f.hom.app (op U) (w.val j)) := by
  intro V b g m hn hm
  obtain ⟨v⟩ := hn
  obtain ⟨W, a, x, -, ⟨e⟩⟩ := trivial_at h V v
  let q := pullFrame (a ≫ b) w
  have hy := basis_image (fibreMap f e (g.pull a) x)
    (fibreMap_surjective f hf e (g.pull a) x) (test_point e (𝟙 W) q x)
  have he (j : Fin d) :
      fibreMap f e (g.pull a) x (e.coordinates (𝟙 W) (q.val j) x) = m j := by
    rw [apply_fibreMap]
    change g.coordinates (𝟙 W ≫ a)
      (f.hom.app (op W) (L.obj.map (a ≫ b).op (w.val j))) x = _
    rw [← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply, op_comp,
      Functor.map_comp, AddCommGrpCat.comp_apply, hm j, show 𝟙 W ≫ a = a ≫ 𝟙 V by simp,
      g.natural, g.section_eq]
    rfl
  rw [← funext he]
  exact hy

theorem lift_at (h : FiniteLocal L (Vectors p d (n + 1))) (h' : FiniteLocal K (Vectors p d n))
    (f : L ⟶ K) (hf : HasLocalLifts f) (w : FullFrame K p d n U) (u : (space U).obj) :
    ∃ (W : Etale S) (b : W ⟶ U) (t : (space W).obj) (z : FullFrame L p d (n + 1) W),
      base b t = u ∧ ∀ j, f.hom.app (op W) (z.val j) = K.obj.map b.op (w.val j) := by
  obtain ⟨V, a, v, hv, ⟨e⟩⟩ := trivial_at h U u
  obtain ⟨Y, c, y, hy, ⟨g⟩⟩ := trivial_at h' V v
  let l := e.pull c
  let q := pullFrame (c ≫ a) w
  obtain ⟨m, hm, hm'⟩ := basis_preimage (fibreMap f l g y)
    (fibreMap_surjective f hf l g y) (test_point g (𝟙 Y) q y)
  let z : FullFrame L p d (n + 1) Y := ⟨_, const_frame l hm⟩
  let r j := f.hom.app (op Y) (z.val j) - q.val j
  obtain ⟨O, -, ho, hr⟩ := label_open g (𝟙 Y) r y
  let i := inc Y O
  refine ⟨sub Y O, i ≫ c ≫ a, ⟨y, ho⟩, pullFrame i z, ?_, ?_⟩
  · let t : (space (sub Y O)).obj := ⟨y, ho⟩
    have hit : base i t = y := ofRestrict_base_apply _ _ _
    exact (base_apply i (c ≫ a) t).trans ((congrArg (base (c ≫ a)) hit).trans
      ((base_apply c a y).trans ((congrArg (base a) hy).trans hv)))
  intro j
  have he : g.coordinates (𝟙 Y) (r j) y = 0 := by
    dsimp only [r]
    rw [map_sub, sub_apply]
    exact sub_eq_zero.mpr (hm' j)
  have hzero := hr i (range_inc Y O).le j
  rw [he, map_zero] at hzero
  change f.hom.app _ (L.obj.map i.op (z.val j)) = _
  rw [← AddCommGrpCat.comp_apply, f.hom.naturality, AddCommGrpCat.comp_apply, op_comp,
    Functor.map_comp, AddCommGrpCat.comp_apply]
  unfold r at hzero
  rw [map_sub] at hzero
  exact sub_eq_zero.mp hzero

end ScottishEighteen.Affinoid.Site
end
