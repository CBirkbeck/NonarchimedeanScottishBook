module

public import LocalPerfectoid.Questions.Q39.Descent
public import LocalPerfectoid.Questions.Q39.ExactStages
public import LocalPerfectoid.Questions.Q39.LocalStages

/-! # Continuity of sheaf cohomology on a surjective spectral limit

The maps on whole-space cohomology are the usual pullbacks followed by
change of coefficients. Every class is represented on one stage, and a
class on a stage has zero image precisely when it dies at a later stage.
The assumptions concern only the spaces, sheaves and individual germs.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Continuity
open CategoryTheory TopologicalSpace Filter Inverse
universe u v
variable {X Y : TopCat.{u}} {ι : Type v} [Preorder ι]

def topEquiv (F : Ab X) (q : ℕ) (U : Opens X) (h : U = ⊤) : F.H' q U ≃+ F.H q :=
  h.symm ▸ (F.cohomologyPresheafObjIsoH q Limits.isTerminalTop).addCommGroupIsoToAddEquiv

theorem top_natural (f : Y ⟶ X) {F : Ab X} {G : Ab Y} (a : F ⟶ (push f).obj G) (q : ℕ)
    {U : Opens X} {V : Opens Y} (hu : U = ⊤) (hv : V = ⊤) (h : V ≤ (Opens.map f).obj U)
    (z : F.H' q U) :
    whole f a q (topEquiv F q U hu z) = topEquiv G q V hv (Inverse.pull f a q h z) := by
  subst U V
  exact (pull_top f a q z).symm

namespace Coefficients
variable [QuasiSeparatedSpace X] [PrespectralSpace X] [Nonempty ι] [IsDirectedOrder ι]
    {D : Projections X ι} (C : Coefficients D) {F : Ab X}
    (b : ∀ i, C.F i ⟶ (push (D.p i)).obj F)
    (hb : ∀ {i j} (e : i ≤ j), HEq (compose _ _ (C.a e) (b j)) (b i))

omit [Nonempty ι] [IsDirectedOrder ι] in
theorem localZero : C.stages.LocalZero := by
  intro p W i z x hx
  obtain ⟨U, h, hxU, he⟩ := C.positive p W i z x hx
  refine ⟨U, h, hxU, ?_⟩
  filter_upwards [he, D.opens U] with j hj hu
  intro g
  exact (DFunLike.congr_fun (FiniteStage.res_eq (C.F j) (p + 1) (D.mono h hu)) _).trans (hj g hu)

theorem kernel (hk : C.GermKernel b) : (C.cocone b hb).LocalKernel 0 := by
  intro W i z hz x hx
  obtain ⟨U, h, hxU, he⟩ := C.kernel_zero b hk W i z hz x hx
  refine ⟨U, h, hxU, ?_⟩
  filter_upwards [he, D.opens U] with j hj hu
  intro g
  exact (DFunLike.congr_fun (FiniteStage.res_eq (C.F j) 0 (D.mono h hu)) _).trans (hj g hu)

theorem lift (hl : C.GermLift b) : (C.cocone b hb).LocalLift 0 :=
  C.lift_zero b hb hl

variable [CompactSpace X]

include hb in
/-- Comparison on global cohomology. No cohomological hypotheses are needed
on the transition maps. -/
theorem continuity (hk : C.GermKernel b) (hl : C.GermLift b) (q : ℕ) :
    (∀ y : F.H q, ∃ i x, whole (D.p i) (b i) q x = y) ∧
      (∀ i x, whole (D.p i) (b i) q x = 0 ↔
        ∃ (j : ι) (e : i ≤ j), whole (D.t e) (C.a e) q x = 0) := by
  obtain ⟨sur, ker⟩ := (C.cocone b hb).global_comparison C.localZero
    (C.kernel b hb hk) (C.lift b hb hl) q
  have ht (i) : D.W ⊤ i = ⊤ := stageOpen_top _
  let E (i) := topEquiv (C.F i) q (D.W ⊤ i) (ht i)
  have comp (i) (x : (C.F i).H' q (D.W ⊤ i)) : whole _ (b i) q (E i x) =
      (C.cocone b hb).globalMap q i x :=
    top_natural _ (b i) q (ht i) (V := ⊤) rfl (D.cone i ⊤) x
  constructor
  · intro y
    obtain ⟨i, x, hx⟩ := sur y
    exact ⟨i, E i x, (comp i x).trans hx⟩
  intro i z
  obtain ⟨x, rfl⟩ := (E i).surjective z
  rw [comp]
  refine (ker i x).trans ?_
  refine exists_congr fun j ↦ exists_congr fun e ↦ ?_
  have he : whole _ (C.a e) q (E i x) =
    E j ((C.stages.A q ⊤).tr i j e x) :=
      top_natural _ (C.a e) q (ht i) (ht j) (D.tr e ⊤) x
  exact ((E j).map_eq_zero_iff).symm.trans (iff_of_eq (congrArg (· = 0) he.symm))

end Coefficients
end ScottishThirtyNine.Continuity
end
