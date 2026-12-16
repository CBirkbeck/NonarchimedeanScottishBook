module
public import LocalPerfectoid.Questions.Q25.PathRational

/-! # Realization of a cylinder inside a dense perfectoid chart -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

set_option maxHeartbeats 1500000

variable {X : PreAdicSpace.{0}} {F : X ⟶ X} {p : ℕ} [Fact p.Prime]
    (c : PerfectPathChart F p)

theorem PerfectPathChart.restrict_rational (hX : isSheafy X) (U : Opens (spa c.S.plus))
    (hU : U ∈ spaRationalOpens c.S.plus) :
    ∃ d : PerfectPathChart F p, Set.range d.u = c.u '' (U : Set (spa c.S.plus)) := by
  obtain ⟨B,_,_,_,_,_,_,_,hp,S,hS,Q,hQ,j,hj,hU',hf⟩ :=
    perfect_rational_chart c.S c.Q c.hQ p U hU
  have := IsPerfectoidTateRing.isUniform p (R := B)
  let d : PerfectPathChart F p := {
    B := B
    S := S
    hS := hS
    Q := Q
    hQ := hQ
    L := fun n ↦ j ≫ c.L n
    hc := fun n ↦ by rw [Category.assoc,c.hc]
    u := c.u ∘ j.base
    hu := c.hu.comp j.isOpenEmbedding
    hl := fun x n ↦ c.hl (j.base x) n
    hd := stage_refinement F c.S c.Q c.hQ S Q hQ j c.L c.hc hX c.hd hf }
  refine ⟨d,?_⟩
  rw [←hU']
  exact Set.range_comp c.u j.base

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    (R : Pair A) (W : PairOfDefinition A) (hW : W.ringOfDefinition ≤ R.plus)

omit [Fact p.Prime] in
theorem PerfectPathChart.comap_rational (g : c.A ⟶ aff R W hW) (U : Opens (spa R.plus))
    (hU : U ∈ spaRationalOpens R.plus) :
    (Opens.map g.base).obj U ∈ spaRationalOpens c.S.plus := by
  let φ := presentationLimitHomPairHom W c.Q R c.S hW c.hQ g
  have e : g.base = spaComapTopHom φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus := by
    rw [←presentationLimitPreAdicSpacePairComap_base W c.Q hW c.hQ (c.hS.isSheaf c.Q c.hQ) φ]
    unfold φ
    rw [presentationLimitPreAdicSpacePairComap_presentationLimitHomPairHom]
  rw [e]
  exact rational_preimage R c.S φ.toRingHom φ.continuous_toRingHom φ.map_mem_plus hU

/-- A level whose image is contained in an affinoid allows rational cuts on
that level, retaining joint density of finite-level sections. -/
theorem PerfectPathChart.cylinder (hX : isSheafy X) (n : ℕ)
    (w : aff R W hW ⟶ X) [IsOpenImmersion w]
    (hw : Set.range (c.L n).base ⊆ Set.range w.base)
    (U : Opens (spa R.plus)) (hU : U ∈ spaRationalOpens R.plus)
    (hs : ∀ t : Paths F.base, t.val n ∈ w.base '' (U : Set (spa R.plus)) → t ∈ Set.range c.u) :
    ∃ d : PerfectPathChart F p,
      Set.range d.u = {t | t.val n ∈ w.base '' (U : Set (spa R.plus))} := by
  let g := IsOpenImmersion.lift w (c.L n) hw
  have he : g ≫ w = c.L n := IsOpenImmersion.lift_fac _ _ _
  have e (x : c.A) : w.base (g.base x) = (c.u x).val n :=
    (congrArg (fun f ↦ f.base x) he).trans (c.hl x n).symm
  obtain ⟨d,hd⟩ := c.restrict_rational hX _ (c.comap_rational R W hW g U hU)
  refine ⟨d,hd.trans ?_⟩
  ext t
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨g.base x,hx,e x⟩
  · intro ht
    obtain ⟨x,rfl⟩ := hs t ht
    obtain ⟨y,hy,hy'⟩ := ht
    have hxy : y = g.base x := w.isOpenEmbedding.injective (hy'.trans (e x).symm)
    exact ⟨x,show g.base x ∈ U from hxy ▸ hy,rfl⟩

end ScottishTwentyFive.Eventual.Rigid
end
