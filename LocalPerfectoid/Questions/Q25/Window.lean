module
public import LocalPerfectoid.Questions.Q25.ChartCylinder

/-! # Perfectoid chart windows on affinoid inverse images -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Rigid
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum TauCeti.Perfectoid
open Function Topology TopologicalSpace CategoryTheory PreAdicSpace
open ScottishBook.Question26 Model Local ScottishTwentyOne.Tilde

variable {X Y : PreAdicSpace.{0}} {F : X ⟶ X} (p : ℕ) [Fact p.Prime]

/-- Choose the depth before choosing the affinoid presentation. At every
later level, every affinoid presentation of this full preimage works. -/
theorem window_eventually (hX : isSheafy X) (h : LocalPathBasis F p)
    (V : Opens X) (z : Paths F.base) (hz : z.val 0 ∈ V)
    (O : Opens (Paths F.base)) (ho : z ∈ O) :
    ∃ m : ℕ, ∀ n ≥ m, ∀ (A : Type) [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
      [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
      (R : Pair A) (W : PairOfDefinition A) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ X) [IsOpenImmersion w],
      Set.range w.base = {x | (F.base)^[n] x ∈ V} →
      ∃ U ∈ spaRationalOpens R.plus, ∃ c : PerfectPathChart F p,
        z ∈ Set.range c.u ∧ Set.range c.u ⊆ (O : Set (Paths F.base)) ∧
        Set.range c.u = {t | t.val n ∈ w.base '' (U : Set (spa R.plus))} := by
  let Z : Opens (Paths F.base) :=
    ⟨{t | t.val 0 ∈ V}, V.isOpen.preimage ((continuous_apply 0).comp continuous_subtypeVal)⟩
  obtain ⟨c, hz', hc⟩ := h z (Z ⊓ O) ⟨hz, ho⟩
  let E : Opens (Paths F.base) := ⟨Set.range c.u, c.hu.isOpen_range⟩
  obtain ⟨m, _, D, hD, hd⟩ := path_cylinder F.base F.base.hom.continuous z E hz' 0
  refine ⟨m, ?_⟩
  intro n hn A _ _ _ _ _ _ _ R W hW w _ hw
  have hz'' : z.val n ∈ Set.range w.base := by
    rw [hw]
    change (F.base)^[n] (z.val n) ∈ V
    rwa [path_at_zero (F := F)]
  obtain ⟨a, ha⟩ := hz''
  let J : Opens (spa R.plus) :=
    ⟨w.base ⁻¹' ((F.base)^[n - m] ⁻¹' (D : Set X)),
     (D.isOpen.preimage (F.base.hom.continuous.iterate _)).preimage w.base.hom.continuous⟩
  have hJ : a ∈ J := by
    change (F.base)^[n - m] (w.base a) ∈ D
    rwa [ha, rewind F.base z m n hn]
  obtain ⟨q, hq, hq', hq''⟩ := exists_presentation_mem_spaBasicOpen_le W hJ
  let U := spaBasicOpen R.plus q.num q.den
  have hr : Set.range (c.L n).base ⊆ Set.range w.base := by
    rintro _ ⟨b, rfl⟩
    rw [hw]
    change (F.base)^[n] ((c.L n).base b) ∈ V
    rw [← c.hl, path_at_zero (F := F)]
    exact (hc (Set.mem_range_self b)).1
  have hs (t : Paths F.base) (ht : t.val n ∈ w.base '' (U : Set (spa R.plus))) :
      t ∈ Set.range c.u := by
    obtain ⟨b, hb, e⟩ := ht
    have hb' : (F.base)^[n - m] (w.base b) ∈ D := hq'' hb
    rw [e, rewind F.base t m n hn] at hb'
    exact hd t hb'
  have hU : U ∈ spaRationalOpens R.plus := spaBasicOpen_mem_spaRationalOpens hq
  obtain ⟨d, he⟩ := c.cylinder R W hW hX n w hr U hU hs
  refine ⟨U, hU, d, ?_, ?_, he⟩
  · rw [he]
    exact ⟨a, hq', ha⟩
  · rw [he]
    exact fun t ht ↦ (hc (hs t ht)).2

/-- If the entire tower over an open is affinoid, every path above it
has a basis of rational cylinder windows carrying dense perfectoid charts. -/
theorem window_basis (T : PathCone F Y) (hX : isSheafy X)
    (ht : TildeCover T) (hY : IsPerfectoidSpace p Y)
    (V : Opens X) (hV : AffinePreimages F V) (z : Paths F.base) (hz : z.val 0 ∈ V)
    (O : Opens (Paths F.base)) (ho : z ∈ O) (N : ℕ) :
    ∃ n ≥ N, ∃ (A : Type) (_ : CommRing A) (_ : UniformSpace A) (_ : IsUniformAddGroup A)
      (_ : IsTopologicalRing A) (_ : IsTateRing A) (_ : CompleteSpace A) (_ : T2Space A)
      (R : Pair A) (_ : IsSheafyForEveryPresentation R.plus)
      (W : PairOfDefinition A) (hW : W.ringOfDefinition ≤ R.plus)
      (w : aff R W hW ⟶ X), IsOpenImmersion w ∧ Set.range w.base = {x | (F.base)^[n] x ∈ V} ∧
      ∃ U ∈ spaRationalOpens R.plus, ∃ c : PerfectPathChart F p,
        z ∈ Set.range c.u ∧ Set.range c.u ⊆ (O : Set (Paths F.base)) ∧
        Set.range c.u = {t | t.val n ∈ w.base '' (U : Set (spa R.plus))} := by
  obtain ⟨m, hm⟩ := window_eventually p hX (local_basis_of_tilde p T hX ht hY) V z hz O ho
  obtain ⟨A, _, _, _, _, _, _, _, R, hR, W, hW, w, hw, he⟩ := hV (max N m)
  exact ⟨max N m, le_max_left _ _, A, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, R, hR, W, hW, w, hw, he,
    hm (max N m) (le_max_right _ _) A R W hW w he⟩

end ScottishTwentyFive.Eventual.Rigid
end
