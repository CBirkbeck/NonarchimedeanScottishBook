module

public import LocalPerfectoid.Questions.Q02.LaurentStep
public import LocalPerfectoid.Questions.Q02.GaussObstruction
public import LocalPerfectoid.Shared.PerfectoidStable

/-!
# Applying the graph calculation to the signed construction

This is a result on the completed localisations of the fibre product.
It applies to every choice of the cut parameter, independently of whether
the proposed charts have yet been identified with two of those localisations.
-/

@[expose] public section
noncomputable section
namespace ScottishBook.Question02.Carry
open TauCeti.Huber TauCeti.Perfectoid Topology Filter
open ScottishBook.Question02.Graph

variable {p : ℕ} {B C D : Type} [NormedCommRing B] [NormedCommRing C]
  [NormedCommRing D] {f : B →+* D} {g : C →+* D}

def square (f : B →+* D) (g : C →+* D) : Graph.Square (equaliser f g) B C D where
  l := (RingHom.fst B C).comp (equaliser f g).subtype
  r := (RingHom.snd B C).comp (equaliser f g).subtype
  f := f
  g := g
  comm a := a.property

theorem strict_square (hf : Continuous f) (hg : Continuous g) {M : ℝ}
    (lift : ∀ d, ∃ y, boundary f g y = d ∧ ‖y‖ ≤ M * ‖d‖) : (square f g).Strict := by
  refine ⟨continuous_fst.comp continuous_subtypeVal,
    continuous_snd.comp continuous_subtypeVal, hf, hg, IsInducing.subtypeVal, ?_, ?_⟩
  · constructor
    · intro a ha ha'
      exact Subtype.ext (Prod.ext ha ha')
    · intro b c h
      exact ⟨⟨(b, c), h⟩, rfl, rfl⟩
    · intro d
      obtain ⟨y, he, -⟩ := lift d
      exact ⟨y.1, y.2, he⟩
  · intro d hd
    choose y he hn using fun i ↦ lift (d i)
    refine ⟨y, he, ?_⟩
    rw [tendsto_zero_iff_norm_tendsto_zero]
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds _
      (fun _ ↦ norm_nonneg _) hn
    simpa only [norm_zero, mul_zero] using hd.norm.const_mul M

variable [IsUltrametricDist B] [IsUltrametricDist C] [IsUltrametricDist D]
  [NormOneClass B] [NormOneClass C] [NormOneClass D] [NormMulClass D]
  [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
  [IsTateRing B] [IsTateRing C] [IsTateRing D] [Fact p.Prime]
  [IsPerfectoidTateRing p B] [IsPerfectoidTateRing p C]
  {K ι : Type*} [NontriviallyNormedField K] [NormedSpace K B] [NormedSpace K C]
  [NormedSpace K D] [SMulCommClass K D D]

/-- Both Laurent localisations of the signed equaliser at an arbitrary cut
are uniform. Here the only perfectoidness inputs are B and C. -/
theorem signed_laurent (hp3 : 3 ≤ p)
    (hub : IsUnit (p : B)) (huc : IsUnit (p : C))
    (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1)
    (hB : IsPowMul (norm : B → ℝ)) (hC : IsPowMul (norm : C → ℝ))
    {δ : ℝ} (hρ : ‖(p : D)‖ ≤ δ) (hs : δ < 1)
    (hf : Continuous f) (hg : Continuous g)
    (hfK : ∀ (a : K) (x : B), f (a • x) = a • f x)
    (hgK : ∀ (a : K) (x : C), g (a • x) = a • g x)
    {z : ι → D} (hz : GaussFamily K z) (T : ∀ i, Change p δ f g (z i))
    (P : PairOfDefinition (equaliser f g)) (t s : equaliser f g) (h : t = 1 ∨ s = 1) :
    letI := ultra_prod (B := B) (C := C)
    IsUniform (Laurent P t s h) := by
  let := ultra_prod (B := B) (C := C)
  let := tate_equaliser f g hub huc hb hc
  let := complete_equaliser hf hg
  have hu : IsUnit (p : D) := by simpa only [map_natCast] using hub.map f
  have H := strict_square hf hg (split Fact.out hp3 hu hρ hs hf hg hfK hgK hz T)
  have _ := LocalPerfectoid.ScottishBook.Step.stable p B
  have _ := LocalPerfectoid.ScottishBook.Step.stable p C
  exact H.uniform_laurent (pow_equaliser f g hB hC) hB hC
    (fun x _ _ ↦ norm_pow x _) P t s h

end ScottishBook.Question02.Carry
end
end
