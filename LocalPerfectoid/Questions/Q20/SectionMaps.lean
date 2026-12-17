module
public import LocalPerfectoid.Questions.Q20.BoxSections

/-! # Agreement of integral sections on overlaps, including the boundary -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Filter Topology

variable {A B : Type} [NormedCommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsIntegral A B] {E : ℕ → Type} [∀ i, NormedCommRing (E i)]
    (h : ∀ i, ‖(1 : E i)‖ ≤ 1) (hp : ∀ i, IsPowMul (‖·‖ : E i → ℝ))
    (f : ∀ i, B →+* E i) (hf : ∀ i a, ‖f i (algebraMap A B a)‖ ≤ ‖a‖)

variable {F : ℕ → Type} [∀ i, NormedCommRing (F i)] (k : ∀ i, ‖(1 : F i)‖ ≤ 1)
    (σ τ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) (hτ : Tendsto τ atTop atTop)
    (L : ∀ i, E (σ i) →+* F i) (R : ∀ i, E (τ i) →+* F i)
    (hl : ∀ i x, ‖L i x‖ ≤ ‖x‖) (hr : ∀ i x, ‖R i x‖ ≤ ‖x‖)
    (he : ∀ i b, L i (f (σ i) b) = R i (f (τ i) b))

include he in
theorem Box.sections_agree (b : B) :
    Box.map h k σ L hl (Box.sections h hp f hf b) =
      Box.map h k τ R hr (Box.sections h hp f hf b) := by
  apply Box.ext
  intro i
  exact he i b

include he in
theorem Corona.sections_agree (b : B) :
    Corona.map h k σ hσ L hl (Corona.sections h hp f hf b) =
      Corona.map h k τ hτ R hr (Corona.sections h hp f hf b) :=
  congrArg Corona.red (Box.sections_agree h hp f hf k σ τ L R hl hr he b)

variable {G : Type} [SMul G B] [∀ i, SMul G (E i)]
    (hg : ∀ i (g : G) b, f i (g • b) = g • f i b)

include hg in
theorem Box.sections_equivariant [SMul G (Box E h)]
    (heval : ∀ i (g : G) (x : Box E h), Box.eval i (g • x) = g • Box.eval i x)
    (g : G) (b : B) : Box.sections h hp f hf (g • b) = g • Box.sections h hp f hf b := by
  apply Box.ext
  intro i
  rw [heval, Box.eval_sections, Box.eval_sections, hg]

include hg in
theorem Corona.sections_equivariant [SMul G (Box E h)] [SMul G (Corona E h)]
    (heval : ∀ i (g : G) (x : Box E h), Box.eval i (g • x) = g • Box.eval i x)
    (hred : ∀ g : G, ∀ x : Box E h, Corona.red (g • x) = g • Corona.red x)
    (g : G) (b : B) : Corona.sections h hp f hf (g • b) = g • Corona.sections h hp f hf b := by
  rw [Corona.sections_apply, Box.sections_equivariant h hp f hf hg heval g b, hred]
  rfl

end ScottishTwenty.Shell
end
