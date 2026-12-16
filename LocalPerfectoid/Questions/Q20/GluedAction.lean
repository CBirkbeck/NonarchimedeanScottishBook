module
public import LocalPerfectoid.Questions.Q20.BoundaryPullback
public import LocalPerfectoid.Questions.Q20.TraceAction
public import LocalPerfectoid.Questions.Q20.CompletedCover

/-! # Continuous group actions on the glued ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open Function Topology

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 260000


open Filter MulSemiringAction
variable {E F : ℕ → Type} [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)]
    {Z : Type} [NormedCommRing Z] {h : ∀ i, ‖(1:E i)‖ ≤ 1}
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i+1) →+* F i) (θ : Z →+* Corona E h)
    (G : Type) [Group G] [∀ i, MulSemiringAction G (E i)] [∀ i, MulSemiringAction G (F i)]
    [MulSemiringAction G Z] (he : ∀ (g : G) i (x : E i), ‖g • x‖ ≤ ‖x‖)
    (hz : ∀ (g : G) (x : Z), ‖g • x‖ ≤ ‖x‖)
    (hl : ∀ (g : G) i x, L i (g • x) = g • L i x)
    (hr : ∀ (g : G) i x, R i (g • x) = g • R i x)

def Box.act (h : ∀ i, ‖(1:E i)‖ ≤ 1) (g : G) : Box E h →+* Box E h :=
  Box.map h h id (fun i ↦ toRingHom G (E i) g) (he g)

def Corona.act (h : ∀ i, ‖(1:E i)‖ ≤ 1) (g : G) : Corona E h →+* Corona E h :=
  Corona.map h h id tendsto_id (fun i ↦ toRingHom G (E i) g) (he g)

variable (ht : ∀ (g : G) x, θ (g • x) = Corona.act G he h g (θ x))

namespace glued
local notation "P" => glued L R θ

def translate (g : G) : (P) →+* (P) :=
  let f := ((Box.act G he h g).comp ((RingHom.fst _ _).comp (P).subtype)).prod
    ((toRingHom G Z g).comp ((RingHom.snd _ _).comp (P).subtype))
  f.codRestrict (P) (fun x ↦ by
    constructor
    · intro i
      change L i (g • Box.eval i x.val.1) = R i (g • Box.eval (i+1) x.val.1)
      rw [hl,hr,x.property.1]
    · change Corona.act G he h g (Corona.red x.val.1) = θ (g • x.val.2)
      rw [ht,x.property.2])


include he hz hl hr ht in
theorem continuous_action :
    ∃ (_ : MulSemiringAction G (P)) (_ : ContinuousConstSMul G (P)),
      (∀ i (g : G) (x : P), Box.eval i (g • x).val.1 = g • Box.eval i x.val.1) ∧
      (∀ (g : G) (x : P), (g • x).val.2 = g • x.val.2) := by
  let t := translate L R θ G he hl hr ht
  have hn (g : G) (x : P) : ‖t g x‖ ≤ ‖x‖ := by
    apply max_le
    · apply Box.norm_le
      intro i
      exact (he g i _).trans ((Box.eval_le x.val.1 i).trans (norm_fst_le x.val))
    · exact (hz g x.val.2).trans (norm_snd_le x.val)
  have h1 (x : P) : t 1 x = x :=
    Subtype.ext (Prod.ext (Box.ext fun i ↦ one_smul G (Box.eval i x.val.1))
      (one_smul G x.val.2))
  have hm (g k : G) (x : P) : t (g*k) x = t g (t k x) :=
    Subtype.ext (Prod.ext (Box.ext fun i ↦ mul_smul g k (Box.eval i x.val.1))
      (mul_smul g k x.val.2))
  obtain ⟨a,ha⟩ := action G t h1 hm
  refine ⟨a,Solvable.continuous_action G (P) (fun g ↦ ?_),?_,?_⟩
  · exact (contract_continuous (t g) (hn g)).congr fun x ↦ (ha g x).symm
  · intro i g x
    rw [ha]
    rfl
  · intro g x
    rw [ha]
    rfl

end glued

end ScottishTwenty.Shell
end
