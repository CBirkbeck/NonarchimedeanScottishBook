module
public import LocalPerfectoid.Questions.Q18.OrbitSpace

/-! # The stabilizer and Galois property of the orbit tower -/

@[expose] public section
noncomputable section
namespace ScottishEighteen.Frames

open TauCeti CategoryTheory AlgebraicGeometry Opposite PreGaloisCategory
open TauCeti.Huber FiniteEtaleScheme Matrix Affinoid
open scoped FintypeCatDiscrete

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 300000

variable {A Ω : Type} [CommRing A] [Field Ω] [IsSepClosed Ω]
    (x : Spec (.of Ω) ⟶ Spec (.of A))
    [ConnectedSpace (Spec (.of A))]
    {p d : ℕ} [Fact p.Prime]
    (ρ : Aut (fiber x) →* GL (Fin d) ℤ_[p])
    (hc : ∀ i j, Continuous (fun g ↦ ρ g i j))

/-- The algebraic cover as a finite étale scheme. -/
abbrev orbitScheme (n : ℕ) : FiniteEtaleScheme (Spec (.of A)) :=
  (spec (.of A)).obj (op (orbitCover x ρ hc n))

/-- The identification of geometric fibres, with the scheme displayed explicitly. -/
def orbitActionIso (n : ℕ) :
    (functorToContAction (fiber x)).obj (orbitScheme x ρ hc n) ≅ orbit ρ hc n := by
  unfold orbitScheme
  rw [← finiteEtaleCommAlgCatOpEquivFiniteEtaleScheme_functor]
  exact orbitIso x ρ hc n

/-- Every point above x has stabilizer precisely the level kernel. -/
theorem orbit_stabilizer (n : ℕ) (a : (fiber x).obj (orbitScheme x ρ hc n)) :
    MulAction.stabilizer (Aut (fiber x)) a = ((reduce p d n).comp ρ).ker := by
  let e := orbitActionIso x ρ hc n
  let q : (fiber x).obj (orbitScheme x ρ hc n) ⟶ (orbit ρ hc n).obj.V := e.hom.hom.hom
  have hq : Function.Injective q := by
    have he (a : (fiber x).obj (orbitScheme x ρ hc n)) : e.inv.hom.hom (q a) = a :=
      congrArg (fun f ↦ f.hom.hom a) e.hom_inv_id
    exact Function.LeftInverse.injective he
  ext g
  rw [MulAction.mem_stabilizer_iff, ← hq.eq_iff, MonoidHom.mem_ker]
  let b : H ρ n := q a
  have h : q (g • a) = onH ρ n g * b :=
    ConcreteCategory.congr_hom (e.hom.hom.comm g) a
  rw [h]
  change onH ρ n g * b = b ↔ _
  rw [mul_eq_right]
  exact ⟨fun e ↦ congrArg Subtype.val e, fun e ↦ Subtype.ext e⟩

/-- Right translation commutes with left monodromy. -/
def orbitTranslate (n : ℕ) (a : H ρ n) : orbit ρ hc n ⟶ orbit ρ hc n := by
  refine ObjectProperty.homMk (Action.Hom.mk
    (FintypeCat.homMk (fun b : H ρ n ↦ b * a)) ?_)
  intro g
  apply FintypeCat.hom_ext
  intro b
  exact mul_assoc (onH ρ n g) (show H ρ n from b) a

def orbitTranslateIso (n : ℕ) (a : H ρ n) : orbit ρ hc n ≅ orbit ρ hc n where
  hom := orbitTranslate x ρ hc n a
  inv := orbitTranslate x ρ hc n a⁻¹
  hom_inv_id := by
    apply InducedCategory.hom_ext
    apply Action.Hom.ext
    apply FintypeCat.hom_ext
    intro b
    exact mul_inv_cancel_right (show H ρ n from b) a
  inv_hom_id := by
    apply InducedCategory.hom_ext
    apply Action.Hom.ext
    apply FintypeCat.hom_ext
    intro b
    exact inv_mul_cancel_right (show H ρ n from b) a

/-- The finite étale schemes in the tower are Galois objects. -/
theorem orbit_galois (n : ℕ) : PreGaloisCategory.IsGalois (orbitScheme x ρ hc n) := by
  let X := orbitScheme x ρ hc n
  let F := fiber x
  let Φ := functorToContAction F
  let e := orbitActionIso x ρ hc n
  have : PreGaloisCategory.IsConnected X := (isConnected_spec_obj_iff (.of A) _).mpr
    (orbitCover_connected x ρ hc n)
  apply (isGalois_iff_pretransitive F X).mpr
  constructor
  intro a b
  let q : F.obj X ⟶ (orbit ρ hc n).obj.V := e.hom.hom.hom
  let c : H ρ n := (show H ρ n from q a)⁻¹ * (show H ρ n from q b)
  let τ := e ≪≫ orbitTranslateIso x ρ hc n c ≪≫ e.symm
  refine ⟨Aut.of (Φ.preimageIso τ), ?_⟩
  change (Φ.map (Φ.preimage τ.hom)).hom.hom a = b
  rw [Functor.map_preimage]
  have he : e.inv.hom.hom (q b) = b := congrArg (fun f ↦ f.hom.hom b) e.hom_inv_id
  have h : (show H ρ n from q a) * c = (show H ρ n from q b) :=
    mul_inv_cancel_left _ _
  exact (congrArg e.inv.hom.hom h).trans he

end ScottishEighteen.Frames
end
