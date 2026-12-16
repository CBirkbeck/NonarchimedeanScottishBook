module
public import LocalPerfectoid.Questions.Q20.OrbitCompare
public import LocalPerfectoid.Questions.Q20.Inertia
public import LocalPerfectoid.Questions.Q20.Residues

/-! # Fixed elements of a Swan extension by geometric conjugacy -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

set_option maxHeartbeats 1200000

variable {K B E G : Type} [CommRing K] [CommRing B] [CommRing E]
    [Group G] [MulSemiringAction G B]

/-- A group action extends to the Swan object, even when it moves a
distinguished intermediate algebra. -/
theorem swan_action (G : Type) [Group G] [MulSemiringAction G B]
    (j : B →+* E) (hj : SwanMap j) (hs : SwanSeminormal E) :
    ∃ (_ : MulSemiringAction G E), ∀ (g : G) (b : B), g • j b = j (g • b) := by
  have := reduced_of_swan hs
  choose v hv using fun g : G ↦ hj.lift hs (j.comp (MulSemiringAction.toRingHom G B g))
  have he (g : G) (b : B) : v g (j b) = j (g • b) := DFunLike.congr_fun (hv g) b
  have h1 : v 1 = RingHom.id E := hj.unique _ _ (fun b ↦ by
    rw [he,one_smul,RingHom.id_apply])
  have hm (g h : G) : v (g*h) = (v g).comp (v h) := hj.unique _ _ (fun b ↦ by
    rw [RingHom.comp_apply,he,he,he,mul_smul])
  let act : MulSemiringAction G E := {
    smul g x := v g x
    one_smul x := DFunLike.congr_fun h1 x
    mul_smul g h x := DFunLike.congr_fun (hm g h) x
    smul_zero g := map_zero (v g)
    smul_add g := map_add (v g)
    smul_one g := map_one (v g)
    smul_mul g := map_mul (v g) }
  exact ⟨act,he⟩

/-- For any finite group, subintegral enlargement preserves the fixed
base when the latter is Swan-seminormal with perfect residue fields. -/
theorem swan_fixed_any (G : Type) [Group G] [Fintype G] [MulSemiringAction G B]
    [MulSemiringAction G E] [Algebra K B] [Algebra K E] [Algebra.IsIntegral K E]
    [IsReduced E] [Algebra.IsInvariant K B G] (hK : SwanSeminormal K)
    (hf : ∀ (q : Ideal K) [q.IsPrime], PerfectField q.ResidueField)
    (hi : Injective (algebraMap K E)) (j : B →ₐ[K] E) (hj : SwanMap j.toRingHom)
    (he : ∀ (g : G) (b : B), g • j b = j (g • b)) : Algebra.IsInvariant K E G := by
  constructor
  intro z hz
  apply Descent.geometric hi hK hf
  intro L _ _ f g hfg
  obtain ⟨s,hs⟩ := Vertical.conjugate (A := K) G (f.comp j.toRingHom) (g.comp j.toRingHom)
    (RingHom.ext fun a ↦ by
      change f (j (algebraMap K B a)) = g (j (algebraMap K B a))
      rw [j.commutes]
      exact DFunLike.congr_fun hfg a)
  have h : f = g.comp (MulSemiringAction.toRingHom G E s) := hj.unique _ _ (fun c ↦ by
    change f (j c) = g (s • j c)
    rw [he]
    exact hs c)
  exact (DFunLike.congr_fun h z).trans (congrArg g (hz s))

end ScottishTwenty.Solvable
end
