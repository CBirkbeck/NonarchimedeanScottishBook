module
public import LocalPerfectoid.Questions.Q20.FiniteEnvelope

/-! # Equivariant Swan enlargement over a subgroup-fixed intermediate ring -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology UniformSpace Finset

variable {A K B R G : Type} [CommRing A] [CommRing K] [CommRing B] [CommRing R]
    [Group G] [Algebra K B] [Algebra K R] [MulSemiringAction G B] [MulSemiringAction G R]
    (H : Subgroup G) [SMulCommClass H K B] [Algebra.IsInvariant K B H] [Fintype H]

private def translates (i : B →ₐ[K] R)
    (he : ∀ (g : G) (b : B), g • i b = i (g • b)) : Subalgebra K R where
  carrier := {x | ∀ g : G, g • x ∈ Envelope.ring i.range}
  algebraMap_mem' a g := by
    rw [← i.commutes, he]
    exact Envelope.le _ ⟨_, rfl⟩
  add_mem' hx hy g := by rw [smul_add]; exact (Envelope.ring i.range).add_mem (hx g) (hy g)
  mul_mem' hx hy g := by rw [smul_mul']; exact (Envelope.ring i.range).mul_mem (hx g) (hy g)

private theorem swan_translates [Algebra.IsIntegral K R] [IsReduced R] (i : B →ₐ[K] R)
    (he : ∀ (g : G) (b : B), g • i b = i (g • b)) (hs : SwanSeminormal R) :
    SwanSeminormal (translates i he) := by
  intro a b hab
  obtain ⟨x, hx, hy⟩ := hs a.val b.val (congrArg Subtype.val hab)
  refine ⟨⟨x, ?_⟩, Subtype.ext hx, Subtype.ext hy⟩
  intro g
  let S := Envelope.ring i.range
  let c : S := ⟨g • a.val, a.property g⟩
  let d : S := ⟨g • b.val, b.property g⟩
  have hc : c ^ 3 = d ^ 2 := by
    apply Subtype.ext
    change (g • a.val) ^ 3 = (g • b.val) ^ 2
    rw [← smul_pow', ← smul_pow', ← hx, ← hy, pow_right_comm]
  obtain ⟨y, hy₂, hy₃⟩ := Envelope.swan i.range hs c d hc
  have hh : g • x = y.val := by
    apply swan_unique
    · rw [← smul_pow', hx]
      exact congrArg Subtype.val hy₂.symm
    · rw [← smul_pow', hy]
      exact congrArg Subtype.val hy₃.symm
  change g • x ∈ S
  rw [hh]
  exact y.property

private theorem enlarge_aux [Algebra.IsIntegral K R] [IsReduced R]
    (hK : SwanSeminormal K) (hk : Injective (algebraMap K B))
    (hu : IsUnit (Fintype.card H : K))
    (i : B →ₐ[K] R) (hi : Injective i) (hs : SwanSeminormal R)
    (he : ∀ (g : G) (b : B), g • i b = i (g • b)) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra K E)
      (_ : MulSemiringAction G E) (_ : SMulCommClass H K E) (_ : Algebra.IsInvariant K E H)
      (j : B →ₐ[K] E), Injective j ∧ SwanSeminormal E ∧ ∀ (g : G) (x : B), g • j x = j (g • x) := by
  let E := translates i he
  have hR (g : G) (x : R) (hx : x ∈ E) : g • x ∈ E := by
    intro u
    rw [← mul_smul]
    exact hx _
  let act : MulSemiringAction G E := {
    smul g x := ⟨g • x.val, hR g x.val x.property⟩
    one_smul x := Subtype.ext (one_smul _ _)
    mul_smul g h x := Subtype.ext (mul_smul g h x.val)
    smul_zero g := Subtype.ext (smul_zero g)
    smul_add g x y := Subtype.ext (smul_add g x.val y.val)
    smul_one g := Subtype.ext (smul_one g)
    smul_mul g x y := Subtype.ext (smul_mul' g x.val y.val) }
  have ht (h : H) (k : K) : h • algebraMap K R k = algebraMap K R k := by
    rw [← i.commutes]
    exact (he h.val _).trans (congrArg i (smul_algebraMap h k))
  have : SMulCommClass H K R := comm_of_fix ht
  have hcomm : SMulCommClass H K E := comm_of_fix (fun h k ↦ Subtype.ext (ht h k))
  let j := i.codRestrict E fun x g ↦ by
    rw [he]
    exact Envelope.le _ ⟨_, rfl⟩
  have hKR : Injective (algebraMap K R) :=
    fun x y h ↦ hk (hi (by rw [i.commutes, i.commutes, h]))
  have hInv : Algebra.IsInvariant K E H := by
    constructor
    intro z hz
    have hm : z.val ∈ Envelope.ring i.range := by
      simpa only [one_smul] using z.property 1
    obtain ⟨k, hk⟩ := envelope_fixed hKR hK hu i (fun g ↦ he g.val) hm
      (fun g ↦ congrArg Subtype.val (hz g))
    exact ⟨k, Subtype.ext hk⟩
  exact ⟨E, _, _, act, hcomm, hInv, j, fun _ _ h ↦ hi (congrArg Subtype.val h),
    swan_translates i he hs, fun g x ↦ Subtype.ext (he g x)⟩

/-- The ambient group may move the intermediate base. Intersecting all translates
of the fibrewise envelope preserves the Swan property by uniqueness of roots. -/
theorem enlarge [Algebra A B] [Algebra A K] [IsScalarTower A K B]
    [SMulCommClass G A B] [Algebra.IsIntegral A B] [IsReduced B]
    (hK : SwanSeminormal K) (hk : Injective (algebraMap K B))
    (hu : IsUnit (Fintype.card H : K)) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra K E)
      (_ : MulSemiringAction G E) (_ : SMulCommClass H K E) (_ : Algebra.IsInvariant K E H)
      (j : B →ₐ[K] E), Injective j ∧ SwanSeminormal E ∧ ∀ (g : G) (x : B), g • j x = j (g • x) := by
  obtain ⟨R, _, _, _, _, _, _, i, hi, hR, he⟩ := ambient A B G
  let map := i.toRingHom.comp (algebraMap K B)
  let _ : Algebra K R := map.toAlgebra
  have : IsScalarTower A K R := IsScalarTower.of_algebraMap_eq (fun a ↦ by
    change algebraMap A R a = i (algebraMap K B (algebraMap A K a))
    rw [← IsScalarTower.algebraMap_apply, i.commutes])
  have : Algebra.IsIntegral K R := ⟨fun x ↦ (Algebra.IsIntegral.isIntegral (R := A) x).tower_top⟩
  let j : B →ₐ[K] R := {i.toRingHom with commutes' := fun _ ↦ rfl}
  exact enlarge_aux H hK hk hu j hi hR he

end ScottishTwenty.Solvable
end
