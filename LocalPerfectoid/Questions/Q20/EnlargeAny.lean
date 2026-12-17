module
public import LocalPerfectoid.Questions.Q20.ActionAny

/-! # Equivariant Swan enlargement for arbitrary subgroup orders -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable

open Function TauCeti TauCeti.Huber TauCeti.Perfectoid

private theorem inj_of_kernel {D E : Type} [CommRing D] [CommRing E] (f : D →+* E)
    (h : ∀ x, f x = 0 → x = 0) : Injective f :=
  (injective_iff_map_eq_zero f).mpr h

variable {A K B G : Type} [CommRing A] [CommRing K] [CommRing B]
    [Group G] [Algebra K B] [MulSemiringAction G B]
    (H : Subgroup G) [SMulCommClass H K B] [Algebra.IsInvariant K B H] [Fintype H]

/-- The canonical Swan object itself suffices. The ambient group may
move the base, while the prescribed subgroup has exactly this fixed ring. -/
theorem swan_inertia (hK : SwanSeminormal K) (hk : Injective (algebraMap K B))
    (hf : ∀ (q : Ideal K) [q.IsPrime], PerfectField q.ResidueField) :
    let E := SwanObject.ring B
    let _ : Algebra K E := ((algebraMap B E).comp (algebraMap K B)).toAlgebra
    ∃ (_ : MulSemiringAction G E), SMulCommClass H K E ∧ Algebra.IsInvariant K E H ∧
      ∀ (g : G) (b : B), g • algebraMap B E b = algebraMap B E (g • b) := by
  intro E _
  have := Algebra.IsInvariant.isIntegral K B H
  have : IsScalarTower K B E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsIntegral K E := Algebra.IsIntegral.trans B
  let j : B →ₐ[K] E := IsScalarTower.toAlgHom K B E
  have hj : Subintegral (C := B) (B := ↥E) j.toRingHom := SwanObject.subintegral B
  have hs : SwanSeminormal E := SwanObject.swan B
  have := reduced_of_swan hs
  have := reduced_of_swan hK
  have hi : Injective (algebraMap K E) := by
    refine inj_of_kernel (D := K) (E := ↥E) (algebraMap K E) ?_
    intro a ha
    obtain ⟨n,hn⟩ := hj.support (algebraMap K B a) ((j.commutes a).trans ha)
    exact IsReduced.eq_zero a ⟨n,hk (by rw [map_pow,hn,map_zero])⟩
  obtain ⟨act,he⟩ := swan_action G j.toRingHom hj.swanMap hs
  have he' (g : G) (b : B) : g • j b = j (g • b) := he g b
  have hcomm : SMulCommClass H K E := comm_of_fix (A := K) (B := ↥E) (G := ↥H) (fun h a ↦ by
    rw [← j.commutes]
    exact (he' h.val _).trans (congrArg j (smul_algebraMap h a)))
  exact ⟨act,hcomm,swan_fixed_any (B := B) (E := ↥E) (K := K) H hK hf hi j hj.swanMap (fun h ↦ he' h.val),he'⟩

theorem enlarge_perfect_residue [IsReduced B]
    (hK : SwanSeminormal K) (hk : Injective (algebraMap K B))
    (hf : ∀ (q : Ideal K) [q.IsPrime], PerfectField q.ResidueField) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra K E)
      (_ : MulSemiringAction G E) (_ : SMulCommClass H K E) (_ : Algebra.IsInvariant K E H)
      (j : B →ₐ[K] E), Injective j ∧ SwanSeminormal E ∧ ∀ (g : G) (x : B), g • j x = j (g • x) := by
  let E := SwanObject.ring B
  let : Algebra K E := ((algebraMap B E).comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B E := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j : B →ₐ[K] E := IsScalarTower.toAlgHom K B E
  have hj : Injective j := by
    refine inj_of_kernel (D := B) (E := ↥E) j.toRingHom ?_
    exact fun b hb ↦ IsReduced.eq_zero b ((SwanObject.subintegral B).support b hb)
  obtain ⟨act,hc,hI,he⟩ := swan_inertia H hK hk hf
  exact ⟨E,inferInstance,inferInstance,act,hc,hI,j,hj,SwanObject.swan B,he⟩

/-- Equivariant enlargement over a perfectoid intermediate base. No
restriction on the residue characteristics or group order is required. -/
theorem enlarge_any {p : ℕ} [Fact p.Prime] [UniformSpace K] [IsUniformAddGroup K]
    [IsTopologicalRing K] [IsTateRing K] [CompleteSpace K] [T2Space K] [IsPerfectoidTateRing p K]
    [Algebra A B] [Algebra A K] [IsScalarTower A K B]
    [SMulCommClass G A B] [Algebra.IsIntegral A B] [IsReduced B]
    (hK : SwanSeminormal K) (hk : Injective (algebraMap K B)) :
    ∃ (E : Type) (_ : CommRing E) (_ : Algebra K E)
      (_ : MulSemiringAction G E) (_ : SMulCommClass H K E) (_ : Algebra.IsInvariant K E H)
      (j : B →ₐ[K] E), Injective j ∧ SwanSeminormal E ∧ ∀ (g : G) (x : B), g • j x = j (g • x) :=
  enlarge_perfect_residue H hK hk (Descent.perfect_residue p)

end ScottishTwenty.Solvable
end
