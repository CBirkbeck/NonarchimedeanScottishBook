module
public import LocalPerfectoid.Questions.Q20.TowerLabels
public import LocalPerfectoid.Questions.Q20.RadicalGenerator
public import LocalPerfectoid.Questions.Q20.Quartic

/-! # Uniform labels for the roots of a single equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

/-- The roots of a fixed equation over any residue field admit a
finite list of labels in a single perfectoid splitting cover. -/
def Equation (p : ℕ) [Fact p.Prime] (F : A[X]) : Prop :=
  ∃ (D : TowerCover p A) (n : ℕ) (y : Fin n → D.R),
    ∀ (K : Type) [Field K] (g : D.R →+* K) (x : K),
      eval₂ (g.comp (algebraMap A D.R)) x F = 0 → ∃ i, x = g (y i)

theorem equation (F : A[X]) (hF : (F.Monic ∧ F.natDegree ≤ 4) ∨
    ∃ (m : ℕ) (a : A), 0 < m ∧ F = X ^ m - C a) : Equation p F := by
  let R := AdjoinRoot F
  let S := SwanObject.ring R
  let : Algebra A S := ((algebraMap R S).comp (algebraMap A R)).toAlgebra
  have : IsScalarTower A R S := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let j := IsScalarTower.toAlgHom A R S
  let z := AdjoinRoot.root F
  have ht : Split (A := A) (j z) := by
    rcases hF with h | ⟨m, a, hm, h⟩
    · have hz : aeval z F = 0 := AdjoinRoot.eval₂_root F
      exact Ordered.split_quartic (B := ↥S) (p := p) h.1 h.2 (j z)
        (by rw [aeval_algHom_apply, hz, map_zero])
    · subst F
      exact Radical.split_any (p := p) (j := j) hm (SwanObject.swan R)
        (SwanObject.subintegral R) (j z)
  obtain ⟨D, n, y, hy⟩ := ht.labels (p := p)
  refine ⟨D, n, y, ?_⟩
  intro K _ g x hx
  let f := g.comp (algebraMap A D.R)
  let φ := AdjoinRoot.lift f x hx
  obtain ⟨k, hk, _⟩ := SwanObject.universal R (fun _ _ h ↦ SwanAscent.field_root _ _ h) φ
  have he (u : R) : k (j u) = φ u := DFunLike.congr_fun hk u
  have hb : k.comp (algebraMap A S) = f := RingHom.ext fun a ↦ by
    change k (j (algebraMap A R a)) = f a
    rw [he]; exact AdjoinRoot.lift_of hx
  obtain ⟨t, ht⟩ := hy K k g hb
  exact ⟨t, (AdjoinRoot.lift_root hx).symm.trans ((he z).symm.trans ht)⟩

end ScottishTwenty.Solvable
end
