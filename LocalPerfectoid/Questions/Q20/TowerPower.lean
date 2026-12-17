module
public import LocalPerfectoid.Questions.Q20.TowerEquation
public import LocalPerfectoid.Questions.Q20.TowerCompose

/-! # Extending a solvable splitting through an additional equation -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
variable {B : Type} [CommRing B] [Algebra A B]
variable [IsReduced B]

/-- The equation may depend on the geometric point, from a fixed finite
family defined over a single lower cover. -/
theorem split_equations (D : TowerCover p A) {I : Type} [Fintype I] (x : B)
    (F : I → D.R[X]) (hF : ∀ i, Equation p (F i))
    (hx : ∀ (K : Type) [Field K] (f : B →+* K) (g : D.R →+* K),
      f.comp (algebraMap A B) = g.comp (algebraMap A D.R) →
      ∃ i, eval₂ g (f x) (F i) = 0) : Split (A := A) x := by
  classical
  choose E n y hy using fun i ↦ show ∃ (E : TowerCover p D.R) (n : ℕ) (y : Fin n → E.R),
      ∀ (K : Type) [Field K] (h : E.R →+* K) (z : K),
        eval₂ (h.comp (algebraMap D.R E.R)) z (F i) = 0 → ∃ t, z = h (y t) from hF i
  obtain ⟨C, hC⟩ := TowerCover.collect E
  let j := fun i ↦ Classical.choice (hC i)
  obtain ⟨P, g, k, hk⟩ := TowerCover.compose D C
  apply Labels.split (D := P) (y := fun t : Σ i, Fin (n i) ↦ k (j t.1 (y t.1 t.2)))
  intro K _ f h hfh
  obtain ⟨i, hi⟩ := hx K f (h.comp g.toRingHom) (RingHom.ext fun a ↦ by
    change f (algebraMap A B a) = h (g (algebraMap A D.R a))
    rw [g.commutes]; exact DFunLike.congr_fun hfh a)
  let l := (h.comp k).comp (j i).toRingHom
  have hl : l.comp (algebraMap D.R (E i).R) = h.comp g.toRingHom := by
    apply RingHom.ext; intro a
    change h (k (j i (algebraMap D.R (E i).R a))) = h (g a)
    rw [(j i).commutes]
    exact congrArg h (DFunLike.congr_fun hk a)
  obtain ⟨t, ht⟩ := hy i K l (f x) (by rw [hl]; exact hi)
  exact ⟨⟨i, t⟩, ht⟩

include hp in
theorem Split.power {m : ℕ} (hm : 0 < m) (x : B) (h : Split (A := A) (x ^ m)) :
    Split (A := A) x := by
  obtain ⟨D, n, y, hy⟩ := h.labels (p := p)
  apply split_equations D x (fun i ↦ X ^ m - C (y i))
    (fun i ↦ equation _ (.inr ⟨m, y i, hm, rfl⟩))
  intro K _ f g hfg
  obtain ⟨i, hi⟩ := hy K f g hfg
  rw [map_pow] at hi
  exact ⟨i, by rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, hi, sub_self]⟩

end ScottishTwenty.Solvable
end
