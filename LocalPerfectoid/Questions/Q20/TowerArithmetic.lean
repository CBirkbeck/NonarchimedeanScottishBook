module
public import LocalPerfectoid.Questions.Q20.TowerLabels

/-! # Simultaneous labels and elementary operations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Solvable
open Function

open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial

variable {p : ℕ} [hp : Fact p.Prime] {A : Type} [CommRing A]
    [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]
variable {B : Type} [CommRing B] [Algebra A B]

omit [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]
    [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A] in
theorem Labels.map {I : Type} {x : B} {D E : TowerCover p A} {y : I → D.R} (hy : Labels x D y)
    (ι : D.R →ₐ[A] E.R) : Labels x E (fun i ↦ ι (y i)) := by
  intro K _ f g hfg
  apply hy K f (g.comp ι.toRingHom)
  rw [hfg]
  exact RingHom.ext fun a ↦ (congrArg g (ι.commutes a)).symm

theorem Split.simultaneous {I : Type} [Finite I] {x : I → B}
    (h : ∀ i, Split (A := A) (x i)) :
    ∃ (D : TowerCover p A) (n : I → ℕ) (y : ∀ i, Fin (n i) → D.R),
      ∀ i, Labels (x i) D (y i) := by
  choose E n z hz using fun i ↦ (h i).labels (p := p)
  obtain ⟨D, hD⟩ := TowerCover.collect E
  let j := fun i ↦ Classical.choice (hD i)
  exact ⟨D, n, fun i a ↦ j i (z i a), fun i ↦ (hz i).map (j i)⟩

include hp
variable [IsReduced B] {x y : B}

theorem Split.add (hx : Split (A := A) x) (hy : Split (A := A) y) :
    Split (A := A) (x + y) := by
  obtain ⟨D, n, u, hu⟩ := hx.labels (p := p)
  obtain ⟨E, m, v, hv⟩ := hy.labels (p := p)
  obtain ⟨P, ⟨i⟩, ⟨j⟩⟩ := TowerCover.pair D E
  apply Labels.split (D := P) (y := fun t : Fin n × Fin m ↦ i (u t.1) + j (v t.2))
  intro K _ f g hfg
  obtain ⟨a, ha⟩ := hu.map (E := P) i K f g hfg
  obtain ⟨b, hb⟩ := hv.map (E := P) j K f g hfg
  exact ⟨(a, b), by rw [map_add, map_add, ha, hb]⟩

theorem Split.mul (hx : Split (A := A) x) (hy : Split (A := A) y) :
    Split (A := A) (x * y) := by
  obtain ⟨D, n, u, hu⟩ := hx.labels (p := p)
  obtain ⟨E, m, v, hv⟩ := hy.labels (p := p)
  obtain ⟨P, ⟨i⟩, ⟨j⟩⟩ := TowerCover.pair D E
  apply Labels.split (D := P) (y := fun t : Fin n × Fin m ↦ i (u t.1) * j (v t.2))
  intro K _ f g hfg
  obtain ⟨a, ha⟩ := hu.map (E := P) i K f g hfg
  obtain ⟨b, hb⟩ := hv.map (E := P) j K f g hfg
  exact ⟨(a, b), by rw [map_mul, map_mul, ha, hb]⟩

end ScottishTwenty.Solvable
end
