module
public import LocalPerfectoid.Questions.Q15.Digits
public import LocalPerfectoid.Questions.Q15.Surject

/-! # A principal ideal quotient forced by coherence

Over a coherent Witt ring the solutions x of f ∣ g x form a finitely
generated ideal. If f has nonzero reduction and the residue ring is a
valuation domain, this ideal is principal by adic lifting.
-/

@[expose] public section
noncomputable section
namespace ScottishFifteen

open TauCeti WittVector

variable {A : Type} [CommRing A]

private theorem fg_div [IsCoherentRing A] (f g : A) :
    ∃ I : Ideal A, I.FG ∧ ∀ x, x ∈ I ↔ f ∣ g * x := by
  let h : (A × A) →ₗ[A] A := g • LinearMap.fst A A A - f • LinearMap.snd A A A
  have := Module.IsCoherent.ker h
  have hf : h.ker.FG := Module.Finite.iff_fg.mp inferInstance
  refine ⟨h.ker.map (LinearMap.fst A A A), hf.map _, fun x ↦ ?_⟩
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨⟨y, z⟩, hy, rfl⟩
    exact ⟨z, sub_eq_zero.mp (LinearMap.mem_ker.mp hy)⟩
  rintro ⟨z, hz⟩
  exact ⟨(x, z), LinearMap.mem_ker.mpr (sub_eq_zero.mpr hz), rfl⟩

variable {p : ℕ} [Fact p.Prime] {V : Type} [CommRing V] [IsDomain V]
    [CharP V p] [PerfectRing V p] [ValuationRing V]
local notation "R" => WittVector p V

theorem principal_colon [IsCoherentRing R] {f : R} (hf : constantCoeff f ≠ 0)
    (g : R) : ∃ Q : R, ∀ x, f ∣ g * x ↔ Q ∣ x := by
  obtain ⟨I, hI, hx⟩ := fg_div f g
  let ρ : R →ₛₗ[constantCoeff] V :=
    { toFun := constantCoeff
      map_add' := map_add _
      map_smul' := map_mul _ }
  have : RingHomSurjective (constantCoeff : R →+* V) := ⟨constantCoeff_surjective p⟩
  obtain ⟨q, hq⟩ := (IsBezout.isPrincipal_of_FG _ (Submodule.FG.map ρ hI)).principal
  obtain ⟨Q, hQ, he⟩ := Submodule.mem_map.mp
    (show q ∈ Submodule.map ρ I by rw [hq]; exact Submodule.mem_span_singleton_self _)
  let L := Fintype.linearCombination R (fun _ : Fin 1 ↦ Q)
  have hL (u : Fin 1 → R) : L u = Q * u 0 := by
    simp [L, Fintype.linearCombination_apply, mul_comm]
  have hsurj : I ≤ L.range := by
    apply surject_sub (p : R) I L (fun u ↦ by rw [hL]; exact I.mul_mem_right _ hQ)
    intro a ha
    have hh : ρ a ∈ Submodule.map ρ I := Submodule.mem_map.mpr ⟨a, ha, rfl⟩
    rw [hq, Ideal.mem_span_singleton] at hh
    obtain ⟨c, hc⟩ := hh
    obtain ⟨v, rfl⟩ := constantCoeff_surjective p c
    obtain ⟨y, hy⟩ : (p : R) ∣ a - Q * v := by
      rw [p_dvd_iff, map_sub, map_mul, sub_eq_zero]
      rw [← he] at hc
      exact hc
    refine ⟨fun _ ↦ v, ?_⟩
    · refine ⟨y, ?_, by rw [hL]; exact hy⟩
      have hu : (p : R) * y ∈ I := hy ▸ I.sub_mem ha (I.mul_mem_right _ hQ)
      rw [hx, mul_left_comm] at hu
      exact (hx _).mpr (p_regular hf _ hu)
  refine ⟨Q, fun x ↦ (hx x).symm.trans ⟨fun h ↦ ?_, fun h ↦ I.mem_of_dvd h hQ⟩⟩
  obtain ⟨u, rfl⟩ := hsurj h
  exact ⟨u 0, hL u⟩

end ScottishFifteen
end
