module

public import LocalPerfectoid.Questions.Q20.CollisionRing
public import LocalPerfectoid.Questions.Q20.RadicalSum
public import LocalPerfectoid.Questions.Q20.TwentyCollision

/-! # Decomposing algebraically compatible tuples into elementary cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Ordinary
open Collision

variable {P Λ : Type} [CommRing P] (t : Λ → P)

abbrev rootIdeal (i j : Λ) := (Ideal.span {t i - t j}).radical

theorem rootIdeal_rad (i j : Λ) : (rootIdeal t i j).IsRadical :=
  Ideal.radical_isRadical _

theorem rootIdeal_symm (i j : Λ) : rootIdeal t i j = rootIdeal t j i := by
  unfold rootIdeal
  rw [← neg_sub (t j), Ideal.span_singleton_neg]

variable (hS : ∀ J : Ideal P, J.IsRadical → SwanSeminormal (P ⧸ J))

include hS in
theorem rootIdeal_triangle (i j k : Λ) :
    rootIdeal t i j ≤ rootIdeal t i k ⊔ rootIdeal t j k := by
  apply le_trans (Ideal.radical_mono _)
  · exact radical_sum hS (rootIdeal_rad _ _ _) (rootIdeal_rad _ _ _)
  rw [Ideal.span_le, Set.singleton_subset_iff]
  exact Submodule.mem_sup.mpr ⟨_, Ideal.le_radical (Ideal.mem_span_singleton_self _), _,
    (rootIdeal t j k).neg_mem (Ideal.le_radical (Ideal.mem_span_singleton_self _)),
    by abel⟩

variable [Fintype Λ]
open scoped Classical

def crossing (K : Λ → Λ → Ideal P) (u : Finset Λ) :=
  cross K u (Finset.univ \ u)

theorem crossing_rad {K : Λ → Λ → Ideal P} (hr : ∀ i j, (K i j).IsRadical)
    (u : Finset Λ) : (crossing K u).IsRadical :=
  radical_finset_inf _ _ fun i ↦ radical_finset_inf _ _ (hr i)

theorem cut_mem (u : Finset Λ) {b : P} (hb : b ∈ crossing (rootIdeal t) u) :
    piece u b ∈ Descent.collision t := by
  intro i j
  have h : b ∈ cross (rootIdeal t) u (Finset.univ \ u) := hb
  have hh (i) (hi : i ∈ u) (j) (hj : j ∉ u) : b ∈ rootIdeal t i j :=
    (mem_cross _).mp h i hi j (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hj⟩)
  change piece u b i - piece u b j ∈ rootIdeal t i j
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;> simp [piece, hi, hj]
  · exact hh i hi j hj
  · rw [rootIdeal_symm]
    exact hh j hj i hi

include hS in
theorem algebraic_cuts (K : Λ → Λ → Ideal P)
    (hr : ∀ i j, (K i j).IsRadical) (hs : ∀ i j, K i j = K j i)
    (ht : ∀ i j k, K i j ≤ K i k ⊔ K j k)
    (z : Λ → P) (hz : ∀ i j, z i - z j ∈ K i j)
    (Q : (Λ → P) → Prop) (h0 : Q 0)
    (hadd : ∀ f g, Q f → Q g → Q (f + g))
    (hcut : ∀ u b, b ∈ crossing K u → Q (piece u b)) : Q z := by
  have hrad (k : Λ) (u v : Finset Λ) : ((cross K u v ⊓ u.inf (K · k)) ⊔
      (cross K u v ⊓ v.inf (K · k))).IsRadical := by
    have hr' : (cross K u v).IsRadical :=
      radical_finset_inf _ _ fun i ↦ radical_finset_inf _ _ (hr i)
    exact radical_sum hS (hr'.inf (radical_finset_inf _ _ (fun i ↦ hr i k)))
      (hr'.inf (radical_finset_inf _ _ (fun i ↦ hr i k)))
  obtain ⟨w, hw, he⟩ := on_finset K hs ht hrad z hz Finset.univ Q h0 hadd
    (fun u _ b hb ↦ hcut u b ((mem_cross K).mpr fun i hi j hj ↦
      hb i hi j (Finset.mem_univ _) (Finset.mem_sdiff.mp hj).2))
  exact (show w = z from funext fun i ↦ he i (Finset.mem_univ _)) ▸ hw

end ScottishTwenty.Ordinary
end
