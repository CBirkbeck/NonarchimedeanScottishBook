module
public import LocalPerfectoid.Questions.Q39.ReduceLists

/-! # Descent and ascent of simultaneous equations under reduction -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Reduction
open TauCeti TauCeti.Huber

variable {B C : Type} [CommRing B] [CommRing C] {R : Subring B} {S : Subring C}
    (π : B →+* C) (hp : Function.Surjective π)
    (hn : ∀ a, π a = 0 → IsNilpotent a) (φ : R →+* S)
    (hφ : ∀ a : R, (φ a : C) = π a) (hs : Function.Surjective φ)
    [TopologicalSpace B] [IsTopologicalRing B] [IsTateRing B]
    (ho : IsOpen (R : Set B)) (hk : ∀ b, π b = 0 → b ∈ R) {j : ℕ}

include hp hn hφ hs ho hk

/-- Reduce the equations for a finite family of cycles, lifting each
cycle before choosing the common refinement. -/
theorem descend (ht : Change.UnitFiniteEquations R j) :
    Change.UnitFiniteEquations S j := by
  obtain ⟨w, hw, H⟩ := ht
  refine ⟨φ w, by rw [hφ]; exact hw.map π, ?_⟩
  intro α _ _ f hf T _ i x hx hc
  choose g hg using fun a ↦ hs (f a)
  have he : φ ∘ g = f := funext hg
  subst f
  have hg' := (unit_list_iff π hp hn φ hφ g).mp hf
  obtain ⟨d, hd, hu⟩ := inside ho hg'
  have h : IsUnit ((φ d : S) : C) := by rw [hφ]; exact hu.map π
  choose z hz hz' ez using fun a ↦ lift_cycle φ hs (left_regular hu) (left_regular h)
    (div_kernel π φ hφ hk hu) g hd (x a) (hx a) (hc a)
  obtain ⟨β, hb, hne, l, hl, hl'⟩ := H g hg' i z hz hz'
  refine ⟨β, hb, hne, φ ∘ l, (unit_list_iff π hp hn φ hφ l).mpr hl, fun a ↦ ?_⟩
  obtain ⟨y, hy, ey⟩ := hl' a
  refine ⟨φ ∘ y, by rw [← Change.map_combine]; exact Change.map_entries φ hy, fun t ↦ ?_⟩
  rw [← Change.map_combine, ← carry_diff, Function.comp_apply, ey, ← ez a]
  simp only [map_mul, map_prod, Function.comp_apply]

omit hp hn in
private theorem lift_solution {α β : Type} [Fintype α] [Fintype β]
    {g : α → R} {h : β → R} (hg : ideal (R.subtype ∘ g) = ⊤)
    (hh' : ideal (R.subtype ∘ h) = ⊤) (w : R) (i : Fin j)
    (x : Cochains R α (i.val + 2)) (hx : Entries g x) (hc : differential g _ x = 0)
    (hz' : ∃ z : Cochains S (α × β) (i.val + 1), Entries (combine (φ ∘ g) (φ ∘ h)) z ∧
      ∀ t, differential (combine (φ ∘ g) (φ ∘ h)) _ z t =
        φ w * ((∏ a, φ (h (t a).2)) * φ (x (Prod.fst ∘ t)))) :
    ∃ y : Cochains R (α × β) (i.val + 1), Entries (combine g h) y ∧
      ∀ t, differential (combine g h) _ y t = w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t)) := by
  obtain ⟨z, hz, ez⟩ := hz'
  rw [← Change.map_combine] at hz ez
  obtain ⟨y, hy, ey⟩ := lift_entries φ hs (combine g h) z hz
  subst z
  have hgh : ideal (R.subtype ∘ combine g h) = ⊤ := by
    rw [Change.map_combine]
    exact Change.unit_product hg hh'
  let v : cycles g 1 (i.val + 2) := ⟨x, (entries_iff g x).mpr hx, LinearMap.mem_ker.mpr
    (by simpa only [pow_one] using hc)⟩
  let u := w • refineCycles g h (le_refl 1) (i.val + 2) v
  have hval (t) : u.val t = w * ((∏ a, h (t a).2) * x (Prod.fst ∘ t)) := by
    change w * (productPull g h 1 1 _ x t) = _
    simp [productPull, pull_apply]
  obtain ⟨b, hb', eb⟩ := correct π φ hφ ho hk hgh u y hy (fun t ↦ by
    change φ (u.val t) = (φ ∘ differential (combine g h) _ y) t
    rw [hval, carry_diff, ez]
    simp only [map_mul, map_prod])
  exact ⟨b, hb', fun t ↦ (congrFun eb t).trans (hval t)⟩

/-- A list chosen for every cycle on the quotient lifts to a single
list over the original ring. Only the primitive depends on the cycle. -/
theorem ascend (ht : Change.UnitEquations S j) : Change.UnitEquations R j := by
  obtain ⟨a, ha, H⟩ := ht
  obtain ⟨w, rfl⟩ := hs a
  refine ⟨w, unit_of_map π hp hn (by rw [← hφ]; exact ha), ?_⟩
  intro α _ _ g hg
  obtain ⟨β, hb, hne, l, hl, hl'⟩ := H (φ ∘ g) ((unit_list_iff π hp hn φ hφ g).mpr hg)
  choose h hh using fun b ↦ hs (l b)
  have el : φ ∘ h = l := funext hh
  subst l
  have hh' := (unit_list_iff π hp hn φ hφ h).mp hl
  refine ⟨β, hb, hne, h, hh', ?_⟩
  intro i x hx hc
  exact lift_solution π φ hφ hs ho hk hg hh' w i x hx hc
    (hl' i _ (Change.map_entries φ hx) (by rw [← carry_diff, hc]; funext t; exact map_zero φ))

/-- The finite-family version also lifts, without any finiteness
or coherence hypothesis on the model. -/
theorem ascend_finite (ht : Change.UnitFiniteEquations S j) :
    Change.UnitFiniteEquations R j := by
  obtain ⟨a, ha, H⟩ := ht
  obtain ⟨w, rfl⟩ := hs a
  refine ⟨w, unit_of_map π hp hn (by rw [← hφ]; exact ha), ?_⟩
  intro α _ _ g hg T _ i x hx hc
  obtain ⟨β, hb, hne, l, hl, hl'⟩ := H (φ ∘ g) ((unit_list_iff π hp hn φ hφ g).mpr hg)
    i (fun a ↦ φ ∘ x a) (fun a ↦ Change.map_entries φ (hx a)) (fun a ↦ by
      rw [← carry_diff, hc]; funext t; exact map_zero φ)
  choose h hh using fun b ↦ hs (l b)
  have el : φ ∘ h = l := funext hh
  subst l
  have hh' := (unit_list_iff π hp hn φ hφ h).mp hl
  exact ⟨β, hb, hne, h, hh', fun a ↦ lift_solution π φ hφ hs ho hk hg hh' w
    (i a) (x a) (hx a) (hc a) (hl' a)⟩

end ScottishThirtyNine.Charts.Reduction
end
