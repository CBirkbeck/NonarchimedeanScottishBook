module

public import LocalPerfectoid.Questions.Q30.RangeChart

/-!
# Isometric gluing for the uniform annulus

No rationality assumption on the cut is needed for the equalizer.
Matching disc coefficients glue on the ordinary annulus and the isometry
keeps them null. Each fibre condition can then be checked on one side.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range
open Annulus Disc Filter Topology
open Patching.Restricted (ofCoeff)
variable {F : Type} [Field F] {l r u v t : ℝ}

def rawRes (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) : Raw F l r →+* Raw F u v :=
  Patching.Restricted.map 1 (Annulus.res hu h hv) (res_cont hu h hv)

theorem raw_entry (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) (x : Raw F l r) (n : ℕ) :
    entry n (rawRes hu h hv x) = Annulus.res hu h hv (entry n x) := rfl

theorem raw_at (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r)
    (ht : u ≤ t) (ht' : t ≤ v) (x : Raw F l r) :
    atRadius ht ht' (rawRes hu h hv x) = atRadius (hu.trans ht) (ht'.trans hv) x := by
  funext n
  rw [atRadius, raw_entry, ev_res, atRadius]

def restrict (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) : Piece F l r →+* Piece F u v :=
  ((rawRes hu h hv).comp (chart F l r).subtype).codRestrict (chart F u v) (by
    intro x t ht ht'
    change Test t (atRadius ht ht' (rawRes hu h hv x.val))
    rw [raw_at]
    exact x.property _ _ _)

theorem restrict_entry (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) (x : Piece F l r) (n : ℕ) :
    entry n (restrict hu h hv x).val = Annulus.res hu h hv (entry n x.val) := rfl

theorem restrict_le (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) (x : Piece F l r) :
    ‖restrict hu h hv x‖ ≤ ‖x‖ := by
  change ‖(restrict hu h hv x).val‖ ≤ ‖x.val‖
  exact Disc.norm_le fun n ↦ (res_le hu h hv _).trans (entry_bound n x.val)

theorem restrict_cont (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) :
    Continuous (restrict (F := F) hu h hv) :=
  AddMonoidHomClass.continuous_of_bound _ 1 fun x ↦ by
    rw [one_mul]
    exact restrict_le _ _ _ x

theorem restrict_inj (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r) :
    Function.Injective (restrict (F := F) hu h hv) := by
  intro x y he
  exact Subtype.ext (Disc.ext fun n ↦ res_inj hu h hv
    (congrArg (fun z ↦ entry n z.val) he))

theorem restrict_twice {a b : ℝ} (hu : l ≤ u) (h : u ≤ v) (hv : v ≤ r)
    (ha : u ≤ a) (hab : a ≤ b) (hb : b ≤ v) (x : Piece F l r) :
    restrict ha hab hb (restrict hu h hv x) = restrict (hu.trans ha) hab (hb.trans hv) x :=
  Subtype.ext (Disc.ext fun n ↦ res_res hu h hv ha hab hb (entry n x.val))

theorem piece_norm (hl : l ≤ t) (hr : t ≤ r) (x : Piece F l r) :
    ‖x‖ = max ‖restrict le_rfl hl hr x‖ ‖restrict hl hr le_rfl x‖ := by
  refine le_antisymm ?_ (max_le (restrict_le ..) (restrict_le ..))
  change ‖x.val‖ ≤ _
  apply Disc.norm_le
  intro n
  rw [Annulus.norm_cut hl hr]
  exact max_le_max (entry_bound n (restrict le_rfl hl hr x).val)
    (entry_bound n (restrict hl hr le_rfl x).val)

theorem isometry (hl : l ≤ t) (hr : t ≤ r) :
    Isometry (fun x : Piece F l r ↦ (restrict le_rfl hl hr x, restrict hl hr le_rfl x)) := by
  apply (AddMonoidHomClass.isometry_iff_norm
    ((restrict (F := F) le_rfl hl hr).prod (restrict hl hr le_rfl))).mpr
  exact fun x ↦ (piece_norm hl hr x).symm

open Patching in
theorem raw_glue (hl : l ≤ t) (hr : t ≤ r) (x : Raw F l t) (y : Raw F t r)
    (hxy : rawRes hl le_rfl le_rfl x = rawRes le_rfl le_rfl hr y) :
    ∃ z : Raw F l r, rawRes le_rfl hl hr z = x ∧ rawRes hl hr le_rfl z = y := by
  have h (i) : ev hl le_rfl (Restricted.entry x i) = ev le_rfl hr (Restricted.entry y i) :=
    congrArg (fun z ↦ Restricted.entry z i) hxy
  choose z hx hy using fun i ↦ Annulus.glue hl hr _ _ (h i)
  have hz : Tendsto z cofinite (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp_rw [Annulus.norm_cut hl hr, hx, hy]
    simpa using ((Restricted.null x).norm.max (Restricted.null y).norm)
  exact ⟨ofCoeff z hz, Restricted.ext hx, Restricted.ext hy⟩

theorem glue (hl : l ≤ t) (hr : t ≤ r) (x : Piece F l t) (y : Piece F t r)
    (hxy : restrict hl le_rfl le_rfl x = restrict le_rfl le_rfl hr y) :
    ∃ z : Piece F l r, restrict le_rfl hl hr z = x ∧ restrict hl hr le_rfl z = y := by
  obtain ⟨z, hx, hy⟩ := raw_glue hl hr x.val y.val (congrArg Subtype.val hxy)
  refine ⟨⟨z, ?_⟩, Subtype.ext hx, Subtype.ext hy⟩
  intro u hu hu'
  rcases le_total u t with h | h
  · have he := x.property u hu h
    rw [← hx, raw_at] at he
    exact he
  have he := y.property u h hu'
  rw [← hy, raw_at] at he
  exact he

end ScottishThirty.Deformation.Range
end
