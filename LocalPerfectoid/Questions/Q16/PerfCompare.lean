module
public import LocalPerfectoid.Questions.Q16.PerfAtlas

/-! # Restriction of diamonds to the affinoid basis -/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf.Space
open CategoryTheory Site

variable {p : ℕ} [Fact p.Prime] {A B : Aff p}

section
variable (Y : Sheaf (topology (proTopology p)) (Type 1))

theorem pro_pair_iff (x : Sections Y A) (y : Sections Y B) :
    AtlasPair Y x y ↔ Etale.Kernel (arrow Y x) (arrow Y y) := by
  rw [pair_iff]
  constructor
  · rintro ⟨R, s, t, hs, ht, h, H⟩
    exact ⟨R, s, t, hs, ht, fun Z g ↦ (affine_agree Y x y Z _ _).mp (h Z g),
      fun Z a b e ↦ H Z a b ((affine_agree Y x y Z _ _).mpr e)⟩
  · rintro ⟨R, s, t, hs, ht, h, H⟩
    exact ⟨R, s, t, hs, ht, fun Z g ↦ (affine_agree Y x y Z _ _).mpr (h Z g),
      fun Z a b e ↦ H Z a b ((affine_agree Y x y Z _ _).mp e)⟩

theorem pro_iff : Diamond Y ↔ Etale.Diamond ((basisEquiv _).inverse.obj Y) := by
  constructor
  · rintro ⟨ι, U, v, hv, h⟩
    exact ⟨ι, U, _, ((covers_iff Y U v).mp hv).effective,
      fun i j ↦ (pro_pair_iff Y _ _).mp (h i j)⟩
  · rintro ⟨ι, U, v, hv, h⟩
    let w (i : ι) : Sections Y (U i) := value (J := proTopology p) (v i)
    have hw (i : ι) : arrow Y (w i) = v i := value.symm_apply_apply _
    refine ⟨ι, U, w, (covers_iff Y U w).mpr ?_, fun i j ↦ (pro_pair_iff Y _ _).mpr ?_⟩
    · simp_rw [hw]; exact Etale.lifts v
    · rw [hw, hw]; exact h i j

end

variable (Y : Sheaf (topology (vTopology p)) (Type 1))

theorem v_pair_iff (x : Sections Y A) (y : Sections Y B) :
    AtlasPair Y x y ↔ DiamondRelation (arrow Y x) (arrow Y y) := by
  rw [pair_iff]
  constructor
  · rintro ⟨R, s, t, hs, ht, h, H⟩
    exact ⟨R, s, t, hs, ht, fun Z g ↦ (affine_agree Y x y Z _ _).mp (h Z g),
      fun Z a b e ↦ H Z a b ((affine_agree Y x y Z _ _).mpr e)⟩
  · rintro ⟨R, s, t, hs, ht, h, H⟩
    exact ⟨R, s, t, hs, ht, fun Z g ↦ (affine_agree Y x y Z _ _).mpr (h Z g),
      fun Z a b e ↦ H Z a b ((affine_agree Y x y Z _ _).mp e)⟩

theorem v_iff : Diamond Y ↔ Perf.Diamond ((basisEquiv _).inverse.obj Y) := by
  constructor
  · rintro ⟨ι, U, v, hv, h⟩
    exact ⟨ι, U, _, (covers_iff_lifts _).mpr ((covers_iff Y U v).mp hv),
      fun i j ↦ (v_pair_iff Y _ _).mp (h i j)⟩
  · rintro ⟨ι, U, v, hv, h⟩
    let w (i : ι) : Sections Y (U i) := value (J := vTopology p) (v i)
    have hw (i : ι) : arrow Y (w i) = v i := value.symm_apply_apply _
    refine ⟨ι, U, w, (covers_iff Y U w).mpr ?_, fun i j ↦ (v_pair_iff Y _ _).mpr ?_⟩
    · simp_rw [hw]; exact (covers_iff_lifts v).mp hv
    · rw [hw, hw]; exact h i j

end ScottishSixteen.Support.Perf.Space
end
