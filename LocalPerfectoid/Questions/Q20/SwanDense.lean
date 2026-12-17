module
public import LocalPerfectoid.Questions.Q20.SwanLimit
public import LocalPerfectoid.Shared.SharpApproximation

/-! # Perfectoidness of dense images in uniform Tate rings -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Image
open TauCeti TauCeti.Huber TauCeti.Perfectoid LocalPerfectoid.ScottishBook.Step

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    (p : ℕ) [hp : Fact p.Prime] [IsPerfectoidTateRing p A]
    (f : A →+* B) (hf : Continuous f)

local notation "S" => powerBoundedSubring A
local notation "T" => powerBoundedSubring B

private def bounded (hf : Continuous f) : S →+* T :=
  f.restrict (S) (T) fun _ h ↦ mem_powerBoundedSubring.mpr
    ((mem_powerBoundedSubring.mp h).map_of_isTateRing hf.continuousAt)

include hf in
omit [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] in
private theorem good_root {y : A} (hy : Good p y) (Y : T) (hY : f y = Y) :
    ∃ z : T, (p : T) ∣ Y - z ^ p := by
  obtain ⟨u, hu, hi, r, hr, ht⟩ := hy
  let U : S := ⟨u, mem_powerBoundedSubring.mpr hu⟩
  let V : S := ⟨↑u⁻¹, mem_powerBoundedSubring.mpr hi⟩
  have huv : U * V = 1 := Subtype.ext u.val_inv
  let F := bounded f hf
  have he : f (r 1) ^ p = ((Y * F U : T) : B) := by
    rw [← map_pow, ht 0, hr, map_mul, hY]; rfl
  let w : T := ⟨f (r 1), mem_powerBoundedSubring.mpr (IsPowerBounded.of_pow hp.out.ne_zero
    (by rw [he]; exact mem_powerBoundedSubring.mp (Y * F U).property))⟩
  have hw : w ^ p = Y * F U := Subtype.ext he
  obtain ⟨z, hz⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) V
  have hd := dvd_mul_of_dvd_right (map_dvd F hz) (Y * F U)
  rw [map_natCast, map_sub, map_pow, mul_sub, mul_assoc, ← map_mul, huv, map_one, mul_one] at hd
  exact ⟨w * F z, by rw [mul_pow, hw]; exact hd⟩

include hf in
omit [CompleteSpace B] [T2Space B] [IsUniformAddGroup B] in
private theorem near (π : PseudoUniformizerRoots p A) (x : T) (a : A)
    (ha : IsPowerBounded ((x.val - f a) * f (↑π.isPseudoUniformizer_root_zero.isUnit.unit⁻¹))) :
    ∃ z : T, bounded f hf (π.rootPB 0) ∣ x - z ^ p := by
  let d := bounded f hf (π.rootPB 0)
  let u := π.isPseudoUniformizer_root_zero.isUnit.unit
  have hdu : d.val = f u := congrArg f (π.coe_rootPB 0)
  have hem (y : A) (h : IsPowerBounded ((x.val - f y) * f (↑u⁻¹))) :
      ∃ Y : T, f y = Y ∧ d ∣ x - Y := by
    let t : T := ⟨_, mem_powerBoundedSubring.mpr h⟩
    refine ⟨x - d * t, ?_, by rw [sub_sub_cancel]; exact dvd_mul_right d t⟩
    change f y = x.val - d.val * ((x.val - f y) * f (↑u⁻¹))
    rw [hdu, mul_left_comm, ← map_mul, Units.mul_inv, map_one, mul_one, sub_sub_cancel]
  obtain ⟨X, hX, _⟩ := hem a ha
  obtain ⟨y, hy, h⟩ := approximate p a π 0
  have hb := h f hf 1 (by
    rw [inv_one, Units.val_one, mul_one, hX]; exact mem_powerBoundedSubring.mp X.property)
    (by rw [pow_zero, map_one, inv_one, Units.val_one, mul_one]; exact isPowerBounded_one)
  rw [inv_one, Units.val_one, mul_one, map_sub] at hb
  obtain ⟨Y, hY, hY'⟩ := hem y (by
    rw [← sub_add_sub_cancel x.val (f a) (f y), add_mul]
    exact ha.add hb)
  obtain ⟨z, hz⟩ := good_root p f hf hy Y hY
  have hd := map_dvd (bounded f hf) (π.rootPB_pow_dvd 1)
  rw [π.rootPB_succ_pow 0, map_natCast] at hd
  exact ⟨z, by rw [← sub_add_sub_cancel x Y (z ^ p)]; exact dvd_add hY' (hd.trans hz)⟩

include hf in
/-- The lifts need only be bounded after applying the given homomorphism. -/
theorem dense [IsUniform B] (hdense : DenseRange f) : IsPerfectoidTateRing p B := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  let F := bounded f hf
  have hv : IsPseudoUniformizer (F (π.rootPB 1) : B) := by
    change IsPseudoUniformizer (f (π.rootPB 1))
    rw [π.coe_rootPB]; exact (π.isPseudoUniformizer_root _).map hf
  have hd := map_dvd F (π.rootPB_pow_dvd 1)
  rw [map_natCast, map_pow] at hd
  apply IsPerfectoidTateRing.of_surjective (F (π.rootPB 1)) hv hd
  intro x
  rw [← map_pow, π.rootPB_succ_pow 0]
  let c := f (↑π.isPseudoUniformizer_root_zero.isUnit.unit⁻¹)
  let l := fun y : B ↦ (x.val - y) * c
  have hl : Continuous l := (continuous_const.sub continuous_id).mul continuous_const
  obtain ⟨a, ha⟩ := hdense.exists_mem_open ((isOpen_powerBoundedSubring B).preimage hl)
    ⟨x.val, by change l x.val ∈ T; unfold l; rw [sub_self, zero_mul]; exact zero_mem _⟩
  exact near p f hf π x a (mem_powerBoundedSubring.mp ha)

end ScottishTwenty.Image
end
