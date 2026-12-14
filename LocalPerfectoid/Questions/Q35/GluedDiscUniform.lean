module

public import LocalPerfectoid.Questions.Q35.GluedDiscRing
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionLift

/-!
# Uniformity and Hausdorff separation for the polynomial discs
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
open TauCeti.Huber Polynomial
open scoped Pointwise Topology

variable {K : Type} [NontriviallyNormedField K] (d : Data K)

theorem coord_agree (i : ℕ) (a : K) (ha : a ∈ d.S i) (z : d.A) :
    (d.coord i false z).eval a = (d.coord i true z).eval a := by
  obtain ⟨n, hn⟩ := z.property
  have he : (d.coord i false (z * (d.u : d.A)^n)).eval a =
      (d.coord i true (z * (d.u : d.A)^n)).eval a := hn.1 i a ha
  simp only [map_mul, map_pow, coord_u, eval_mul, eval_pow, eval_C] at he
  exact mul_right_cancel₀ (pow_ne_zero _ d.nonzero) he

theorem coord_le_one (i : ℕ) (b : Bool) (v : K[X] → ℝ) (hv : DiscVal v)
    (z : d.A) (hz : IsPowerBounded z) : v (d.coord i b z) ≤ 1 := by
  obtain ⟨n, hn⟩ := (isPowerBounded_iff.mp hz).exists_pow_mul_subset
    d.u_topNil (d.L_open.mem_nhds (zero_mem _))
  by_contra! h
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / ‖d.π‖ ^ n) h
  have hu : (d.u : d.A)^n * z^m ∈ d.L :=
    hn (Set.mem_mul.mpr ⟨_,rfl,_,⟨m,rfl⟩,rfl⟩)
  have ht : v (d.coord i b ((d.u : d.A)^n * z^m)) ≤ 1 := hu.2 i b v hv
  rw [map_mul, map_pow, map_pow, coord_u, hv.mul, hv.toUltra.pow, hv.toUltra.pow, hv.c] at ht
  exact ((div_lt_iff₀' (pow_pos d.pos n)).mp hm).not_ge ht

theorem mem_L_iff (z : d.A) : z ∈ d.L ↔ IsPowerBounded z :=
  ⟨fun h => d.L_bounded.isPowerBounded_of_mem h,
   fun hz => ⟨fun i a ha => d.coord_agree i a ha z, fun i b v hv => d.coord_le_one i b v hv z hz⟩⟩

scoped instance : IsUniform d.A :=
  isUniform_iff.mpr (d.L_bounded.subset (fun z hz => (d.mem_L_iff z).mpr hz))

/-- Any pair can be tested on its two branches. -/
def branch (i : ℕ) : Branch d.u d.w d.π where
  S := d.S i
  size := d.size i
  sep := d.sep i
  left := d.coord i false
  right := d.coord i true
  lu := rfl
  ru := rfl
  lw := rfl
  rw := rfl
  agree := d.coord_agree i
  bound v hv z hz := ⟨d.coord_le_one i false v hv z hz, d.coord_le_one i true v hv z hz⟩

scoped instance [IsUltrametricDist K] : T2Space d.A := by
  apply IsTopologicalAddGroup.t2Space_of_zero_sep
  intro z hz
  by_contra! h
  apply hz
  apply Subtype.ext
  funext i b
  change d.coord i b z = 0
  obtain ⟨v, hv, _, hv0⟩ := exists_discGauss (0 : K) (by simp) 1 zero_lt_one le_rfl
  apply (hv0 _).mp
  by_contra hne
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (lt_of_le_of_ne (hv.nonneg _) (Ne.symm hne)) d.small
  have hb := hasBasis_nhds_zero_awayTopology (π := d.p) (A := d.A)
  obtain ⟨a,ha⟩ := mem_awayNhd.mp (h _ (hb.mem_of_mem (i := n) trivial))
  rw [map_mul, map_pow] at ha
  change (d.u : d.A)^n * (a : d.A) = z at ha
  rw [← ha, map_mul, map_pow, coord_u, hv.mul, hv.toUltra.pow, hv.c] at hn
  exact hn.not_ge (mul_le_of_le_one_right (pow_pos d.pos n).le (a.property.2 i b v hv))

end LocalPerfectoid.ScottishBook.Obstruction.GluedDisc.Data
