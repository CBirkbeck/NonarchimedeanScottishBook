module
public import LocalPerfectoid.Questions.Q20.TensorTarget
public import LocalPerfectoid.Questions.Q20.RegionPrefix

/-! # Assembling the canonical Laurent shells over the complement of a trace cut -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open scoped TauCeti.TopCommRingCat
open Filter OpenTensor
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
  UniformSpace Polynomial

variable (p : ℕ) [hp : Fact p.Prime] {A B : Type} [CommRing A] [UniformSpace A]
    [IsUniformAddGroup A] [IsTopologicalRing A] [CompleteSpace A] [T2Space A] [IsTateRing A]
    [IsPerfectoidTateRing p A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G]

set_option maxRecDepth 8000 in
theorem canonical_target (hi : Injective (algebraMap A B))
    (P : PairOfDefinition A) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A))
    (hdiv : w ^ (8 * p) ∣ (p : powerBoundedSubring A))
    (d : powerBoundedSubring A) (hd : (p : A) ∣ (d : A))
    (he : ∀ (S : Type) [CommRing S] [Algebra A S], IsUnit (algebraMap A S d) →
      Algebra.Etale S (S ⊗[A] B))
    (hC : ClosedTarget (d : A) p G B) (ap : EtaleAscent p) :
    HasTarget p G A B := by
  let e (i : ℕ) := 3 * i
  let n (i : ℕ) := p ^ (e i)
  have hne (i : ℕ) : 6 * n i ≤ n (i + 1) := by
    unfold n e
    rw [mul_add, mul_one, pow_add, mul_comm]
    exact Nat.mul_le_mul_left _ (le_trans (by decide : 6 ≤ 2 ^ 3)
      (Nat.pow_le_pow_left hp.out.two_le _))
  have hns : StrictMono n := strictMono_nat_of_lt_succ fun i ↦
    lt_of_lt_of_le (by have : 0 < n i := pow_pos hp.out.pos _; omega) (hne i)
  have hn := hns.monotone
  let c : ℝ := 1 / 2
  have hc : 0 < c := by norm_num [c]
  have hc' : c < 1 := by norm_num [c]
  let π := hw.isUnit.unit
  have hπ : IsTopologicallyNilpotent (π : A) := hw.isTopologicallyNilpotent
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let := normalized hw hc hc'
  let := normalized_ultra hw hc hc'
  let v := normalizedScale hw hc hc'
  have hpow := normalized_pow hw hc hc'
  have h₁ (x : powerBoundedSubring A) : ‖(x : A)‖ ≤ 1 :=
    (hw.isPowerBounded_iff_norm_le_one hpow).mp (mem_powerBoundedSubring.mp x.property)
  have h₂ : ‖(p : A)‖ ≤ c ^ (8 * p) := by
    obtain ⟨z, hz⟩ := hdiv
    have heq : (p : A) = (w : A) ^ (8 * p) * z := by
      simpa only [map_natCast, map_mul, map_pow, Subring.coe_subtype] using
        congrArg (powerBoundedSubring A).subtype hz
    rw [heq]
    apply (norm_mul_le _ _).trans
    have hw' : ‖(w : A) ^ (8 * p)‖ = ‖(w : A)‖ ^ (8 * p) := hpow _ (by have := hp.out.pos; omega)
    rw [hw']
    exact (mul_le_of_le_one_right (by positivity) (h₁ z)).trans
      (pow_le_pow_left₀ (norm_nonneg _) v.small _)

  obtain ⟨W, _, _, _, _, _, _, _, _, _, _, _, _, _, hZ, b, hbg, hb, hbd⟩ := hC
  let := normZ p π hπ hc hc' (d : A)
  have := z_ultra p π hπ hc hc' (d : A)
  let := normU p hc hc' P π d n hπ
  let := normV p hc hc' P π d n hπ
  let := normE p hc hc' P π d n hπ
  let := normF p hc hc' P π d n hπ
  let : ∀ i, Algebra A (E P π d n i) := fun i ↦ (a P π d n i).toAlgebra
  let : ∀ i, Algebra A (F P π d n i) := fun i ↦ (sectionMap (edge P π d (n i))).toAlgebra
  have : ∀ i, IsPerfectoidTateRing p (E P π d n i) :=
    fun i ↦ sections_perfectoid p _ (annulus_open P π d n i)
  have : ∀ i, IsPerfectoidTateRing p (F P π d n i) :=
    fun i ↦ sections_perfectoid p _ (edge_open P π d (n i))
  have : ∀ i, IsUltrametricDist (E P π d n i) :=
    fun i ↦ gauge_ultra p π hπ hc hc' _ (annulus_open P π d n i)
  let vE := fun i ↦ gaugeScale p π hπ hc hc' _ (annulus_open P π d n i)
  let vF := fun i ↦ gaugeScale p π hπ hc hc' _ (edge_open P π d (n i))
  have hl (i) := res_apply (left P π d n hπ hn i)
  have hr (i) := res_apply (right P π d n hπ hn i)
  refine tensor_target (U := U P π d n) (V := V P π d n)
    (E := E P π d n) (F := F P π d n) (Z := Z (d : A)) (W := W) G hi hZ
    v hc hc' vE vF (zScale p π hπ hc hc' d) (z (d : A)) Ideal.Quotient.mk_surjective
    (fun _ ↦ rfl) (fun _ ↦ rfl) rfl
    (fun i ↦ gauge_pow p π hπ hc hc' _ (annulus_open P π d n i))
    (fun i ↦ gauge_pow p π hπ hc hc' _ (edge_open P π d (n i))) (z_pow p π hπ hc hc' d)
    (L P π d n hπ hn) (R P π d n hπ hn) hl hr (fun _ ↦ res_cont _) (fun _ ↦ res_cont _)
    (cuts p hc hc' P π d n hπ hn) (sq_nonneg _)
    (detect_norm p hc hc' P π d n hπ hns.tendsto_atTop)
    b hb hbg d hbd hd (annulus_unit P π d n) he h₁ h₂ e hne
    (annulus_tendsto p hc hc' P π d n hπ hns.tendsto_atTop) ?_ ?_ ap ?_
  · intro i
    rw [show L P π d n hπ hn i (algebraMap A (E P π d n i) d) = _ from hl i d]
    exact edge_bound p hc hc' P π d n hπ i
  · intro i
    rw [show L P π d n hπ hn i (algebraMap A (E P π d n i) d) = _ from hl i d]
    exact edge_inv p hc hc' P π d n hπ i
  · exact prefix_split (B := B) p P π d n hπ hn hd he ap

end ScottishTwenty.Shell.Regions
end
