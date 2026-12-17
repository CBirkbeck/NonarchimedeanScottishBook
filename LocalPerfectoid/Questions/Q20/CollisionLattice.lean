module

public import LocalPerfectoid.Questions.Q20.TwentyCollision

/-! # The lattice version of the collision lemmas from scottish-book-towers -/

@[expose] public section
open Set Topology
namespace ScottishTwenty
noncomputable section
namespace Collision
open scoped Classical
variable {R : Type*} [CommRing R] {ι α : Type*}
variable (K : ι → ι → Ideal R)
variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The approximation only needs closure of radicals to stay radical and
closed radical ideals to be stable under binary sums. -/
structure LatticeProperties (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Prop where
  closed (I : Ideal R) : closedRadical I.radical.closure
  sums (I J : Ideal R) : IsClosed (I : Set R) → I.IsRadical →
    IsClosed (J : Set R) → J.IsRadical →
    IsClosed ((I ⊔ J : Ideal R) : Set R) ∧ (I ⊔ J).IsRadical

theorem IdealProperties.lattice (h : IdealProperties R) : LatticeProperties R :=
  ⟨h.closed, h.sums⟩

/-- Products of separately approximating elements suffice for the reverse inclusion. -/
theorem LatticeProperties.inf (h : LatticeProperties R) (I J : Ideal R) :
    (I ⊓ J).radical.closure = I.radical.closure ⊓ J.radical.closure := by
  refine le_antisymm (le_inf (closure_radical_mono inf_le_left)
    (closure_radical_mono inf_le_right)) ?_
  intro a ha
  apply (h.closed (I ⊓ J)).2
  refine ⟨2, ?_⟩
  rw [pow_two]
  have hmul (u : R) (hu : u ∈ I.radical) : u * a ∈ (I ⊓ J).radical.closure := by
    refine map_mem_closure (continuous_const.mul continuous_id) ha.2 ?_
    intro v hv
    rw [Ideal.radical_inf]
    exact ⟨I.radical.mul_mem_right _ hu, J.radical.mul_mem_left _ hv⟩
  have hc : IsClosed ((I ⊓ J).radical.closure : Set R) := (h.closed _).1
  have hpre : IsClosed ((fun u : R ↦ u * a) ⁻¹' ((I ⊓ J).radical.closure : Set R)) :=
    hc.preimage (continuous_id.mul continuous_const)
  exact hpre.closure_subset_iff.mpr (fun u hu ↦ hmul u hu) ha.1

theorem LatticeProperties.finset (h : LatticeProperties R) (s : Finset ι) (f : ι → Ideal R) :
    (s.inf f).radical.closure = s.inf fun i ↦ (f i).radical.closure := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.inf_empty, Ideal.radical_top]
    exact Ideal.closure_eq_of_isClosed _ (by simp)
  | insert i s _ ih =>
    rw [Finset.inf_insert, Finset.inf_insert, h.inf, ih]

theorem LatticeProperties.cross (h : LatticeProperties R) (u v : Finset ι) :
    (Collision.cross K u v).radical.closure =
      Collision.cross (fun i j ↦ (K i j).radical.closure) u v := by
  unfold Collision.cross
  simp only [h.finset]

theorem LatticeProperties.triangle (h : LatticeProperties R) {I J L : Ideal R} (he : I ≤ J ⊔ L) :
    I.radical.closure ≤ J.radical.closure ⊔ L.radical.closure := by
  obtain ⟨hc, hr⟩ := h.sums _ _ (h.closed J).1 (h.closed J).2 (h.closed L).1 (h.closed L).2
  have hs (A : Ideal R) : A ≤ A.radical.closure := Ideal.le_radical.trans
    (show A.radical ≤ A.radical.closure from subset_closure)
  have hi := Ideal.radical_mono (he.trans (sup_le_sup (hs J) (hs L)))
  exact hc.closure_subset_iff.mpr (hi.trans hr)

variable [Fintype ι]

/-- Change every congruence modulo a closed radical into simultaneous
congruences modulo the ordinary radicals, to arbitrary precision. -/
theorem density_of_lattice (H : LatticeProperties R) (hsymm : ∀ i j, K i j = K j i)
    (htriangle : ∀ i j k, K i j ≤ K i k ⊔ K j k)
    (z : ι → R) (hz : ∀ i j, z i - z j ∈ (K i j).radical.closure) :
    z ∈ closure {y : ι → R | ∀ i j, y i - y j ∈ (K i j).radical} := by
  let L := fun i j ↦ (K i j).radical.closure
  let M := (exactTuples K).topologicalClosure
  have hsymm' (i j) : L i j = L j i := by unfold L; rw [hsymm]
  have htri (i j k) : L i j ≤ L i k ⊔ L j k := H.triangle (htriangle i j k)
  have hrad (k) (u v : Finset ι) :
      ((cross L u v ⊓ u.inf (L · k)) ⊔ (cross L u v ⊓ v.inf (L · k))).IsRadical := by
    have hcross : closedRadical (cross L u v) :=
      closedRadical_finset _ _ fun _ ↦ closedRadical_finset _ _ fun _ ↦ H.closed _
    have hh (s : Finset ι) : closedRadical (cross L u v ⊓ s.inf (L · k)) :=
      closedRadical_inf hcross (closedRadical_finset _ _ fun _ ↦ H.closed _)
    exact (H.sums _ _ (hh u).1 (hh u).2 (hh v).1 (hh v).2).2
  have hc : ∀ (u : Finset ι), u ⊆ Finset.univ → ∀ a : R,
      (∀ i ∈ u, ∀ j ∈ Finset.univ, j ∉ u → a ∈ L i j) → piece u a ∈ M := by
    intro u _ a ha
    have h : a ∈ (cross K u (Finset.univ \ u)).radical.closure := by
      rw [H.cross, mem_cross]
      intro i hi j hj
      exact ha i hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
    exact map_mem_closure (piece_continuous u) h (exact_piece K hsymm u)
  obtain ⟨w, hw, he⟩ := on_finset L hsymm' htri hrad z hz Finset.univ
    (fun y ↦ y ∈ M) M.zero_mem (fun _ _ ↦ M.add_mem) hc
  have he' : w = z := funext fun i ↦ he i (Finset.mem_univ i)
  exact he' ▸ hw

/-- Lemma 5 for simultaneous ordered roots. The proximity can be imposed
in any prescribed open neighborhood of zero, including the chosen lattice
of precision in a Tate algebra. -/
theorem root_approximation_of_lattice (H : LatticeProperties R) (x : ι → α → R)
    (z : ι → R) (hz : ∀ i j, z i - z j ∈ (equations x i j).radical.closure)
    (U : Set R) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ y : ι → R, (∀ i j, y i - y j ∈ (equations x i j).radical) ∧
      ∀ i, y i - z i ∈ U := by
  have h := density_of_lattice (equations x) H (equations_symm x) (equations_triangle x) z hz
  let V : Set (ι → R) := ⋂ i, (fun y : ι → R ↦ y i - z i) ⁻¹' U
  have ho : IsOpen V := isOpen_iInter_of_finite fun i ↦ hU.preimage
    ((continuous_apply i).sub continuous_const)
  have hv : z ∈ V := mem_iInter.mpr fun i ↦ by simpa using h0
  obtain ⟨y, hy, hh⟩ := mem_closure_iff.mp h V ho hv
  exact ⟨y, hh, mem_iInter.mp hy⟩

end Collision
end
end ScottishTwenty
