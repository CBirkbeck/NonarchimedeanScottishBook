module

public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Topology.Algebra.Ring.Ideal

@[expose] public section
open Set Topology
namespace ScottishTwenty
noncomputable section
namespace Collision

variable {R : Type*} [CommRing R] {ι α : Type*}

/-!
# Simultaneous approximation preserving root collisions

Decompose compatible functions on a finite set into elementary
functions supported on cuts. Distributivity comes from testing a
radical sum of ideals at prime ideals. Density then follows by
approximating one coefficient in a finite intersection at a time.
-/

open scoped Classical

/-- An elementary tuple, constant on a finite set and zero elsewhere. -/
def piece (u : Finset ι) (a : R) (i : ι) := if i ∈ u then a else 0

variable (K : ι → ι → Ideal R)

def cross (u v : Finset ι) : Ideal R :=
  u.inf fun i ↦ v.inf (K i ·)

theorem mem_cross {u v : Finset ι} {a : R} :
    a ∈ cross K u v ↔ ∀ i ∈ u, ∀ j ∈ v, a ∈ K i j := by
  simp only [cross, Submodule.mem_finsetInf]

/-- Distribute the two finite intersections over the cut. -/
theorem split (htriangle : ∀ i j k, K i j ≤ K i k ⊔ K j k)
    (k : ι) (u v : Finset ι)
    (hrad : ((cross K u v ⊓ u.inf (K · k)) ⊔
      (cross K u v ⊓ v.inf (K · k))).IsRadical)
    (a : R) (ha : ∀ i ∈ u, ∀ j ∈ v, a ∈ K i j) :
    ∃ b c : R, b + c = a ∧ (∀ i ∈ u, b ∈ K i k) ∧ (∀ j ∈ v, c ∈ K j k) ∧
      (∀ i ∈ u, ∀ j ∈ v, b ∈ K i j) ∧ (∀ i ∈ u, ∀ j ∈ v, c ∈ K i j) := by
  have hm : a ∈ (cross K u v ⊓ u.inf (K · k)) ⊔ (cross K u v ⊓ v.inf (K · k)) := by
    apply hrad
    rw [Ideal.radical_eq_sInf]
    apply Ideal.mem_sInf.mpr
    intro q hq
    obtain ⟨h, hp⟩ := hq
    by_cases hq' : cross K u v ≤ q
    · exact hq' ((mem_cross K).mpr ha)
    obtain ⟨i,hi,hi'⟩ := hp.inf_le'.mp ((hp.inf_le.mp (le_sup_left.trans h)).resolve_left hq')
    obtain ⟨j,hj,hj'⟩ := hp.inf_le'.mp ((hp.inf_le.mp (le_sup_right.trans h)).resolve_left hq')
    exact (htriangle i j k).trans (sup_le hi' hj') (ha i hi j hj)
  obtain ⟨b,hb,c,hc,he⟩ := Submodule.mem_sup.mp hm
  exact ⟨b,c,he,Submodule.mem_finsetInf.mp hb.2,Submodule.mem_finsetInf.mp hc.2,
    (mem_cross K).mp hb.1,(mem_cross K).mp hc.1⟩

/-- Any additive property of elementary tuples extends to every tuple
with the given collision constraints, on the specified finite set. -/
theorem on_finset (hsymm : ∀ i j, K i j = K j i)
    (htriangle : ∀ i j k, K i j ≤ K i k ⊔ K j k)
    (hrad : ∀ (k : ι) (u v : Finset ι), ((cross K u v ⊓ u.inf (K · k)) ⊔
      (cross K u v ⊓ v.inf (K · k))).IsRadical)
    (z : ι → R) (hz : ∀ i j, z i - z j ∈ K i j)
    (s : Finset ι) (P : (ι → R) → Prop) (h0 : P 0)
    (hadd : ∀ f g : ι → R, P f → P g → P (f + g))
    (hcut : ∀ (u : Finset ι), u ⊆ s → ∀ a : R,
      (∀ i ∈ u, ∀ j ∈ s, j ∉ u → a ∈ K i j) → P (piece u a)) :
    ∃ w : ι → R, P w ∧ ∀ i ∈ s, w i = z i := by
  induction s using Finset.induction_on generalizing P with
  | empty => exact ⟨_,h0,by simp⟩
  | @insert k s hk ih =>
    let P' : (ι → R) → Prop := fun y ↦ ∃ w, P w ∧
      (∀ i ∈ s, w i = y i) ∧ ∀ i ∈ s, w i - w k ∈ K i k
    have h0' : P' 0 := ⟨_,h0,fun _ _ ↦ rfl,by simp⟩
    have hadd' : ∀ f g, P' f → P' g → P' (f + g) := by
      rintro f g ⟨u,hu,he,hk⟩ ⟨v,hv,hf,hl⟩
      refine ⟨_,hadd u v hu hv,fun i hi ↦ congrArg₂ (· + ·) (he i hi) (hf i hi),?_⟩
      intro i hi
      rw [Pi.add_apply, Pi.add_apply, add_sub_add_comm]
      exact (K i k).add_mem (hk i hi) (hl i hi)
    have hcut' : ∀ (u : Finset ι), u ⊆ s → ∀ a : R,
        (∀ i ∈ u, ∀ j ∈ s, j ∉ u → a ∈ K i j) → P' (piece u a) := by
      intro u hu a ha
      obtain ⟨b,c,he,hb,hc,hb₀,hc₀⟩ := split K htriangle k u (s \ u) (hrad _ _ _) a
        fun i hi j hj ↦ ha i hi j (Finset.mem_sdiff.mp hj).1 (Finset.mem_sdiff.mp hj).2
      have hku : k ∉ u := fun h ↦ hk (hu h)
      have hPb : P (piece u b) := by
        refine hcut u (hu.trans (Finset.subset_insert k s)) b ?_
        intro i hi j hj hj'
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hb i hi
        · exact hb₀ i hi j (Finset.mem_sdiff.mpr ⟨hj,hj'⟩)
      have hPc : P (piece (insert k u) c) := by
        refine hcut _ (Finset.insert_subset_insert k hu) c ?_
        intro i hi j hj hj'
        have hj₁ := (not_or.mp (mt Finset.mem_insert.mpr hj')).1
        have hj₂ := (not_or.mp (mt Finset.mem_insert.mpr hj')).2
        have hj₃ := (Finset.mem_insert.mp hj).resolve_left hj₁
        have hck := hc j (Finset.mem_sdiff.mpr ⟨hj₃,hj₂⟩)
        rcases Finset.mem_insert.mp hi with rfl | hi
        · rwa [hsymm]
        · exact hc₀ i hi j (Finset.mem_sdiff.mpr ⟨hj₃,hj₂⟩)
      refine ⟨_,hadd _ _ hPb hPc,?_,?_⟩
      · intro i hi
        have hik : i ≠ k := by rintro rfl; contradiction
        by_cases h : i ∈ u <;> simp [piece,h,hik,he]
      · intro i hi
        have hik : i ≠ k := by rintro rfl; contradiction
        by_cases h : i ∈ u
        · simpa [piece,h,hik,hku] using hb i h
        · simpa [piece,h,hik,hku] using (K i k).neg_mem (hc i (Finset.mem_sdiff.mpr ⟨hi,h⟩))
    obtain ⟨y,⟨w,hw,hy,hk'⟩,hz'⟩ := ih P' h0' hadd' hcut'
    have he (i) (hi : i ∈ s) : w i = z i := (hy i hi).trans (hz' i hi)
    have hstep : P (piece {k} (z k - w k)) := by
      refine hcut _ (by simp) _ ?_
      intro i hi j hj hj'
      obtain rfl := Finset.mem_singleton.mp hi
      have hj₁ := (Finset.mem_insert.mp hj).resolve_left (by simpa using hj')
      rw [hsymm]
      have hh := (K j i).sub_mem (hk' j hj₁) (hz j i)
      rwa [he j hj₁,sub_sub_sub_cancel_left] at hh
    refine ⟨_,hadd _ _ hw hstep,?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · simp [piece]
    · have hik : i ≠ k := by rintro rfl; contradiction
      simp [piece,hik,he i hi]

variable [TopologicalSpace R] [IsTopologicalRing R]

/-- The ideal-theoretic input of Proposition 3 and Lemma 4. -/
structure IdealProperties (R : Type*) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    Prop where
  by_primes (I : Ideal R) :
    I.radical.closure = sInf {q : Ideal R | I ≤ q ∧ IsClosed (q : Set R) ∧ q.IsPrime}
  sums (I J : Ideal R) : IsClosed (I : Set R) → I.IsRadical →
    IsClosed (J : Set R) → J.IsRadical →
    IsClosed ((I ⊔ J : Ideal R) : Set R) ∧ (I ⊔ J).IsRadical

abbrev closedRadical (I : Ideal R) := IsClosed (I : Set R) ∧ I.IsRadical

omit [IsTopologicalRing R] in
theorem closedRadical_inf {I J : Ideal R} (h : closedRadical I) (g : closedRadical J) :
    closedRadical (I ⊓ J) := ⟨h.1.inter g.1,h.2.inf g.2⟩

omit [IsTopologicalRing R] in
theorem closedRadical_finset (s : Finset ι) (f : ι → Ideal R) (h : ∀ i, closedRadical (f i)) :
    closedRadical (s.inf f) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty]
    exact ⟨by simp,le_top⟩
  | insert i s _ ih =>
    rw [Finset.inf_insert]
    exact closedRadical_inf (h i) ih

theorem IdealProperties.closed (h : IdealProperties R) (I : Ideal R) :
    closedRadical I.radical.closure := by
  refine ⟨by rw [Ideal.coe_closure]; exact isClosed_closure,?_⟩
  rw [h.by_primes]
  apply le_sInf
  intro q hq
  exact (Ideal.radical_mono (sInf_le hq)).trans hq.2.2.isRadical

theorem closure_radical_mono {I J : Ideal R} (e : I ≤ J) :
    I.radical.closure ≤ J.radical.closure :=
  closure_mono (Ideal.radical_mono e)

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
  obtain ⟨hc,hr⟩ := h.sums _ _ (h.closed J).1 (h.closed J).2 (h.closed L).1 (h.closed L).2
  have hs (A : Ideal R) : A ≤ A.radical.closure := Ideal.le_radical.trans
    (show A.radical ≤ A.radical.closure from subset_closure)
  have hi := Ideal.radical_mono (he.trans (sup_le_sup (hs J) (hs L)))
  exact hc.closure_subset_iff.mpr (hi.trans hr)

theorem IdealProperties.inf (h : IdealProperties R) (I J : Ideal R) :
    (I ⊓ J).radical.closure = I.radical.closure ⊓ J.radical.closure :=
  h.lattice.inf I J

theorem IdealProperties.finset (h : IdealProperties R) (s : Finset ι) (f : ι → Ideal R) :
    (s.inf f).radical.closure = s.inf fun i ↦ (f i).radical.closure :=
  h.lattice.finset s f

theorem IdealProperties.cross (h : IdealProperties R) (u v : Finset ι) :
    (Collision.cross K u v).radical.closure =
      Collision.cross (fun i j ↦ (K i j).radical.closure) u v :=
  LatticeProperties.cross K h.lattice u v

theorem IdealProperties.triangle (h : IdealProperties R) {I J L : Ideal R} (he : I ≤ J ⊔ L) :
    I.radical.closure ≤ J.radical.closure ⊔ L.radical.closure :=
  h.lattice.triangle he

/-- Tuples respecting collisions on all algebraic points. -/
def exactTuples : AddSubgroup (ι → R) where
  carrier := {y | ∀ i j, y i - y j ∈ (K i j).radical}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i j
    rw [Pi.add_apply,Pi.add_apply,add_sub_add_comm]
    exact (K i j).radical.add_mem (ha i j) (hb i j)
  neg_mem' := by
    intro a ha i j
    rw [Pi.neg_apply,Pi.neg_apply,← neg_sub_neg,neg_neg,neg_neg]
    simpa only [neg_sub] using (K i j).radical.neg_mem (ha i j)

omit [IsTopologicalRing R] in
theorem piece_continuous (u : Finset ι) : Continuous (piece u : R → ι → R) := by
  apply continuous_pi
  intro i
  by_cases hi : i ∈ u
  · simp only [piece,ite_eq_left hi]
    exact continuous_id
  · simp only [piece,ite_eq_right hi]
    exact continuous_const

variable [Fintype ι]

omit [TopologicalSpace R] [IsTopologicalRing R] in
theorem exact_piece (hsymm : ∀ i j, K i j = K j i) (u : Finset ι) :
    MapsTo (piece u) ((cross K u (Finset.univ \ u)).radical : Set R)
      (exactTuples K : Set (ι → R)) := by
  intro a ha i j
  have h (i) (hi : i ∈ u) (j) (hj : j ∉ u) : a ∈ (K i j).radical := by
    apply Ideal.radical_mono _ ha
    exact (Finset.inf_le hi).trans (Finset.inf_le
      (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,hj⟩))
  by_cases hi : i ∈ u <;> by_cases hj : j ∈ u <;> simp [piece,hi,hj]
  · exact h i hi j hj
  · rw [hsymm]
    exact h j hj i hi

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
  obtain ⟨w,hw,he⟩ := on_finset L hsymm' htri hrad z hz Finset.univ
    (fun y ↦ y ∈ M) M.zero_mem (fun _ _ ↦ M.add_mem) hc
  have he' : w = z := funext fun i ↦ he i (Finset.mem_univ i)
  exact he' ▸ hw

theorem density (H : IdealProperties R) (hsymm : ∀ i j, K i j = K j i)
    (htriangle : ∀ i j k, K i j ≤ K i k ⊔ K j k)
    (z : ι → R) (hz : ∀ i j, z i - z j ∈ (K i j).radical.closure) :
    z ∈ closure {y : ι → R | ∀ i j, y i - y j ∈ (K i j).radical} :=
  density_of_lattice K H.lattice hsymm htriangle z hz

/-- The simultaneous collision ideal for two ordered root choices. -/
def equations (x : ι → α → R) (i j : ι) : Ideal R :=
  Ideal.span (Set.range (fun a ↦ x i a - x j a))

omit [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι] in
theorem equations_symm (x : ι → α → R) (i j : ι) :
    equations x i j = equations x j i := by
  have h (u v : ι) : equations x u v ≤ equations x v u := by
    apply Ideal.span_le.mpr
    rintro _ ⟨a,rfl⟩
    dsimp only
    rw [← neg_sub (x v a) (x u a)]
    exact (equations x v u).neg_mem (Ideal.subset_span ⟨a,rfl⟩)
  exact le_antisymm (h i j) (h j i)

omit [TopologicalSpace R] [IsTopologicalRing R] [Fintype ι] in
theorem equations_triangle (x : ι → α → R) (i j k : ι) :
    equations x i j ≤ equations x i k ⊔ equations x j k := by
  apply Ideal.span_le.mpr
  rintro _ ⟨a,rfl⟩
  dsimp only
  rw [← sub_sub_sub_cancel_right (x i a) (x j a) (x k a)]
  have hi : x i a - x k a ∈ equations x i k := Ideal.subset_span ⟨a,rfl⟩
  have hj : x j a - x k a ∈ equations x j k := Ideal.subset_span ⟨a,rfl⟩
  exact (equations x i k ⊔ equations x j k).sub_mem
    (Submodule.mem_sup.mpr ⟨_,hi,0,zero_mem _,add_zero _⟩)
    (Submodule.mem_sup.mpr ⟨0,zero_mem _,_,hj,zero_add _⟩)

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
  obtain ⟨y,hy,hh⟩ := mem_closure_iff.mp h V ho hv
  exact ⟨y,hh,mem_iInter.mp hy⟩

theorem root_approximation (H : IdealProperties R) (x : ι → α → R)
    (z : ι → R) (hz : ∀ i j, z i - z j ∈ (equations x i j).radical.closure)
    (U : Set R) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ y : ι → R, (∀ i j, y i - y j ∈ (equations x i j).radical) ∧
      ∀ i, y i - z i ∈ U :=
  root_approximation_of_lattice H.lattice x z hz U hU h0

end Collision
end
end ScottishTwenty
