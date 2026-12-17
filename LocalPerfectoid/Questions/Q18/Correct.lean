module

public import LocalPerfectoid.Questions.Q18.Small

/-! # Matching vectors in finite modules over a strict cut -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TauCeti.Huber Topology Filter ScottishNine.Laurent

variable {ι : Type} [Fintype ι] {M N W : Type} [AddCommGroup M] [AddCommGroup N] [AddCommGroup W]

section Approximate

variable {C D : Type} [CommRing C] [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsTateRing D] [Module C N] [Module D W] {q : C →+* D}

/-- Approximation in the overlap module requires no choice of a topology on it.
The tolerances are measured using a finite spanning family. -/
theorem approximate (g : N →ₛₗ[q] W) (hg : Submodule.span D (Set.range g) = ⊤)
    (dq : DenseRange q) (m : ι → W) (hm : Submodule.span D (Set.range m) = ⊤)
    {t : D} (ht : IsUnit t) (x : W) :
    ∃ y : N, ∃ E : ι → D, (∀ j, E j ∈ powerBoundedSubring D) ∧
      x - g y = t • ∑ j, E j • m j := by
  let Near (z : W) := ∃ y : N, ∃ E : ι → D, (∀ j, E j ∈ powerBoundedSubring D) ∧
    z - g y = t • ∑ j, E j • m j
  have hx : x ∈ Submodule.span D (Set.range g) := hg.symm ▸ Submodule.mem_top
  suffices hh : ∀ a : D, Near (a • x) by simpa only [Near, one_smul] using hh 1
  induction hx using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨y, rfl⟩ := hz
    intro a
    obtain ⟨b, hb⟩ := ht.exists_right_inv
    have hgm : g y ∈ Submodule.span D (Set.range m) := hm.symm ▸ Submodule.mem_top
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun D).mp hgm
    have h : ∀ᶠ z in 𝓝 a, ∀ j, b * (a - z) * e j ∈ powerBoundedSubring D := by
      refine eventually_all.mpr fun j ↦ ?_
      have hh : Continuous (fun z ↦ b * (a - z) * e j) := by fun_prop
      exact hh.continuousAt.preimage_mem_nhds ((isOpen_powerBoundedSubring D).mem_nhds
        (by simp))
    obtain ⟨_, hc, ⟨c, rfl⟩⟩ := mem_closure_iff_nhds.mp (dq a) _ h
    refine ⟨c • y, fun j ↦ b * (a - q c) * e j, hc, ?_⟩
    rw [g.map_smulₛₗ, ← sub_smul, ← he, Finset.smul_sum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [smul_smul, smul_smul, ← mul_assoc, ← mul_assoc, hb, one_mul]
  | zero =>
    exact fun a ↦ ⟨0, fun _ ↦ 0, fun _ ↦ zero_mem _, by simp⟩
  | add z z' _ _ iz iz' =>
    intro a
    obtain ⟨y, E, hE, he⟩ := iz a
    obtain ⟨y', F, hF, hf⟩ := iz' a
    refine ⟨y + y', fun j ↦ E j + F j, fun j ↦ add_mem (hE j) (hF j), ?_⟩
    simp only [smul_add, map_add, add_smul, Finset.sum_add_distrib, ← he, ← hf]
    abel
  | smul c z _ iz =>
    intro a
    rw [smul_smul]
    exact iz _

end Approximate

section Agreement

variable {B C D : Type} [CommRing B] [CommRing C] [CommRing D]
    [Module B M] [Module C N] [Module D W] {p : B →+* D} {q : C →+* D}

/-- Turn an approximate matching pair of families into a matching pair of vectors. -/
theorem agree (f : M →ₛₗ[p] W) (g : N →ₛₗ[q] W) (m : ι → M) (n : ι → N)
    {t : D} {E : ι → ι → D} (he : ∀ i, f (m i) - g (n i) = t • ∑ j, E i j • f (m j))
    (i : ι) (b : ι → B) (c : ι → C)
    (h : ∀ j, p (b j) - q (c j) + t * ∑ k, q (c k) * E k j = t * E i j) :
    f (m i - ∑ j, b j • m j) = g (n i - ∑ k, c k • n k) := by
  simp only [map_sub, map_sum, LinearMap.map_smulₛₗ]
  have hcn : ∑ k, q (c k) • g (n k) =
      (∑ k, q (c k) • f (m k)) - ∑ j, (t * ∑ k, q (c k) * E k j) • f (m j) := by
    rw [eq_sub_iff_add_eq, ← eq_sub_iff_add_eq', ← Finset.sum_sub_distrib]
    simp only [← smul_sub, he, Finset.smul_sum, smul_smul, Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring_nf
  have hb : f (m i) - g (n i) =
      ((∑ j, p (b j) • f (m j)) - ∑ j, q (c j) • f (m j)) +
        ∑ j, (t * ∑ k, q (c k) * E k j) • f (m j) := by
    rw [he, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← sub_smul, ← add_smul, h, smul_smul]
  rw [hcn, sub_eq_iff_eq_add.mp hb]
  abel

theorem span_family (f : M →ₛₗ[p] W) (hf : Submodule.span D (Set.range f) = ⊤)
    (m : ι → M) (hm : Submodule.span B (Set.range m) = ⊤) :
    Submodule.span D (Set.range (f ∘ m)) = ⊤ := by
  refine eq_top_iff.mpr (hf ▸ Submodule.span_le.mpr ?_)
  rintro _ ⟨x, rfl⟩
  have hx : x ∈ Submodule.span B (Set.range m) := hm.symm ▸ Submodule.mem_top
  obtain ⟨b, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun B).mp hx
  simp only [map_sum, LinearMap.map_smulₛₗ]
  exact (Submodule.mem_span_range_iff_exists_fun D).mpr ⟨fun j ↦ p (b j), rfl⟩

end Agreement

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
variable {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [IsUniform B] [CompleteSpace B] [T2Space B]
variable {C : Type} [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [IsUniform C] [CompleteSpace C]
variable {D : Type} [CommRing D] [TopologicalSpace D] [IsTopologicalRing D]
    [IsTateRing D] [IsUniform D] [T2Space D]

variable [Module B M] [Module C N] [Module D W]
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

/-- In a strict cut with dense right-hand restriction, matching pairs generate
the left module. Only the left module must be finitely generated. -/
theorem generates (H : StrictCut l r p q) (dq : DenseRange q)
    (f : M →ₛₗ[p] W) (g : N →ₛₗ[q] W)
    (hf : Submodule.span D (Set.range f) = ⊤) (hg : Submodule.span D (Set.range g) = ⊤)
    [Module.Finite B M] (S : Submodule B M) (hs : ∀ x y, f x = g y → x ∈ S) :
    S = ⊤ := by
  obtain ⟨n, m, hm⟩ := Module.Finite.exists_fin (R := B) (M := M)
  obtain ⟨a, ha⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have hw := (ha.map H.cl).map H.cp
  obtain ⟨N, hl⟩ := lift_small H hw
  choose y E hE he using fun i ↦ approximate g hg dq (f ∘ m) (span_family f hf m hm)
    (hw.isUnit.pow (N + 1)) (f (m i))
  choose b c hb hc using correct_row H.cp H.cq (ha.map H.cl) (ha.map H.cr)
    rfl (H.comm a).symm hl E hE
  have hmem (i) : m i - ∑ j, b i j • m j ∈ S :=
    hs _ _ (agree f g m y (t := p (l a) ^ (N + 1)) (E := E) he i _ _ (hc i))
  have hq : ∀ i, S.mkQ (m i) = ∑ j, Matrix.of b i j • S.mkQ (m j) := by
    intro i
    have h0 : S.mkQ (m i - ∑ j, b i j • m j) = 0 :=
      (Submodule.Quotient.mk_eq_zero S).mpr (hmem i)
    simpa only [map_sub, map_sum, map_smul, sub_eq_zero, Matrix.of_apply] using h0
  have hzero := eq_zero_of_isTopologicallyNilpotent_entries_of_forall_eq_sum_smul
    (B := Matrix.of b) hb hq
  refine eq_top_iff.mpr ?_
  rw [← hm]
  exact Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦
    (Submodule.Quotient.mk_eq_zero S).mp (by simpa using congrFun hzero i))

end ScottishEighteen.Patch
end
