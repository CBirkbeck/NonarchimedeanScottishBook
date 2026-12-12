module
public import TauCeti.RingTheory.Huber.Basic
public import Mathlib.Analysis.Normed.Group.Ultra
public import Mathlib.Analysis.Normed.Field.Basic

/-!
# Finite differences on a possibly nonuniform Tate ring

Successive differences with translation parameters of strictly increasing
norms send a bounded subring into arbitrarily small subsets. After passing
to a chart on which the translates of the multiplier are units, all the
nonconstant terms in such a difference are controlled by the product.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.IndDiff32
open TauCeti.Huber Topology Filter
open scoped Pointwise
set_option maxHeartbeats 800000

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
    {E : Type} [CommRing E] [TopologicalSpace E]
    {W : Type} [CommRing W] [TopologicalSpace W] [IsTopologicalRing W]

private theorem diff (R : Subring E) (π : Eˣ) (f : K → E) (δ : ℕ → K)
    (hmono : StrictMono fun n => ‖δ n‖)
    (ha : ∀ n : ℕ, ∃ φ : E →+* E, Continuous φ ∧ φ π = π ∧
      (∀ z ∈ R, ∃ y ∈ R, z - φ z = (π:E) * y) ∧ ∀ a : K, φ (f a) = f (a+δ n))
    (G : OpenAddSubgroup W) (n : ℕ) :
    ∃ ψ : E → E, (∀ z ∈ R, ∃ y ∈ R, ψ z = (π:E)^n * y) ∧
      ∀ j : E →+* W, Continuous j →
        (∀ i < n, ∀ a : K, ‖a‖ = ‖δ i‖ → IsUnit (j (f a))) →
        ∃ V ∈ 𝓝 (0:E), ∀ z : E, f 0 * z ∈ V → j (z - ψ z) ∈ G := by
  induction n with
  | zero =>
    refine ⟨id,fun z hz => ⟨z,hz,by simp⟩,fun _ _ _ => ⟨Set.univ,univ_mem,fun z _ => ?_⟩⟩
    simp
  | succ n ih =>
    obtain ⟨ψ,hψ,h⟩ := ih
    obtain ⟨φ,hφ,hπ,hR,ht⟩ := ha n
    refine ⟨fun z => ψ z - φ (ψ z),?_,?_⟩
    · intro z hz
      obtain ⟨y,hy,he⟩ := hψ z hz
      obtain ⟨u,hu,he'⟩ := hR y hy
      exact ⟨u,hu,by dsimp only; rw [he,map_mul,map_pow,hπ,← mul_sub,he',pow_succ,mul_assoc]⟩
    intro j hj hj'
    obtain ⟨V,hV,e⟩ := h j hj fun i hi => hj' i (Nat.lt_succ_of_lt hi)
    let k := j.comp φ
    have hk : Continuous k := hj.comp hφ
    have hki (i : ℕ) (hi : i < n) (a : K) (he : ‖a‖ = ‖δ i‖) : IsUnit (k (f a)) := by
      change IsUnit (j (φ (f a)))
      rw [ht]
      apply hj' n n.lt_succ_self
      have hlt : ‖a‖ < ‖δ n‖ := he.trans_lt (hmono hi)
      rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne,max_eq_right hlt.le]
    obtain ⟨V',hV',e'⟩ := h k hk hki
    have hu : IsUnit (k (f 0)) := by
      change IsUnit (j (φ (f 0)))
      rw [ht,zero_add]
      exact hj' n n.lt_succ_self _ rfl
    let g : E → W := fun z => (↑hu.unit⁻¹ : W) * k z
    have hg : Continuous g := continuous_const.mul hk
    have hg₀ : g ⁻¹' G ∈ 𝓝 (0:E) := hg.continuousAt.preimage_mem_nhds
      (by rw [show g 0 = 0 by simp [g]]; exact G.isOpen.mem_nhds G.zero_mem)
    refine ⟨V ∩ V' ∩ (g ⁻¹' G),inter_mem (inter_mem hV hV') hg₀,?_⟩
    rintro z ⟨⟨hz,hz'⟩,hz₀⟩
    have hz₁ : k z ∈ G := by
      change (↑hu.unit⁻¹ : W) * k (f 0 * z) ∈ G at hz₀
      rwa [map_mul,← mul_assoc,hu.val_inv_mul,one_mul] at hz₀
    have hz₂ : k (ψ z) ∈ G := by
      have hh := G.sub_mem hz₁ (e' z hz')
      rwa [map_sub,sub_sub_cancel] at hh
    rw [sub_sub_eq_add_sub,add_sub_right_comm,map_add]
    exact G.add_mem (e z hz) hz₂

variable [IsTateRing W]

/-- Restricted to a bounded input subring, multiplication by f(0) controls
the image in any chart where all the shifted values on the annulus are units. -/
theorem bound (R : Subring E) (hb : IsBounded (R : Set E)) (π : Eˣ)
    (hp : IsTopologicallyNilpotent (π : E)) (f : K → E) (j : E →+* W) (hj : Continuous j)
    (r s : ℝ) (δ : ℕ → K) (hδ : ∀ n, r < ‖δ n‖ ∧ ‖δ n‖ < s)
    (hmono : StrictMono fun n => ‖δ n‖)
    (ha : ∀ d : K, r < ‖d‖ → ‖d‖ < s → ∃ φ : E →+* E, Continuous φ ∧ φ π = π ∧
      (∀ z ∈ R, ∃ y ∈ R, z - φ z = (π:E) * y) ∧ ∀ a : K, φ (f a) = f (a+d))
    (hu : ∀ a : K, r < ‖a‖ → ‖a‖ < s → IsUnit (j (f a))) :
    ∀ U ∈ 𝓝 (0 : W), ∃ V ∈ 𝓝 (0 : E), ∀ z ∈ R, f 0 * z ∈ V → j z ∈ U := by
  intro U hU
  obtain ⟨G,hG⟩ := NonarchimedeanAddGroup.is_nonarchimedean U hU
  have h₀ : j ⁻¹' G ∈ 𝓝 (0:E) := hj.continuousAt.preimage_mem_nhds
    (by rw [map_zero]; exact G.isOpen.mem_nhds G.zero_mem)
  obtain ⟨n,hn⟩ := hb.exists_pow_mul_subset hp h₀
  obtain ⟨ψ,hψ,e⟩ := diff R π f δ hmono (fun n => ha _ (hδ n).1 (hδ n).2) G n
  obtain ⟨V,hV,h⟩ := e j hj (fun i _ a he => hu a (he.symm ▸ (hδ i).1) (he.symm ▸ (hδ i).2))
  refine ⟨V,hV,fun z hz hz' => hG ?_⟩
  obtain ⟨y,hy,he⟩ := hψ z hz
  have H : j (ψ z) ∈ G := by
    rw [he]
    exact hn (Set.mul_mem_mul (Set.mem_singleton _) hy)
  have H' := G.add_mem (h z hz') H
  rwa [map_sub,sub_add_cancel] at H'


/-- A test on bounded inputs gives a closed embedding of the whole ring.
Scaling down first and then removing powers one at a time avoids any
assumption that the ring is uniform. -/
theorem strict {E : Type} [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [CompleteSpace E] [T2Space E]
    (R : Subring E) (ho : IsOpen (R : Set E)) (hb : IsBounded (R : Set E))
    (π : Eˣ) (hp : IsTopologicallyNilpotent (π : E)) (F : E)
    (h : ∀ U ∈ 𝓝 (0 : E), ∃ V ∈ 𝓝 (0 : E), ∀ z ∈ R, F * z ∈ V → z ∈ U) :
    IsClosedEmbedding (fun z : E => F*z) := by
  let g := fun z : E => (↑π⁻¹ : E) * z
  have hg : Continuous g := continuous_const.mul continuous_id
  have hg₀ : g ⁻¹' (R : Set E) ∈ 𝓝 (0 : E) := hg.continuousAt.preimage_mem_nhds
    (by rw [show g 0 = 0 by simp [g]]; exact ho.mem_nhds R.zero_mem)
  obtain ⟨V,hV,hv⟩ := h _ hg₀
  obtain ⟨L,hL,hb'⟩ := isBounded_iff.mp (isPowerBounded_iff.mp (IsPowerBounded.of_isTopologicallyNilpotent hp)) V hV
  have control (z : E) (hz : F*z ∈ L) : z ∈ R := by
    have ht := hp.mul_const z
    rw [zero_mul] at ht
    obtain ⟨k,hk⟩ := (ht.eventually_mem (ho.mem_nhds R.zero_mem)).exists
    change (π : E)^k * z ∈ R at hk
    induction k with
    | zero => simpa using hk
    | succ k ih =>
      apply ih
      have hmul : F*((π : E)^(k+1) * z) ∈ V := by
        rw [mul_left_comm,mul_comm]
        exact hb' (Set.mul_mem_mul hz (Set.mem_range_self (k+1)))
      have H := hv _ hk hmul
      change (↑π⁻¹ : E) * ((π : E)^(k+1) * z) ∈ R at H
      rwa [pow_succ',mul_assoc (π:E),← mul_assoc,Units.inv_mul,one_mul] at H
  let μ := AddMonoidHom.mulLeft F
  have hc : Continuous μ := continuous_const.mul continuous_id
  have hi : IsInducing μ := by
    refine IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr <| le_antisymm
      (by simpa only [map_zero] using (hc.tendsto 0).le_comap) ?_
    intro U hU
    obtain ⟨k,hk⟩ := hb.exists_pow_mul_subset hp hU
    let j := fun z : E => (↑π⁻¹ : E)^k * z
    have hj : Continuous j := continuous_const.mul continuous_id
    have hj₀ : j ⁻¹' L ∈ 𝓝 (0 : E) := hj.continuousAt.preimage_mem_nhds
      (by rw [show j 0 = 0 by simp [j]]; exact hL)
    refine mem_comap.mpr ⟨_,hj₀,fun z hz => ?_⟩
    have he : F * j z ∈ L := by
      dsimp [j]
      rw [mul_left_comm]
      exact hz
    have eq : z = (π : E)^k * j z := by
      dsimp [j]
      rw [← mul_assoc,← mul_pow,Units.mul_inv,one_pow,one_mul]
    rw [eq]
    exact hk (Set.mul_mem_mul (Set.mem_singleton _) (control _ he))
  exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding hi.isEmbedding).isClosedEmbedding

end LocalPerfectoid.ScottishBook.IndDiff32
