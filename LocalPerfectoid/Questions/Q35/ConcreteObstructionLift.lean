module

public import LocalPerfectoid.Questions.Q35.ConcreteObstructionBranch

/-!
# Continuous lifting of rank-one seminorms on the two discs

Uniqueness of lifts gives continuity by compactness of the bounded
spectrum of the target, in the topology of pointwise convergence.
-/
@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction

open TauCeti.Huber Polynomial Filter Topology
noncomputable section

section Ultra
variable {R : Type*} [CommRing R] {v : R → ℝ}

theorem Ultra.neg (h : Ultra v) (a : R) : v (-a) = v a := by
  have h1 (b : R) : v (-b) ≤ v b := by
    simpa [h.zero, max_eq_right (h.nonneg b)] using h.sub 0 b
  exact le_antisymm (h1 _) (by simpa using h1 (-a))

theorem Ultra.add (h : Ultra v) (a b : R) : v (a+b) ≤ max (v a) (v b) := by
  simpa [h.neg] using h.sub a (-b)

theorem Ultra.pow (h : Ultra v) (a : R) (n : ℕ) : v (a^n) = v a ^ n := by
  induction n with
  | zero => simp [h.one]
  | succ n ih => rw [pow_succ, h.mul, ih, pow_succ]

theorem Ultra.triangle (h : Ultra v) (a b c : R) :
    v (a-c) ≤ max (v (a-b)) (v (b-c)) := by
  simpa using h.add (a-b) (b-c)

theorem closed_ultra (R : Type*) [CommRing R] : IsClosed {v : R → ℝ | Ultra v} := by
  have he : {v : R → ℝ | Ultra v} =
      {v | v 0 = 0} ∩ {v | v 1 = 1} ∩ (⋂ a, {v | 0 ≤ v a}) ∩
      (⋂ a, ⋂ b, {v | v (a*b) = v a * v b}) ∩
      (⋂ a, ⋂ b, {v | v (a-b) ≤ max (v a) (v b)}) := by
    ext v
    simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h ↦ ⟨⟨⟨⟨h.zero,h.one⟩,h.nonneg⟩,h.mul⟩,h.sub⟩,
      fun ⟨⟨⟨⟨z,o⟩,n⟩,m⟩,s⟩ ↦ ⟨z,o,n,m,s⟩⟩
  rw [he]
  repeat' first | apply IsClosed.inter | apply isClosed_iInter; intro
  all_goals first | apply isClosed_eq <;> fun_prop | apply isClosed_le <;> fun_prop

end Ultra

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
abbrev DiscSpace (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :=
  {v : K[X] → ℝ // DiscVal v}

theorem compact_disc (K : Type) [NontriviallyNormedField K] [IsUltrametricDist K] :
    IsCompact {v : K[X] → ℝ | DiscVal v} := by
  have bounds (p : K[X]) : ∃ M : ℝ, ∀ v : K[X] → ℝ, DiscVal v → v p ≤ M := by
    induction p using Polynomial.induction_on with
    | C a => exact ⟨‖a‖, fun v hv ↦ (hv.c a).le⟩
    | add p q hp hq =>
      obtain ⟨c,hc⟩ := hp
      obtain ⟨d,hd⟩ := hq
      exact ⟨max c d, fun v hv ↦ (hv.add p q).trans (max_le_max (hc v hv) (hd v hv))⟩
    | monomial n a h =>
      obtain ⟨c,hc⟩ := h
      refine ⟨c,fun v hv ↦ ?_⟩
      rw [pow_succ, ← mul_assoc, hv.mul]
      exact (mul_le_of_le_one_right (hv.nonneg _) hv.x).trans (hc v hv)
  choose M hM using bounds
  apply (isCompact_pi_infinite (s := fun p ↦ Set.Icc 0 (M p)) (fun _ ↦ isCompact_Icc)).of_isClosed_subset
  · have he : {v : K[X] → ℝ | DiscVal v} =
        {v | Ultra v} ∩ (⋂ a, {v | v (C a) = ‖a‖}) ∩ {v | v X ≤ 1} := by
      ext v
      simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨⟨h.toUltra,h.c⟩,h.x⟩,fun ⟨⟨h,c⟩,x⟩ ↦ ⟨h,c,x⟩⟩
    rw [he]
    exact ((closed_ultra _).inter (isClosed_iInter (fun a ↦
      isClosed_eq (continuous_apply _) continuous_const))).inter
      (isClosed_le (continuous_apply _) continuous_const)
  · exact fun v hv p ↦ ⟨hv.nonneg _, hM p v hv⟩

instance : CompactSpace (DiscSpace K) := isCompact_iff_compactSpace.mp (compact_disc K)

variable {A : Type} {B : Type*} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    [IsTopologicalRing B] [IsTateRing B]

theorem compact_target (t : B) (ht : IsTopologicallyNilpotent t) {r : ℝ} (hr : 0 < r) :
    IsCompact {w : B → ℝ | IntegralVal w ∧ w t = r} := by
  have bounds (b : B) : ∃ M : ℝ, ∀ w : B → ℝ, IntegralVal w → w t = r → w b ≤ M := by
    obtain ⟨n,hn⟩ := (isBounded_singleton b).exists_pow_mul_subset ht
      ((isOpen_powerBoundedSubring B).mem_nhds (powerBoundedSubring B).zero_mem)
    have hm : t ^ n * b ∈ powerBoundedSubring B :=
      hn (Set.mul_mem_mul (Set.mem_singleton _) (Set.mem_singleton _))
    refine ⟨1 / r ^ n, fun w hw he ↦ ?_⟩
    have h := hw.2 _ (mem_powerBoundedSubring.mp hm)
    rwa [hw.1.mul, hw.1.pow, he, mul_comm, ← le_div_iff₀ (pow_pos hr n)] at h
  choose M hM using bounds
  apply (isCompact_pi_infinite (s := fun b ↦ Set.Icc 0 (M b)) (fun _ ↦ isCompact_Icc)).of_isClosed_subset
  · have he : {w : B → ℝ | IntegralVal w ∧ w t = r} =
        {w | Ultra w} ∩ (⋂ b, ⋂ _ : IsPowerBounded b, {w | w b ≤ 1}) ∩ {w | w t = r} := by
      ext w
      simp only [Set.mem_ofPred, Set.mem_inter_iff, Set.mem_iInter, IntegralVal]
    rw [he]
    exact ((closed_ultra _).inter (isClosed_iInter (fun b ↦ isClosed_iInter (fun _ ↦
      isClosed_le (continuous_apply _) continuous_const)))).inter
      (isClosed_eq (continuous_apply _) continuous_const)
  · exact fun w hw b ↦ ⟨hw.1.1.nonneg _, hM b w hw.1 hw.2⟩

structure Lift (f : A →+* B) (l : A →+* K[X]) where
  val : DiscSpace K → B → ℝ
  cont : Continuous val
  integral : ∀ v, IntegralVal (val v)
  val_map : ∀ v a, val v (f a) = v.val (l a)

variable {u : Aˣ} {π : K} {f : A →+* B}

theorem exists_lift (hr : RankPreserving f u) (ht : IsTopologicallyNilpotent (f u))
    (hπ : 0 < ‖π‖) (hπ' : ‖π‖ < 1) (l : A →+* K[X]) (hl : l u = C π)
    (hb : ∀ v : K[X] → ℝ, DiscVal v → ∀ z, IsPowerBounded z → v (l z) ≤ 1) :
    Nonempty (Lift f l) := by
  let T := {w : B → ℝ | IntegralVal w ∧ w (f u) = ‖π‖}
  have : CompactSpace T := isCompact_iff_compactSpace.mp (compact_target _ ht hπ)
  let G := {p : DiscSpace K × T | ∀ a, p.2.val (f a) = p.1.val (l a)}
  have hc : IsClosed G := by
    rw [show G = ⋂ a, {p : DiscSpace K × T | p.2.val (f a) = p.1.val (l a)}
      from by ext; simp only [G, Set.mem_ofPred, Set.mem_iInter]]
    apply isClosed_iInter
    intro a
    exact isClosed_eq ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_snd))
      ((continuous_apply _).comp (continuous_subtypeVal.comp continuous_fst))
  have : CompactSpace G := isCompact_iff_compactSpace.mp hc.isCompact
  have hu (v : DiscSpace K) : v.val (l u) = ‖π‖ := by rw [hl,v.property.c]
  have he (v : DiscSpace K) :
      ∃! w : B → ℝ, IntegralVal w ∧ ∀ a, w (f a) = v.val (l a) := by
    apply hr.unique (v.val ∘ l) _ (by simpa only [Function.comp_apply, hu] using hπ)
      (by simpa only [Function.comp_apply, hu] using hπ')
    exact ⟨⟨by simp [v.property.zero], by simp [v.property.one],
      fun a ↦ v.property.nonneg _, fun a b ↦ by simp [v.property.mul],
      fun a b ↦ by simpa using v.property.sub (l a) (l b)⟩, hb _ v.property⟩
  let e : G → DiscSpace K := fun p ↦ p.val.1
  have eb : Function.Bijective e := by
    constructor
    · intro x y h
      refine Subtype.ext (Prod.ext h (Subtype.ext ?_))
      apply (he (e x)).unique ⟨x.val.2.property.1,x.property⟩
      rw [h]
      exact ⟨y.val.2.property.1,y.property⟩
    · intro v
      obtain ⟨w,⟨hw,hv⟩,-⟩ := he v
      exact ⟨⟨⟨v,⟨w,hw,(hv _).trans (hu v)⟩⟩,hv⟩, rfl⟩
  let E := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e eb)
    (continuous_fst.comp continuous_subtypeVal)
  refine ⟨⟨fun v ↦ (E.symm v).val.2.val,
    continuous_subtypeVal.comp (continuous_snd.comp (continuous_subtypeVal.comp E.symm.continuous)),
    fun v ↦ (E.symm v).val.2.property.1, fun v a ↦ ?_⟩⟩
  have hv : (E.symm v).val.1 = v := E.apply_symm_apply _
  rw [(E.symm v).property, hv]

end
end LocalPerfectoid.ScottishBook.Obstruction
