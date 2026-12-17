module
public import LocalPerfectoid.Questions.Q20.LaurentOverlap
public import LocalPerfectoid.Questions.Q20.LaurentNorm

/-! # Integral exactness and a uniform norm bound for arbitrary Laurent cuts -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.Perfectoid
open UniformSpace ScottishNine.Laurent
attribute [local instance] Classical.decEq

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A]
    [IsTopologicalRing A] [IsTateRing A] [CompleteSpace A] [T2Space A]
    {p : ℕ} [hp : Fact p.Prime] [IsPerfectoidTateRing p A]

local notation "O" => powerBoundedSubring A

omit [IsUniformAddGroup A] [IsPerfectoidTateRing p A] [CompleteSpace A] [T2Space A] in
private theorem small_root (π : PseudoUniformizerRoots p A) (u : A)
    (hu : IsTopologicallyNilpotent u) :
    ∃ n : ℕ, ∃ y : O, u = π.root n * (y : A) := by
  have h := hu.mul_const (↑(π.unitRoot 0)⁻¹ : A)
  rw [zero_mul] at h
  obtain ⟨n, hn⟩ := (h.eventually_mem
    ((isOpen_powerBoundedSubring _).mem_nhds (zero_mem _))).exists_forall_of_atTop
  let e := π.unitRoot n
  have he : e ^ (p ^ n) = π.unitRoot 0 := by
    apply Units.ext
    simp only [e, Units.val_pow_eq_pow_val, π.coe_unitRoot, π.root_pow]
  have hy : IsPowerBounded (u * ↑e⁻¹) := by
    apply (isPowerBounded_pow_iff (pow_ne_zero n hp.out.ne_zero)).mp
    rw [mul_pow, ← Units.val_pow_eq_pow_val, inv_pow, he]
    exact mem_powerBoundedSubring.mp (hn _ (Nat.lt_pow_self hp.out.one_lt).le)
  refine ⟨n, ⟨_, mem_powerBoundedSubring.mpr hy⟩, ?_⟩
  change u = π.root n * (u * ↑e⁻¹)
  rw [← π.coe_unitRoot, mul_left_comm, Units.mul_inv, mul_one]

section
variable {B C E : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [IsTateRing B] [CompleteSpace B] [T2Space B]
    [CommRing C] [UniformSpace C] [IsUniformAddGroup C]
    [IsTopologicalRing C] [IsTateRing C] [CompleteSpace C] [T2Space C]
    [CommRing E] [UniformSpace E] [IsUniformAddGroup E]
    [IsTopologicalRing E] [IsTateRing E] [CompleteSpace E] [T2Space E]
    {l : A →+* B} {r : A →+* C} {s : B →+* E} {t : C →+* E}

omit [IsUniformAddGroup B] [IsUniformAddGroup C] [CompleteSpace B] [CompleteSpace C]
    [T2Space B] [T2Space C] in
private theorem root_lift (H : StrictCut l r s t) (y : A)
    (hl : IsPowerBounded (l y)) (hr : Outside (r y)) (ho : Overlap y (s.comp l))
    (a b : ℕ → O) (ha : IsUnit (a 0 : A)) (he : y * (a 0 : A) = b 0)
    (ha' : ∀ n, a (n + 1) ^ p = a n) (hb' : ∀ n, b (n + 1) ^ p = b n)
    (w : O) (hw : IsPseudoUniformizer (w : A)) (hd : (w ^ 2) ^ p ∣ (p : O)) :
    ∀ z : E, IsPowerBounded z → s (l (w : A)) ^ 3 * z ∈ Laurent.image s t := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := A)
  obtain ⟨v, hv, hv'⟩ := hr
  let T : Finset A := {y * y, y, 1}
  let S := Localization.Away (1 * y)
  have hT : IsOpen (Ideal.span (T : Set A) : Set A) := by
    rw [Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span (show 1 ∈ (T : Set A) by simp [T])) isUnit_one]
    simp
  have hden := P.hasDenominatorPower_of_isOpen_span T (1 * y) S hT
  let _ := P.locUniformSpace T (1 * y) S hden
  have _ := P.isUniformAddGroup_locUniformSpace T (1 * y) S hden
  have _ := P.isTopologicalRing_locUniformSpace T (1 * y) S hden
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T (1 * y) S hden
  have : IsTateRing S := by
    have _ := P.isHuberRing_locUniformSpace T (1 * y) S hden
    apply IsTateRing.of_continuous (φ := algebraMap A S)
    have hh := P.continuous_algebraMap_locTopology T (1 * y) S hden
    rwa [← P.locUniformSpace_toTopologicalSpace T _ S hden] at hh
  obtain ⟨k, hk, hs, he', href⟩ := ho.transfer (canonical_overlap y P S hden)
  refine Laurent.lift H y hl v hv hv' P hden a b ha he ha' hb' w hw hd
    (k.comp Completion.coeRingHom) (hk.comp (Completion.continuous_coe _))
    (hs.denseRange.comp Completion.denseRange_coe hk) ?_
    (fun z hz ↦ isPowerBounded_completion_coe_iff.mp (href _ hz))
  intro x
  simpa only [RingHom.comp_apply, toCompletionLoc_apply, Completion.coeRingHom_apply] using
    DFunLike.congr_fun he' x

include hp in
/-- **Almost integral Laurent exactness.** Multiplication by any topologically
nilpotent element sends the power-bounded elements of the overlap into the
difference of the power-bounded elements of the sides. -/
theorem integral_cut (H : StrictCut l r s t) (f : A)
    (hl : IsPowerBounded (l f)) (hr : Outside (r f)) (ho : Overlap f (s.comp l))
    (u : A) (hu : IsTopologicallyNilpotent u) (z : E) (hz : IsPowerBounded z) :
    s (l u) * z ∈ Laurent.image s t := by
  obtain ⟨π⟩ := PseudoUniformizerRoots.nonempty (p := p) (R := A)
  obtain ⟨y, a, b, ha, he, ha', hb', hc⟩ := sharp_ratio f π
  obtain ⟨n, d, hd⟩ := small_root π u hu
  let w := π.rootPB (n + 2)
  have hw : IsPseudoUniformizer (w : A) := by
    rw [show (w : A) = _ from π.coe_rootPB _]; exact π.isPseudoUniformizer_root _
  have h4 : 4 ≤ p ^ 2 := Nat.pow_le_pow_left hp.out.two_le 2
  have hw0 : w ^ (p ^ 2) = π.rootPB n := π.rootPB_add_pow n 2
  have hdiv : (w ^ 2) ^ p ∣ (p : O) :=
    (pow_dvd_pow_of_dvd ((pow_dvd_pow _ (show 2 ≤ p ^ 2 by omega)).trans (dvd_of_eq hw0)) p).trans
      (π.rootPB_pow_dvd n)
  obtain ⟨e, he'⟩ := (pow_dvd_pow w (show 3 ≤ p ^ 2 by omega)).trans (dvd_of_eq hw0)
  have hd' : u = (w : A) ^ 3 * ((e * d : O) : A) := by
    rw [hd, ← π.coe_rootPB, he', Subring.coe_mul, Subring.coe_pow, mul_assoc, Subring.coe_mul]
  have hz' := ((mem_powerBoundedSubring.mp (e * d).property).map_of_isTateRing
    H.cl.continuousAt).map_of_isTateRing H.cp.continuousAt |>.mul hz
  rw [hd', map_mul, map_mul, map_pow, map_pow, mul_assoc]
  exact root_lift H y ((hc B l H.cl).1.mp hl) ((hc C r H.cr).2.mp hr)
    (ho.change hc) a b ha he ha' hb' w hw hdiv _ hz'

end

section
variable {B C E : Type} [NormedCommRing B] [NormedCommRing C] [NormedCommRing E]
    [IsTateRing B] [IsTateRing C] [IsTateRing E]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace E]
    {l : A →+* B} {r : A →+* C} {s : B →+* E} {t : C →+* E}

include hp in
/-- **Uniform Laurent splitting.** Neither the element defining the cut nor
the three Tate rings influence the bound. -/
theorem norm_cut (H : StrictCut l r s t) (f : A)
    (hl : IsPowerBounded (l f)) (hr : Outside (r f)) (ho : Overlap f (s.comp l))
    (π : A) (hπ : IsTopologicallyNilpotent π)
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)
    (u : Scale B c) (v : Scale C c) (w : Scale E c)
    (hl' : l π = (u.u : B)) (hr' : r π = (v.u : C))
    (hs : s (u.u : B) = (w.u : E)) (hB : IsPowMul (‖·‖ : B → ℝ))
    (hC : IsPowMul (‖·‖ : C → ℝ)) (hE : IsPowMul (‖·‖ : E → ℝ)) (z : E) :
    ∃ x y, s x - t y = z ∧ ‖x‖ ≤ c⁻¹ ^ 2 * ‖z‖ ∧ ‖y‖ ≤ c⁻¹ ^ 2 * ‖z‖ := by
  have ht : t (v.u : C) = (w.u : E) := by rw [← hr', ← H.comm, hl', hs]
  apply split_scaled s t hc hc' u v w hs ht hB hC hE _ z
  intro a ha
  rw [← hs, ← hl']
  exact integral_cut (p := p) H f hl hr ho π hπ a ha

end
end ScottishTwenty.Shell
end
