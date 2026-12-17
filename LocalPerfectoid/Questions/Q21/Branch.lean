module
public import LocalPerfectoid.Questions.Q21.Clopen
public import LocalPerfectoid.Questions.Q09.GlobalSteps
public import LocalPerfectoid.Questions.Q21.TameRoot

/-! # Graph equations at a completely ramified point

At a point killing z each element of a power basis algebra t^d = z
has the same value as its constant coordinate. Normalize a slight
perturbation of the denominator by its nonvanishing constant coordinate.
On a single base neighbourhood every normalized nonconstant contribution
in the finite list is topologically nilpotent. The remaining comparisons
are scalar Laurent inequalities.
-/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum ScottishNine ScottishNine.Laurent
open ScottishNine.Branch Topology Filter Polynomial
attribute [local instance] Classical.decEq

section Relative
variable {B : Type} [CommRing B] [UniformSpace B] [IsTopologicalRing B]
    [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsTateRing B]
    {a c e u : B}

def BoundedBy (a c : B) : Prop := ∃ b : B, b * c = a ∧ IsPowerBounded b

omit [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsTateRing B] in
theorem BoundedBy.simple (h : BoundedBy a c ∨ BoundedBy c a) (hc : IsUnit c) :
    ∃ b : B, b * c = a ∧ Simple b := by
  rcases h with ⟨b, hb, hp⟩ | ⟨y, hy, hp⟩
  · refine ⟨b, hb, X - C b, 1, ?_, by simp, by simp, by simp⟩
    intro i
    by_cases hi : i = 0
    · simpa [hi] using hp.neg
    by_cases hi' : i = 1
    · simp [hi']
    simp [coeff_X, coeff_C, hi, Ne.symm hi', isPowerBounded_zero]
  · have hu : IsUnit y := isUnit_of_dvd_unit (hy ▸ dvd_mul_right _ _) hc
    refine ⟨a * ↑hc.unit⁻¹, by rw [mul_assoc, hc.val_inv_mul, mul_one],
      1 - C y * X, 0, ?_, by simp, ?_, by simpa using hu.neg⟩
    · intro i
      cases i with
      | zero => simp
      | succ i =>
        by_cases hi : i = 0
        · simpa only [hi, coeff_sub, coeff_one, coeff_mul_X, coeff_C,
            ite_eq_right (show (0 + 1 : ℕ) ≠ 0 by decide), ite_true, zero_sub] using hp.neg
        simp [coeff_one, coeff_C, hi, isPowerBounded_zero]
    · simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, ← mul_assoc, hy, hc.mul_val_inv,
        sub_self]

theorem inv_small (he : IsTopologicallyNilpotent e) :
    ∃ b : B, b * (1 + e) = 1 ∧ IsPowerBounded b := by
  simpa only [sub_neg_eq_add] using Clopen.inverse he.neg

theorem relative_perturb (h : BoundedBy a c ∨ BoundedBy c a)
    (he : IsTopologicallyNilpotent e) (hu : IsTopologicallyNilpotent u) :
    BoundedBy (a + e * c) ((1 + u) * c) ∨ BoundedBy ((1 + u) * c) (a + e * c) := by
  rcases h with ⟨b, hb, hp⟩ | ⟨b, hb, hp⟩
  · obtain ⟨d, hd, hd'⟩ := inv_small hu
    exact .inl ⟨(b + e) * d, by rw [mul_assoc, ← mul_assoc d, hd, one_mul, add_mul, hb],
      (hp.add (IsPowerBounded.of_isTopologicallyNilpotent he)).mul hd'⟩
  · obtain ⟨d, hd, hd'⟩ := inv_small (hp.isTopologicallyNilpotent_mul he)
    refine .inr ⟨((1 + u) * b) * d, ?_,
      ((isPowerBounded_one.add (IsPowerBounded.of_isTopologicallyNilpotent hu)).mul hp).mul hd'⟩
    rw [show a + e * c = (1 + b * e) * a by rw [← hb]; ring, mul_assoc, ← mul_assoc d, hd,
      one_mul, mul_assoc, hb]

end Relative

section Discs

variable {A : Type} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A] [IsTateRing A]
  {a c : A} {x : spa (powerBoundedSubring A)}
  {B : Type} [CommRing B] [UniformSpace B] [IsTopologicalRing B]
  [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsTateRing B]

def disc (a c : A) : Set (spa (powerBoundedSubring A)) :=
  Subtype.val ⁻¹' rationalSubset (powerBoundedSubring A) {a} c

theorem disc_open (a c : A) : IsOpen (disc a c) :=
  isOpen_val_preimage_rationalSubset _ _ _

theorem disc_mem (hc : x.val.valuation c ≠ 0)
    (ha : x.val.valuation a ≤ x.val.valuation c) : x ∈ disc a c := by
  refine (mem_rationalSubset_iff _ _ _ _).mpr ⟨x.property, ?_, ?_⟩
  · intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact (valuation_le_iff ..).mp ha
  · rw [← valuation_le_iff, map_zero]
    exact not_le.mpr (pos_of_ne_zero hc)

theorem disc_realize (σ : A →+* B) (hσ : Continuous σ)
    (h : ∀ y, pull hσ y ∈ disc a c) : IsUnit (σ c) ∧ BoundedBy (σ a) (σ c) := by
  obtain ⟨hu, hb⟩ := realize (σ := σ) (T := {a}) (s := c) h
  exact ⟨hu, σ a * ↑hu.unit⁻¹, by rw [mul_assoc, hu.val_inv_mul, mul_one], hb a (by simp)⟩

theorem scalar_cut (a : A) (hc : x.val.valuation c ≠ 0) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ (U = disc a c ∨ U = disc c a) := by
  rcases le_total (x.val.valuation a) (x.val.valuation c) with h | h
  · exact ⟨_, disc_open a c, disc_mem hc h, .inl rfl⟩
  · exact ⟨_, disc_open c a, disc_mem (((pos_of_ne_zero hc).trans_le h).ne') h, .inr rfl⟩

omit [IsTopologicalRing B] [IsUniformAddGroup B] [CompleteSpace B] [T0Space B]
  [IsTateRing B] in
theorem small_root [ContinuousConstSMul Bᵐᵒᵖ B] {d : ℕ} (hd : d ≠ 0) {t a w b : B}
    (ht : t ^ d = a) (hw : IsUnit w) (h : BoundedBy a (w ^ d)) (hwb : IsTopologicallyNilpotent b) :
    ∃ e : B, IsTopologicallyNilpotent e ∧ e * w = t * b := by
  obtain ⟨v, hv, hp⟩ := h
  have hpb : IsPowerBounded (t * ↑hw.unit⁻¹) := by
    apply IsPowerBounded.of_pow hd
    rw [mul_pow, ht, ← hv, mul_assoc, ← mul_pow, hw.mul_val_inv, one_pow, mul_one]
    exact hp
  exact ⟨_, hpb.isTopologicallyNilpotent_mul hwb,
    by rw [mul_right_comm, mul_assoc t _ w, hw.val_inv_mul, mul_one]⟩

variable {R : Type} [CommRing R] [Algebra A R] [TopologicalSpace R]
  [IsTopologicalRing R] [IsTateRing R] {d : ℕ} {z : A} {t : R}

theorem root_cut (hA : Continuous (algebraMap A R)) (hd : d ≠ 0)
    (ht : t ^ d = algebraMap A R z) (hz : x.val.valuation z = 0)
    (hc : x.val.valuation c ≠ 0) (b : R) :
    ∃ U : Set (spa (powerBoundedSubring A)), IsOpen U ∧ x ∈ U ∧
      ∀ (B : Type) [CommRing B] [UniformSpace B] [IsTopologicalRing B]
        [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsTateRing B]
        (φ : R →+* B) (hφ : Continuous φ),
        (∀ y, pull (σ := φ.comp (algebraMap A R)) (hφ.comp hA) y ∈ U) →
        ∃ e, IsTopologicallyNilpotent e ∧ e * φ (algebraMap A R c) = φ (t * b) := by
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  obtain ⟨n, hn⟩ := (hπ.isTopologicallyNilpotent.map hA).exists_pow_mul b
  let u := π ^ n
  have hu : IsUnit u := hπ.isUnit.pow _
  refine ⟨_, disc_open z ((u * c) ^ d),
    disc_mem (by rw [map_pow, map_mul]; exact pow_ne_zero _ (mul_ne_zero
      (hu.map x.val.valuation).ne_zero hc)) (by rw [hz]; exact zero_le), ?_⟩
  intro B _ _ _ _ _ _ _ φ hφ hy
  let σ := φ.comp (algebraMap A R)
  obtain ⟨hs, hb⟩ := disc_realize (a := z) (c := (u * c) ^ d) σ (hφ.comp hA) hy
  rw [map_pow] at hs hb
  have hw := isUnit_of_dvd_unit (dvd_pow_self (σ (u * c)) hd) hs
  have hb' : IsTopologicallyNilpotent (σ u * φ b) := by
    simpa only [σ, u, RingHom.comp_apply, map_pow, map_mul] using hn.map hφ
  have ht' : φ t ^ d = σ z := by rw [← map_pow, ht]; rfl
  obtain ⟨e, he, he'⟩ := small_root hd ht' hw hb hb'
  refine ⟨e, he, ?_⟩
  rw [map_mul, mul_left_comm, mul_left_comm (φ t)] at he'
  rw [map_mul]
  exact (hu.map σ).mul_left_cancel he'

theorem perturb_denom (x : spa (powerBoundedSubring A)) (a : A) {q : A} (hq : IsUnit q) :
    ∃ δ, IsTopologicallyNilpotent δ ∧ x.val.valuation (a + q * δ) ≠ 0 := by
  by_cases ha : x.val.valuation a = 0
  · obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
    refine ⟨π, hπ.isTopologicallyNilpotent, ?_⟩
    have h := ((hq.mul hπ.isUnit).map x.val.valuation).ne_zero
    rw [x.val.valuation.map_add_eq_of_lt_right (show x.val.valuation a <
      x.val.valuation (q * π) by rw [ha]; exact pos_of_ne_zero h)]
    exact h
  · exact ⟨0, IsTopologicallyNilpotent.zero, by simpa using ha⟩

/-- Every point of the branch locus has a common neighbourhood for all
realizations of a finite list of graph equations. -/
theorem branch_steps (hA : Continuous (algebraMap A R)) (hd : d ≠ 0)
    (ht : t ^ d = algebraMap A R z) (hz : x.val.valuation z = 0)
    (hdec : ∀ f : R, ∃ a b, f = algebraMap A R a + t * b)
    {q : A} (hq : IsUnit q) (g : R) (fs : List R) :
    ∃ U : Set (spa (powerBoundedSubring A)), IsOpen U ∧ x ∈ U ∧
      ∀ (B : Type) [CommRing B] [UniformSpace B] [IsTopologicalRing B]
        [IsUniformAddGroup B] [CompleteSpace B] [T0Space B] [IsTateRing B] [IsUniform B]
        (φ : R →+* B) (hφ : Continuous φ),
        (∀ y, pull (σ := φ.comp (algebraMap A R)) (hφ.comp hA) y ∈ U) →
        Steps g (algebraMap A R q :: fs) φ := by
  choose a b hab using hdec
  obtain ⟨δ, hδ, hc⟩ := perturb_denom x (a g) hq
  let c := a g + q * δ
  let L := (g :: algebraMap A R q :: fs).toFinset
  choose V hv hV hv' using fun f : R ↦ scalar_cut (a f) hc
  choose W hw hW hw' using fun f : R ↦ root_cut hA hd ht hz hc (b f)
  let U := disc c c ∩ ⋂ f ∈ L, V f ∩ W f
  refine ⟨U, (disc_open _ _).inter (isOpen_biInter_finset fun f _ ↦ (hv f).inter (hw f)),
    ⟨disc_mem hc le_rfl, Set.mem_iInter₂.mpr fun f _ ↦ ⟨hV f, hW f⟩⟩, ?_⟩
  intro B _ _ _ _ _ _ _ _ φ hφ hy
  let σ := φ.comp (algebraMap A R)
  have hσ : Continuous σ := hφ.comp hA
  have hvw (f : R) (hf : f ∈ L) (y) : pull hσ y ∈ V f ∩ W f :=
    Set.mem_iInter₂.mp (hy y).2 f hf
  have hu := (disc_realize (a := c) (c := c) σ hσ (fun y ↦ (hy y).1)).1
  obtain ⟨u, hun, hue⟩ := hw' g B φ hφ (fun y ↦ (hvw g (by simp [L]) y).2)
  have he : φ g + φ (algebraMap A R q) * σ δ = (1 + u)* σ c := by
    change φ g + σ q * σ δ = (1 + u) * σ (a g + q * δ)
    rw [add_mul, one_mul, show u * σ (a g + q * δ) = _ from hue, map_add, map_mul]
    conv_lhs => lhs; rw [hab g, map_add]
    change σ (a g) + φ (t * b g) + σ q * σ δ = _
    ring
  obtain ⟨v, hv, _⟩ := inv_small hun
  have hu' := (IsUnit.of_mul_eq_one v ((mul_comm _ _).trans hv)).mul hu
  have hs (f : R) (hf : f ∈ algebraMap A R q :: fs) :
      ∃ r, r * (φ g + φ (algebraMap A R q) * σ δ) = φ f ∧ Simple r := by
    rw [he]
    have hf' : f ∈ L := List.mem_toFinset.mpr (List.mem_cons_of_mem g hf)
    obtain ⟨e, hen, hee⟩ := hw' f B φ hφ (fun y ↦ (hvw f hf' y).2)
    have hrel : BoundedBy (σ (a f)) (σ c) ∨ BoundedBy (σ c) (σ (a f)) := by
      have hm (y) := (hvw f hf' y).1
      rcases hv' f with h | h
      · exact .inl (disc_realize (a := a f) (c := c) σ hσ (fun y ↦ h ▸ hm y)).2
      · exact .inr (disc_realize (a := c) (c := a f) σ hσ (fun y ↦ h ▸ hm y)).2
    have eq : φ f = σ (a f) + e * σ c := by
      rw [show e * σ c = _ from hee]
      exact (congrArg φ (hab f)).trans (map_add _ _ _)
    rw [eq]
    exact BoundedBy.simple (relative_perturb hrel hen hun) hu'
  apply graph_steps g _ fs φ (σ δ) 0 (hδ.map hσ) (he.symm ▸ hu')
    isPowerBounded_zero (hs _ List.mem_cons_self)
  intro f hf
  simpa only [sub_zero] using hs f (List.mem_cons_of_mem _ hf)

end Discs

end ScottishTwentyOne.TameRoot
end
