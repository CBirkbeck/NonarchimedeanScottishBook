module
public import LocalPerfectoid.Questions.Q21.RootStrict

/-! # Propagating the divisor through a full Laurent cover -/

@[expose] public section
noncomputable section
namespace ScottishTwentyOne.TameRoot
open TauCeti TauCeti.Huber ScottishNine ScottishNine.Laurent Topology Filter ScottishThirty.Patching
open TauCeti.ValuationSpectrum TauCeti.Huber.PairOfDefinition TauCeti.Localization UniformSpace
attribute [local instance] Classical.decEq

variable {A D E F : Type} [CommRing A] [CommRing D] [CommRing E] [CommRing F]
  [TopologicalSpace A] {z : A}

omit [TopologicalSpace A] in
theorem strict_retract [TopologicalSpace E] [TopologicalSpace F]
    {σ : A →+* E} {τ : A →+* F} (h : Strict z τ)
    (i : E →+* F) (j : F →+* E) (hi : Continuous i) (hj : Continuous j)
    (hij : j.comp i = RingHom.id _) (hσ : i.comp σ = τ) (hτ : j.comp τ = σ) : Strict z σ := by
  have hi' : IsInducing i := .of_comp hi hj (by
    change IsInducing (j.comp i)
    rw [hij]
    exact .id)
  constructor
  · rw [← hi'.of_comp_iff]
    convert h.1.comp hi' using 1
    ext x
    simp [← hσ]
  let I := Ideal.span ({σ z} : Set E)
  let J := Ideal.span ({τ z} : Set F)
  let m := (Ideal.Quotient.mk I).comp j
  have hJ (x) (hx : x ∈ J) : m x = 0 := by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change Ideal.Quotient.mk I (j _) = 0
    rw [map_mul, show j (τ z) = σ z from DFunLike.congr_fun hτ z, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  let f := Ideal.Quotient.lift J m hJ
  have hsur : Function.Surjective f := by
    intro b
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨Ideal.Quotient.mk J (i x), congrArg (Ideal.Quotient.mk I) (DFunLike.congr_fun hij x)⟩
  have hf : Continuous f :=
    Ideal.Quotient.continuous_lift J (f := m) (continuous_quot_mk.comp hj) hJ
  change DenseRange ((Ideal.Quotient.mk I).comp σ)
  convert hsur.denseRange.comp h.2 hf using 1
  ext a
  exact congrArg (Ideal.Quotient.mk I) (DFunLike.congr_fun hτ a).symm

variable [UniformSpace D] [IsUniformAddGroup D] [IsTopologicalRing D] [IsTateRing D]
    [CompleteSpace D] [T0Space D] [IsStablyUniform D]

theorem strict_upper [UniformSpace F] [IsUniformAddGroup F] [IsTopologicalRing F]
    [CompleteSpace F] [T0Space F] [IsTateRing F] [IsStablyUniform F]
    [UniformSpace E] [IsUniformAddGroup E] [IsTopologicalRing E]
    [CompleteSpace E] [T0Space E] [IsTateRing E]
    (hs : Splits z) (hp : Propagates z) (σ : A →+* F) (hc : Continuous σ) (ht : Strict z σ)
    (f : F) (q : F →+* E) (hq : Continuous q) (h : IsPowerBounded (q f)) :
    ∃ (B : Type) (_ : CommRing B) (_ : UniformSpace B) (_ : IsUniformAddGroup B)
      (_ : IsTopologicalRing B) (_ : CompleteSpace B) (_ : T0Space B) (_ : IsTateRing B)
      (v : F →+* B) (j : B →+* E), Continuous v ∧ Continuous j ∧ j.comp v = q ∧
        Strict z (v.comp σ) ∧ IsPowerBounded (v f) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := F)
  let S := Localization.Away (1 : F)
  let T : Finset F := {f, 1}
  have hT := P.hasDenominatorPower_denom_one T S
  let _ := P.locUniformSpace T 1 S hT
  have _ := P.isUniformAddGroup_locUniformSpace T 1 S hT
  have _ := P.isTopologicalRing_locUniformSpace T 1 S hT
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T 1 S hT
  let v := P.toCompletionLoc T 1 S hT
  have hv : IsPowerBounded (v f) := by
    have h' := isPowerBounded_completion_coe_of_isPowerBounded
      (P.isPowerBounded_divBy_locUniformSpace T 1 S hT (t := f) (by simp [T]))
    rw [show (divBy f 1 : S) = algebraMap F S f by
      simpa using divBy_mul_cancel_right (S := S) f 1] at h'
    simpa only [v, toCompletionLoc_apply] using h'
  have hu : IsUnit (q 1) := isUnit_one.map q
  have hi : (↑hu.unit⁻¹ : E) = 1 := by simp
  have hb (a) (ha : a ∈ T) : IsPowerBounded (q a * ↑hu.unit⁻¹) := by
    rw [hi, mul_one]
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact h
    · rw [Finset.mem_singleton.mp ha, map_one]
      exact isPowerBounded_one
  obtain ⟨j, ⟨hj, he⟩, _⟩ := P.existsUnique_continuous_ringHom_completion_locTopology
    T 1 S hT hq.continuousAt hu hb
  exact ⟨Completion S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, v, j, P.continuous_toCompletionLoc T 1 S hT, hj, he,
    hp F σ ht hc (hs F σ ht hc) P T 1 hT (.inl ⟨rfl, f, rfl⟩), hv⟩

omit [IsStablyUniform D] [T0Space D] [CompleteSpace D] [IsUniformAddGroup D] in
theorem strict_overlap [UniformSpace F] [IsUniformAddGroup F] [IsTopologicalRing F]
    [CompleteSpace F] [T0Space F] [IsTateRing F] [IsStablyUniform F]
    (hs : Splits z) (hp : Propagates z) (σ : A →+* D) (hc : Continuous σ)
    (f : D) (r : D →+* F) (hr : Continuous r) (ht : Strict z (r.comp σ))
    (y : F) (he : r f * y = 1) (hy : IsPowerBounded y)
    (P : PairOfDefinition D) (S : Type) [CommRing S] [Algebra D S] [IsLocalization.Away (1 * f) S]
    (d : P.HasDenominatorPower (↑({f * f, f, 1} : Finset D)) (1 * f) S) :
    letI := P.locUniformSpace (↑({f * f, f, 1} : Finset D)) (1 * f) S d
    letI := P.isUniformAddGroup_locUniformSpace _ _ _ d
    letI := P.isTopologicalRing_locUniformSpace _ _ _ d
    ∀ (q : F →+* Completion S), Continuous q → q.comp r = P.toCompletionLoc _ _ _ d →
      IsPowerBounded (q (r f)) → Strict z (q.comp (r.comp σ)) := by
  let T : Finset D := {f * f, f, 1}
  let _ := P.locUniformSpace T (1 * f) S d
  have _ := P.isUniformAddGroup_locUniformSpace T (1 * f) S d
  have _ := P.isTopologicalRing_locUniformSpace T (1 * f) S d
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T (1 * f) S d
  intro q hq hqr hf
  obtain ⟨B, _, _, _, _, _, _, _, v, j, hv, hj, hjv, hvs, hvf⟩ :=
    strict_upper hs hp (r.comp σ) (hr.comp hc) ht (r f) q hq hf
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := F)
  let u := v.comp r
  have hu : Continuous u := hv.comp hr
  have he' : u f * v y = 1 := by rw [show u f = v (r f) from rfl, ← map_mul, he, map_one]
  have hs' : IsUnit (u (1 * f)) := by
    rw [one_mul]; exact ⟨⟨_, _, he', (mul_comm _ _).trans he'⟩, rfl⟩
  have hi : (↑hs'.unit⁻¹ : B) = v y := by
    have h : u (1 * f) * v y = 1 := by rw [one_mul]; exact he'
    rw [← one_mul (v y), ← hs'.val_inv_mul, mul_assoc, h, mul_one]
  have hb (a) (ha : a ∈ T) : IsPowerBounded (u a * ↑hs'.unit⁻¹) := by
    rw [hi]
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · rw [map_mul, mul_assoc, he', mul_one]
      exact hvf
    · rw [he']
      exact isPowerBounded_one
    · rw [map_one, one_mul]
      exact IsPowerBounded.map_of_isPseudoUniformizer hπ hv.continuousAt hy
  obtain ⟨i, ⟨hic, hie⟩, _⟩ := P.existsUnique_continuous_ringHom_completion_locTopology
    T (1 * f) S d hu.continuousAt hs' hb
  have hij : j.comp i = RingHom.id _ := by
    apply P.eq_id_of_comp_toCompletionLoc_eq_self T (1 * f) S d _ (hj.comp hic)
    rw [RingHom.comp_assoc, hie, ← hqr]
    change j.comp (v.comp r) = q.comp r
    rw [← RingHom.comp_assoc, hjv]
  apply strict_retract hvs i j hic hj hij
  · change (i.comp (q.comp r)).comp σ = u.comp σ
    rw [hqr, hie]
  · rw [← RingHom.comp_assoc, hjv]

/-- Both Laurent charts and the overlap preserve the divisor conditions. -/
theorem strict_laurent (hs : Splits z) (hp : Propagates z) (σ : A →+* D)
    (hc : Continuous σ) (ht : Strict z σ) (f : D) :
    ∃ (B C E : Type) (_ : CommRing B) (_ : CommRing C) (_ : CommRing E)
      (_ : UniformSpace B) (_ : UniformSpace C) (_ : UniformSpace E)
      (_ : IsUniformAddGroup B) (_ : IsUniformAddGroup C) (_ : IsUniformAddGroup E)
      (_ : IsTopologicalRing B) (_ : IsTopologicalRing C) (_ : IsTopologicalRing E)
      (_ : IsTateRing B) (_ : IsTateRing C) (_ : IsTateRing E)
      (_ : CompleteSpace B) (_ : CompleteSpace C) (_ : CompleteSpace E)
      (_ : T2Space B) (_ : T2Space C) (_ : T2Space E)
      (_ : IsStablyUniform B) (_ : IsStablyUniform C) (_ : IsStablyUniform E)
      (l : D →+* B) (r : D →+* C) (p : B →+* E) (q : C →+* E),
      StrictCut l r p q ∧ Strict z (l.comp σ) ∧ Strict z (r.comp σ) ∧
      Strict z (p.comp (l.comp σ)) ∧ IsPowerBounded (l f) ∧
      (∃ y : C, r f * y = 1 ∧ IsPowerBounded y) ∧
      IsPowerBounded (p (l f)) ∧ (∃ z : E, p (l f) * z = 1 ∧ IsPowerBounded z) := by
  obtain ⟨P⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
  have : IsUniform D := IsStablyUniform.isUniform
  let S₁ := Localization.Away (1 : D)
  let S₂ := Localization.Away f
  let S₁₂ := Localization.Away (1 * f)
  let T₁ : Finset D := {f, 1}
  let T₂ : Finset D := {1}
  let T₁₂ : Finset D := {f * f, f, 1}
  have hT (T : Finset D) (h : 1 ∈ T) : IsOpen (Ideal.span (T : Set D) : Set D) := by
    rw [Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (show 1 ∈ (T : Set D) from h)) isUnit_one]
    simp
  have h₁ := P.hasDenominatorPower_denom_one T₁ S₁
  have h₂ := P.hasDenominatorPower_of_isOpen_span T₂ f S₂ (hT T₂ (by simp [T₂]))
  have h₁₂ := P.hasDenominatorPower_mul T₁ T₂ T₁₂ 1 f S₁ S₂ S₁₂
    (by simp [T₁, T₁₂]) (by simp [T₂, T₁₂]) h₁ h₂
  let _ := P.locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isUniformAddGroup_locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isTopologicalRing_locUniformSpace T₁ 1 S₁ h₁
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁ 1 S₁ h₁
  have _ := P.isStablyUniform_completion_locTopology T₁ 1 S₁ h₁
    (hT T₁ (by simp [T₁]))
  let _ := P.locUniformSpace T₂ f S₂ h₂
  have _ := P.isUniformAddGroup_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTopologicalRing_locUniformSpace T₂ f S₂ h₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₂ f S₂ h₂
  have _ := P.isStablyUniform_completion_locTopology T₂ f S₂ h₂
    (hT T₂ (by simp [T₂]))
  let _ := P.locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isUniformAddGroup_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTopologicalRing_locUniformSpace T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isTateRing_completion_locTopology_of_isTateRing T₁₂ (1 * f) S₁₂ h₁₂
  have _ := P.isStablyUniform_completion_locTopology T₁₂ (1 * f) S₁₂ h₁₂
    (hT T₁₂ (by simp [T₁₂]))
  let l := P.toCompletionLoc T₁ 1 S₁ h₁
  let r := P.toCompletionLoc T₂ f S₂ h₂
  let p := P.restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂])
  let q := P.restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f) (by simp [T₂, T₁₂])
  have hex : Function.Exact (l.prod r) (delta p q) :=
    laurentCover_exact_of_isUniform P f S₁ S₂ h₂ S₁₂
  have cut : Cut l r p q := by
    constructor
    · intro x
      exact sub_eq_zero.mp ((hex (l x, r x)).mpr ⟨x, rfl⟩)
    · intro x y hx hy
      exact (isClosedEmbedding_laurentCover_of_isUniform P f S₁ S₂ h₂).injective (Prod.ext hx hy)
    · intro x y h
      obtain ⟨a, ha⟩ := (hex (x, y)).mp (sub_eq_zero.mpr h)
      exact ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩
    · exact laurent_surjective P f S₁ S₂ S₁₂ h₁ h₂ h₁₂
  have H : StrictCut l r p q := strict_of_complete cut
    (P.continuous_toCompletionLoc T₁ 1 S₁ h₁) (P.continuous_toCompletionLoc T₂ f S₂ h₂)
    (P.continuous_restrictionRingHom T₁ 1 S₁ h₁ T₁₂ (1 * f) S₁₂ h₁₂ f rfl (by simp [T₁, T₁₂]))
    (P.continuous_restrictionRingHom T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1 (mul_comm 1 f)
      (by simp [T₂, T₁₂]))
  have hl : IsPowerBounded (l f) := by
    have h := isPowerBounded_completion_coe_of_isPowerBounded
      (P.isPowerBounded_divBy_locUniformSpace T₁ 1 S₁ h₁ (t := f) (by simp [T₁]))
    rw [show (divBy f 1 : S₁) = algebraMap D S₁ f by
      simpa using divBy_mul_cancel_right (S := S₁) f 1] at h
    simpa only [l, toCompletionLoc_apply] using h
  let y : Completion S₂ := ((divBy 1 f : S₂) : Completion S₂)
  have hy : IsPowerBounded y := isPowerBounded_completion_coe_of_isPowerBounded
    (P.isPowerBounded_divBy_locUniformSpace T₂ f S₂ h₂ (t := 1) (by simp [T₂]))
  have he : r f * y = 1 := by
    simp [r, y, ← Completion.coe_mul, Completion.coe_one]
  obtain ⟨π, hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Completion S₁)
  obtain ⟨ϖ, hϖ⟩ := IsTateRing.exists_isPseudoUniformizer (A := Completion S₂)
  have hs₁ := hp D σ ht hc (hs D σ ht hc) P T₁ 1 h₁ (.inl ⟨rfl, f, rfl⟩)
  have hs₂ := hp D σ ht hc (hs D σ ht hc) P T₂ f h₂ (.inr ⟨f, rfl, rfl⟩)
  have hb := IsPowerBounded.map_of_isPseudoUniformizer hπ H.cp.continuousAt hl
  have hs₁₂ : Strict z (p.comp (l.comp σ)) := by
    have e : p.comp l = q.comp r := RingHom.ext H.comm
    rw [← RingHom.comp_assoc, e, RingHom.comp_assoc]
    exact strict_overlap hs hp σ hc f r H.cr hs₂ y he hy P S₁₂ h₁₂ q H.cq
      (P.restrictionRingHom_comp_toCompletionLoc T₂ f S₂ h₂ T₁₂ (1 * f) S₁₂ h₁₂ 1
        (mul_comm 1 f) (by simp [T₂, T₁₂])) (H.comm f ▸ hb)
  exact ⟨Completion S₁, Completion S₂, Completion S₁₂,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    l, r, p, q, H, hs₁, hs₂, hs₁₂, hl, ⟨y, he, hy⟩,
    IsPowerBounded.map_of_isPseudoUniformizer hπ H.cp.continuousAt hl,
    q y, by rw [H.comm, ← map_mul, he, map_one],
    IsPowerBounded.map_of_isPseudoUniformizer hϖ H.cq.continuousAt hy⟩

end ScottishTwentyOne.TameRoot
end
