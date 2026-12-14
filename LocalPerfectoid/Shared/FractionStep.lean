module
public import LocalPerfectoid.Shared.RootPolynomial
public import LocalPerfectoid.Shared.FractionBounds
public import LocalPerfectoid.Shared.Good

/-!
# Perfectoidness for one fraction with a compatible system of roots

Write D for the union of the polynomial rings in the successive roots
of the fraction, taken inside the algebraic localisation. A relation
at a sufficiently high level can be cleared after multiplying by w^p,
where w is a fixed pseudouniformiser. This gives the bounded loss estimate
before completion, including when the localisation topology is nonseparated.
-/
@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Step
open TauCeti TauCeti.Huber TauCeti.Perfectoid Polynomial Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime]
variable {A S : Type*} [CommRing A] [CommRing S] [Algebra A S]

theorem away_root (a b : A) {n : ℕ} (hn : n ≠ 0) (he : a^n = b)
    [IsLocalization.Away b S] : IsLocalization.Away a S := by
  apply IsLocalization.Away.mk
  · rw [← isUnit_pow_iff hn, ← map_pow, he]
    exact IsLocalization.Away.algebraMap_isUnit _
  · intro z
    obtain ⟨m,x,hx⟩ := IsLocalization.Away.surj b z
    exact ⟨n*m,x,by rw [pow_mul,← map_pow,he,hx]⟩
  · intro x y hxy
    obtain ⟨m,hm⟩ := IsLocalization.Away.exists_of_eq b hxy
    exact ⟨n*m,by rw [pow_mul,he,hm]⟩

variable [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A] [IsTateRing A]

omit [IsUniformAddGroup A] in
theorem eventually_dvd (a : ℕ → powerBoundedSubring A) (ha : ∀ n, a (n+1)^p = a n)
    (hu : IsUnit (a 0 : A)) (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    ∀ᶠ n in atTop, a n ∣ w^p := by
  obtain ⟨m, hm⟩ := (isBounded_singleton (↑hu.unit⁻¹ : A)).exists_pow_mul_subset
    hw.isTopologicallyNilpotent ((isOpen_powerBoundedSubring A).mem_nhds
      (powerBoundedSubring A).zero_mem)
  have hdiv : a 0 ∣ w^m := by
    refine ⟨⟨_,hm (Set.mul_mem_mul rfl rfl)⟩,Subtype.ext ?_⟩
    change (w:A)^m = (a 0 : A) * ((w:A)^m * (↑hu.unit⁻¹ : A))
    rw [mul_left_comm,hu.mul_val_inv,mul_one]
  filter_upwards [eventually_ge_atTop m] with n hn
  have hn' := pow_ne_zero n hp.out.ne_zero
  have hau : IsUnit (a n : A) := (isUnit_pow_iff hn').mp
    (by rw [← Subring.coe_pow,at_zero a ha];exact hu)
  apply (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := A) hn' hau).mp
  rw [at_zero a ha,← pow_mul]
  exact hdiv.trans (pow_dvd_pow w (hn.trans
    ((Nat.lt_two_pow_self (n := n)).le.trans ((Nat.pow_le_pow_left hp.out.two_le n).trans
      (Nat.le_mul_of_pos_left _ hp.out.pos)))))

omit [IsUniformAddGroup A] in
theorem clear_relation (f g : ℕ → powerBoundedSubring A)
    [IsLocalization.Away (g 0 : A) S] (hu : IsUnit (f 0 : A) ∨ IsUnit (g 0 : A))
    (hf : ∀ n, f (n+1)^p = f n) (hg : ∀ n, g (n+1)^p = g n)
    (x : ℕ → S) (hx : ∀ n, algebraMap A S (g n : A) * x n = algebraMap A S (f n : A))
    (w : powerBoundedSubring A) (hw : IsPseudoUniformizer (w : A)) :
    ∀ᶠ n in atTop, ∀ e : Polynomial (powerBoundedSubring A),
      e.eval₂ ((algebraMap A S).comp (powerBoundedSubring A).subtype) (x n) = 0 →
      ∃ b, C (w^p) * e = (C (g n) * X - C (f n)) * b := by
  have h : ∀ᶠ n in atTop, (f n ∣ w^p ∨ g n ∣ w^p) :=
    hu.elim (fun h ↦ (eventually_dvd f hf h w hw).mono fun _ h' ↦ Or.inl h')
      (fun h ↦ (eventually_dvd g hg h w hw).mono fun _ h' ↦ Or.inr h')
  filter_upwards [h] with n hn
  have hn' := pow_ne_zero n hp.out.ne_zero
  have e1 : (g n : A)^(p^n) = (g 0 : A) := congrArg Subtype.val (at_zero g hg n)
  have e2 : (f n : A)^(p^n) = (f 0 : A) := congrArg Subtype.val (at_zero f hf n)
  have := away_root (S := S) _ _ hn' e1
  have hu' : IsUnit (f n : A) ∨ IsUnit (g n : A) := by
    rwa [← isUnit_pow_iff hn', e2, ← isUnit_pow_iff (a := (g n : A)) hn', e1]
  intro e he
  obtain ⟨μ,hμ,u,hu''⟩ : ∃ μ, (μ = f n ∨ μ = g n) ∧ μ ∣ w^p :=
    hn.elim (fun h ↦ ⟨_,Or.inl rfl,h⟩) (fun h ↦ ⟨_,Or.inr rfl,h⟩)
  obtain ⟨b,hb⟩ := gaussRelationPB (f n) (g n) hu' (x n) (hx n) e he μ hμ
  exact ⟨b * C u, by rw [hu'',map_mul,mul_right_comm,hb,mul_assoc]⟩

variable [CompleteSpace A] [T2Space A] [IsPerfectoidTateRing p A]

theorem precompletion (f g : ℕ → powerBoundedSubring A)
    [IsLocalization.Away (g 0 : A) S] (hu : IsUnit (f 0 : A) ∨ IsUnit (g 0 : A))
    (hf : ∀ n, f (n+1)^p = f n) (hg : ∀ n, g (n+1)^p = g n)
    (x : ℕ → S) (hx : ∀ n, algebraMap A S (g n : A) * x n = algebraMap A S (f n : A))
    (hx' : ∀ n, x (n+1)^p = x n)
    (P : PairOfDefinition A) (T : Finset A)
    (ht : (f 0 : A) ∈ T) (hT : ∀ t ∈ T, t = (f 0 : A) ∨ t = (g 0 : A))
    (hden : P.HasDenominatorPower T (g 0 : A) S) :
    letI := P.locUniformSpace T (g 0 : A) S hden
    letI := P.isUniformAddGroup_locUniformSpace T (g 0 : A) S hden
    letI := P.isTopologicalRing_locUniformSpace T (g 0 : A) S hden
    letI := P.isTateRing_completion_locTopology_of_isTateRing T (g 0 : A) S hden
    IsPerfectoidTateRing p (Completion S) := by
  let _ := P.locUniformSpace T (g 0 : A) S hden
  have _ := P.isUniformAddGroup_locUniformSpace T (g 0 : A) S hden
  have _ := P.isTopologicalRing_locUniformSpace T (g 0 : A) S hden
  have _ := P.isHuberRing_locUniformSpace T (g 0 : A) S hden
  have hc : Continuous (algebraMap A S) := by
    have h := P.continuous_algebraMap_locTopology T (g 0 : A) S hden
    rw [← P.locUniformSpace_toTopologicalSpace T _ S hden] at h
    exact h
  have : IsTateRing S := IsTateRing.of_continuous hc
  have : IsUniform A := IsPerfectoidTateRing.isUniform p
  let j := (algebraMap A S).comp (powerBoundedSubring A).subtype
  obtain ⟨D,hD⟩ := union_subring j x hx'
  obtain ⟨hb,ho⟩ := fractionBounds f g hg x hx hx' D hD P T ht hT hden
  let i : powerBoundedSubring A →+* D := j.codRestrict D
    (fun r ↦ (hD _).mpr ⟨0,C r,eval₂_C _ _⟩)
  let t (n : ℕ) : D := ⟨_,(hD _).mpr ⟨n,X,eval₂_X _ _⟩⟩
  have ht' (n : ℕ) : t (n+1)^p = t n := Subtype.ext (hx' n)
  have present (a : D) : ∀ᶠ n in atTop, ∃ e, eval₂ i (t n) e = a := by
    filter_upwards [later j x hx' a ((hD _).mp a.property)] with n hn
    obtain ⟨e, he⟩ := hn
    exact ⟨e,Subtype.ext (by rw [← Subring.subtype_apply,Polynomial.hom_eval₂]; exact he)⟩
  obtain ⟨π⟩ := (inferInstance : Nonempty (PseudoUniformizerRoots p A))
  let w := π.rootPB 2
  have hw : IsPseudoUniformizer (w:A) := by
    rw [show (w:A) = π.root 2 from π.coe_rootPB 2]
    exact π.isPseudoUniformizer_root 2
  have hwp : w^(4*p) ∣ (p : powerBoundedSubring A) := by
    have h4 : 4 ≤ p^2 := Nat.pow_le_pow_left hp.out.two_le 2
    apply (pow_dvd_pow w (Nat.mul_le_mul_right p h4)).trans
    rw [pow_mul,show w^(p^2) = π.rootPB 0 from π.rootPB_pow 2]
    exact π.rootPB_pow_dvd 0
  have hs : ∀ a : powerBoundedSubring A, ∃ b, (p:powerBoundedSubring A) ∣ a - b^p :=
    IsPerfectoidTateRing.exists_natCast_dvd_sub_pow
  have hw' : IsPseudoUniformizer (i w : S) := hw.map hc
  apply perfectoid_of_loss p D (ho.mem_nhds D.zero_mem) hb (i w) hw'
  · simpa only [map_pow,map_natCast] using map_dvd i hwp
  · intro a ha
    obtain ⟨b,he⟩ := ha
    obtain ⟨n,hrel,⟨e,he'⟩,⟨q,hq⟩⟩ :=
      ((clear_relation f g hu hf hg x hx w hw).and ((present a).and (present b))).exists
    let z := e^p - (C (w^2))^p * q
    have hz : z.eval₂ i (t n) = 0 := by
      simp only [z,eval₂_sub,eval₂_pow,eval₂_mul,eval₂_C,he',hq,map_pow,he,sub_self]
    have hz' := congrArg D.subtype hz
    rw [Polynomial.hom_eval₂,map_zero] at hz'
    obtain ⟨c,hc'⟩ := hrel z hz'
    have hd : (w^2)^p ∣ (p:powerBoundedSubring A) := by
      rw [← pow_mul]
      exact (pow_dvd_pow w (by omega)).trans hwp
    have hbij : Function.Bijective (frobeniusModPow p hd) :=
      ⟨(frobeniusModPow_injective_iff hd).mpr fun a ↦
        (IsIntegrallyClosedIn.pow_dvd_pow_iff (A := A) hp.out.ne_zero (hw.isUnit.pow 2)).mp,
       (frobeniusModPow_surjective_iff hd).mpr fun a ↦ by
        obtain ⟨b,hb⟩ := hs a; exact ⟨b,hd.trans hb⟩⟩
    have hr : IsRegular (i w) :=
      ⟨fun _ _ h ↦ Subtype.ext (hw'.isUnit.mul_left_cancel (congrArg Subtype.val h)),
       fun _ _ h ↦ Subtype.ext (hw'.isUnit.mul_right_cancel (congrArg Subtype.val h))⟩
    have key := descend p i w hd hbij hr (f (n+1)) (g (n+1)) (t (n+1))
      (Subtype.ext (hx _)) e q c (by rw [hf,hg];exact hc')
    rwa [ht',he'] at key
  · intro a
    obtain ⟨n,e,he⟩ := (present a).exists
    rw [← he]
    exact eval_surj_mod p i hs _ _ (ht' n) e

end LocalPerfectoid.ScottishBook.Step
end
