module

public import TauCeti.RingTheory.Perfectoid.Integral.Glueing
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.LocalRing

/-!
# Gluing across the reduced special fibre before completing

The torsion-free quotient may be incomplete. Its completion is glued to
the reduced special fibre of the original ring. Divisibility by every
power of `p` is detected on the two components together.
-/

@[expose] public section
noncomputable section

open TauCeti.Perfectoid Ideal

namespace ScottishTwenty.IntegralGlue

variable (p : ℕ) {S T : Type*} [CommRing S] [CommRing T]

local notation "C(" R ")" => AdicCompletion (Ideal.span {(p : R)}) R
local notation "r(" R ")" => Ideal.radical (Ideal.span {(p : R)})

private theorem approx (x : C(S)) (n : ℕ) :
    ∃ s : S, (p : C(S)) ^ n ∣ x - algebraMap S C(S) s := by
  obtain ⟨s, hs⟩ := AdicCompletion.exists_sub_algebraMap_mem_map_pow
    (Submodule.fg_span_singleton (p : S)) n x
  rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast,
    Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hs
  exact ⟨s, hs⟩

private theorem reflects {x : S} {n : ℕ} (h : (p : C(S)) ^ n ∣ algebraMap S C(S) x) :
    (p : S) ^ n ∣ x := by
  have h' : algebraMap S C(S) x ∈
      ((span {(p : S)}) ^ n).map (algebraMap S C(S)) := by
    rwa [Ideal.map_pow, Ideal.map_span, Set.image_singleton, map_natCast,
      Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  rw [← AdicCompletion.ker_evalₐ_eq_map_pow (Submodule.fg_span_singleton (p : S)) n,
    RingHom.mem_ker, RingHom.coe_coe, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, Ideal.Quotient.eq_zero_iff_mem, Ideal.span_singleton_pow,
    Ideal.mem_span_singleton] at h'
  exact h'

variable [hp : Fact p.Prime]

/-- Identify a candidate for the completion by approximation modulo `p`
and reflection of divisibility at all positive powers. -/
private theorem transfer [IsIntegralPerfectoid p T] (f : S →+* T)
    (hs : ∀ t : T, ∃ s : S, (p : T) ∣ t - f s)
    (hi : ∀ (s : S) (n : ℕ), 0 < n → (p : T) ^ n ∣ f s → (p : S) ^ n ∣ s) :
    IsIntegralPerfectoid p C(S) := by
  have hmap : (span {(p : S)}).map f ≤ span {(p : T)} := by
    rw [Ideal.map_span, Set.image_singleton, map_natCast]
  let g := AdicCompletion.liftOfComplete f hmap
  have hg (s : S) : g (algebraMap S C(S) s) = f s :=
    AdicCompletion.liftOfComplete_algebraMap f hmap s
  have : IsAdicComplete (span {(p : C(S))}) C(S) := by
    simpa only [Ideal.map_span, Set.image_singleton, map_natCast] using
      AdicCompletion.isAdicComplete_self (span {(p : S)}) (Submodule.fg_span_singleton _)
  have hinj : Function.Injective g := by
    apply (injective_iff_map_eq_zero g).mpr
    intro z hz
    apply IsHausdorff.eq_zero_of_forall_pow_dvd (p : C(S))
    intro n
    rcases n.eq_zero_or_pos with rfl | hn
    · simp
    obtain ⟨s, h⟩ := approx p z n
    have h' : (p : T) ^ n ∣ f s := by
      simpa only [map_pow, map_natCast, map_sub, hz, zero_sub, hg, dvd_neg] using map_dvd g h
    have h'' : (p : C(S)) ^ n ∣ algebraMap S C(S) s := by
      simpa only [map_pow, map_natCast] using map_dvd (algebraMap S C(S)) (hi s n hn h')
    exact (dvd_sub_left h'').mp h
  have hsurj : Function.Surjective g := by
    have : IsHausdorff ((span {(p : C(S))}).map g) T := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
      infer_instance
    apply surjective_of_mk_map_comp_surjective (I := span {(p : C(S))})
    intro z
    obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨s, h⟩ := hs t
    refine ⟨algebraMap S C(S) s, Eq.symm ?_⟩
    rw [RingHom.comp_apply, hg, Ideal.Quotient.eq, Ideal.map_span, Set.image_singleton,
      map_natCast, mem_span_singleton]
    exact h
  exact IsIntegralPerfectoid.of_ringEquiv (RingEquiv.ofBijective g ⟨hinj, hsurj⟩).symm

omit hp in
private theorem map_radical (f : S →+* T) {x : S} (hx : x ∈ r(S)) : f x ∈ r(T) := by
  obtain ⟨n, hn⟩ := hx
  refine ⟨n, ?_⟩
  rw [Ideal.mem_span_singleton] at hn ⊢
  simpa only [map_pow, map_natCast] using map_dvd f hn

omit hp in
private theorem reflect_radical {x : S} (hx : algebraMap S C(S) x ∈ r(C(S))) : x ∈ r(S) := by
  obtain ⟨n, hn⟩ := hx
  rw [Ideal.mem_span_singleton, ← map_pow] at hn
  exact ⟨n, Ideal.mem_span_singleton.mpr <| by
    simpa only [pow_one] using reflects p (n := 1) (x := x ^ n) (by simpa using hn)⟩

private theorem special (hker : ∀ x : S, ∃ y : S, x - y ^ p ∈ r(S)) :
    IsIntegralPerfectoid p (S ⧸ r(S)) := by
  have hz : (p : S ⧸ r(S)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk r(S))]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (le_radical (mem_span_singleton_self _))
  rcases subsingleton_or_nontrivial (S ⧸ r(S)) with h | h
  · exact IsIntegralPerfectoid.of_subsingleton p _
  have : CharP (S ⧸ r(S)) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hz
  have : IsReduced (S ⧸ r(S)) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp (Ideal.radical_isRadical _)
  apply (isIntegralPerfectoid_iff_perfectRing_of_natCast_eq_zero hz).mpr
  apply PerfectRing.ofSurjective _ p
  intro z
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := hker x
  refine ⟨Ideal.Quotient.mk r(S) y, ?_⟩
  change (Ideal.Quotient.mk r(S) y) ^ p = _
  rw [← map_pow]
  exact (Ideal.Quotient.eq.mpr hy).symm

omit hp in
private theorem reflect_power [IsReduced S] (f : S →+* T) (hf : Function.Surjective f)
    (ht : ∀ x, f x = 0 → ∃ n : ℕ, (p : S) ^ n * x = 0)
    (x : S) (n : ℕ) (hn : 0 < n) (h : (p : T) ^ n ∣ f x) (hx : x ∈ r(S)) :
    (p : S) ^ n ∣ x := by
  obtain ⟨t, he⟩ := h
  obtain ⟨s, rfl⟩ := hf t
  let d := x - (p : S) ^ n * s
  obtain ⟨k, hk⟩ := ht d (by simp only [d, map_sub, map_mul, map_pow, map_natCast, he, sub_self])
  have hd : d ∈ r(S) := sub_mem hx <| le_radical <| Ideal.mem_span_singleton.mpr
    (dvd_mul_of_dvd_left (dvd_pow_self _ hn.ne') _)
  obtain ⟨m, hm⟩ := hd
  obtain ⟨z, hz⟩ := mem_span_singleton.mp hm
  have h0 : d = 0 := IsReduced.eq_zero _ ⟨m * k + 1, by
    rw [pow_succ, pow_mul, hz, mul_pow, mul_right_comm, hk, zero_mul]⟩
  exact ⟨s, sub_eq_zero.mp h0⟩

/-- Glue the perfectoid completion of a quotient by power torsion to the
reduced special fibre. The quotient need not be complete or separated. -/
theorem perfectoid_of_surjective [IsReduced S] (f : S →+* T) (hf : Function.Surjective f)
    (ht : ∀ x, f x = 0 → ∃ n : ℕ, (p : S) ^ n * x = 0)
    (h : IsIntegralPerfectoid p C(T))
    (hker : ∀ x : S, ∃ y : S, x - y ^ p ∈ r(S))
    (hlift : ∀ x : T, x ∈ r(T) → ∃ y : S, y ∈ r(S) ∧ f y = x) :
    IsIntegralPerfectoid p C(S) := by
  have hB := special p hker
  let φ := (algebraMap T C(T)).comp f
  let q := Ideal.Quotient.mk r(C(T))
  let b := Ideal.Quotient.mk r(S)
  let g : (S ⧸ r(S)) →+* (C(T) ⧸ r(C(T))) :=
    Ideal.Quotient.lift r(S) (q.comp φ) fun x hx ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (map_radical p φ hx)
  have hc : q.comp φ = g.comp b := RingHom.ext fun _ ↦ rfl
  let e := q.pullbackLift g φ b hc
  have he₁ (s : S) : q.pullbackFst g (e s) = φ s :=
    RingHom.congr_fun (RingHom.pullbackFst_comp_pullbackLift φ b hc) s
  have he₂ (s : S) : q.pullbackSnd g (e s) = b s :=
    RingHom.congr_fun (RingHom.pullbackSnd_comp_pullbackLift φ b hc) s
  have hpT : (p : C(T)) ∈ r(C(T)) := le_radical (mem_span_singleton_self _)
  have hE : IsIntegralPerfectoid p (q.pullback g) :=
    IsIntegralPerfectoid.pullback_quotient_radical hpT g
  have hpB : (p : S ⧸ r(S)) = 0 := by
    rw [← map_natCast b]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (le_radical (mem_span_singleton_self _))
  apply transfer p e
  · intro z
    obtain ⟨s, hs⟩ := Ideal.Quotient.mk_surjective (I := r(S)) z.val.2
    change b s = _ at hs
    have hdiff : z.val.1 - φ s ∈ r(C(T)) := by
      apply Ideal.Quotient.eq.mp
      change q z.val.1 = q (φ s)
      rw [q.pullback_comm_sq_apply g z, ← hs]
      exact (RingHom.congr_fun hc s).symm
    -- Approximation modulo p² makes the first component of the error
    -- divisible by p with quotient still vanishing on the overlap.
    obtain ⟨t, ht'⟩ := approx p (z.val.1 - φ s) 2
    have htT : t ∈ r(T) := by
      apply reflect_radical p
      have hh : z.val.1 - φ s - algebraMap T C(T) t ∈ r(C(T)) :=
        le_radical (mem_span_singleton.mpr ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans ht'))
      simpa only [sub_sub_cancel] using sub_mem hdiff hh
    obtain ⟨u, hu, rfl⟩ := hlift t htT
    obtain ⟨c, hc'⟩ := ht'
    let w : q.pullback g := ⟨((p : C(T)) * c, 0), by
      change q ((p : C(T)) * c) = g 0
      rw [map_zero]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_mem_right _ _ hpT)⟩
    refine ⟨s + u, w, Subtype.ext (Prod.ext ?_ ?_)⟩
    · change q.pullbackFst g (z - e (s + u)) = q.pullbackFst g ((p : q.pullback g) * w)
      rw [map_sub, map_mul, map_natCast, he₁]
      change z.val.1 - φ (s + u) = (p : C(T)) * ((p : C(T)) * c)
      rw [map_add, ← sub_sub, ← mul_assoc, ← sq]
      exact hc'
    · change q.pullbackSnd g (z - e (s + u)) = q.pullbackSnd g ((p : q.pullback g) * w)
      rw [map_sub, map_mul, map_natCast, he₂]
      change z.val.2 - b (s + u) = (p : S ⧸ r(S)) * 0
      rw [map_add, hs, show b u = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hu,
        add_zero, sub_self, mul_zero]
  · intro s n hn hd
    apply reflect_power p f hf ht s n hn
    · apply reflects p
      have h' := map_dvd (q.pullbackFst g) hd
      rw [map_pow, map_natCast, he₁] at h'
      exact h'
    · have h' := map_dvd (q.pullbackSnd g) hd
      rw [map_pow, map_natCast, he₂, hpB, zero_pow hn.ne', zero_dvd_iff] at h'
      exact Ideal.Quotient.eq_zero_iff_mem.mp h'

local notation "J(" R ")" => RingHom.ker (algebraMap R (Localization.Away (p : R)))

/-- The completed quotient by the kernel of inversion of `p` and the
reduced special fibre suffice to test perfectoidness of the completion. -/
theorem perfectoid (S : Type*) [CommRing S] [IsReduced S]
    (h : IsIntegralPerfectoid p C(S ⧸ J(S)))
    (hker : ∀ x : S, ∃ y : S, x - y ^ p ∈ r(S))
    (hlift : ∀ x : S ⧸ J(S), x ∈ r(S ⧸ J(S)) →
      ∃ y : S, y ∈ r(S) ∧ Ideal.Quotient.mk J(S) y = x) :
    IsIntegralPerfectoid p C(S) := by
  refine perfectoid_of_surjective p (Ideal.Quotient.mk J(S)) Ideal.Quotient.mk_surjective
    ?_ h hker hlift
  intro x hx
  rw [Ideal.Quotient.eq_zero_iff_mem, RingHom.mem_ker] at hx
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (p : S)) _ _).mp hx
  exact ⟨n, hn⟩

end ScottishTwenty.IntegralGlue
end
