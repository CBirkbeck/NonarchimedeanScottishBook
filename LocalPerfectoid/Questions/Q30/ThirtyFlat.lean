module

public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic.Linarith
public import LocalPerfectoid.Questions.Q30.ThirtyPatching
public import TauCeti.RingTheory.Huber.Restricted.Laurent

/-!
# Quotients and singleton presentations for Problem 30

A radial cut remains exact after division by an element that is regular
on the overlap. When the overlap restrictions have one-variable Laurent
presentations, flatness follows from Wedhorn's lemma and the pullback
theorem applies to the quotient rings.
-/

@[expose] public section
namespace ScottishThirty.Patching

open TauCeti.Huber

section Algebra
variable {A B C D A' B' C' D' : Type}
    [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [CommRing A'] [CommRing B'] [CommRing C'] [CommRing D']

/-- The short exact sequence at a cut, expressed with ring maps. -/
structure Cut (l : A →+* B) (r : A →+* C) (p : B →+* D) (q : C →+* D) : Prop where
  comm : ∀ x, p (l x) = q (r x)
  sep : ∀ x y, l x = l y → r x = r y → x = y
  glue : ∀ b c, p b = q c → ∃ x, l x = b ∧ r x = c
  diff : ∀ d, ∃ b c, p b - q c = d

/-- A presentation of the quotient by one element. -/
structure Modulo (s : A →+* A') (g : A) : Prop where
  onto : Function.Surjective s
  ker : ∀ x, s x = 0 ↔ ∃ y, x = g * y

theorem Modulo.kill {s : A →+* A'} {g : A} (hs : Modulo s g) : s g = 0 :=
  (hs.ker g).mpr ⟨1, (mul_one _).symm⟩

theorem modulo_mk (g : A) : Modulo (Ideal.Quotient.mk (Ideal.span {g})) g where
  onto := Ideal.Quotient.mk_surjective
  ker x := by rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; rfl

/-- Exactness passes to the quotient under regularity on the overlap alone. -/
theorem Cut.modulo
    {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    (H : Cut l r p q) (g : A) (reg : Function.Injective (fun d ↦ p (l g) * d))
    {s : A →+* A'} {t : B →+* B'} {u : C →+* C'} {v : D →+* D'}
    (hs : Modulo s g) (ht : Modulo t (l g)) (hu : Modulo u (r g))
    (hv : Modulo v (p (l g)))
    (l' : A' →+* B') (r' : A' →+* C') (p' : B' →+* D') (q' : C' →+* D')
    (hl : ∀ x, l' (s x) = t (l x)) (hr : ∀ x, r' (s x) = u (r x))
    (hp : ∀ x, p' (t x) = v (p x)) (hq : ∀ x, q' (u x) = v (q x)) :
    Cut l' r' p' q' where
  comm x := by
    obtain ⟨a, rfl⟩ := hs.onto x
    rw [hl, hr, hp, hq, H.comm]
  sep x y hx hy := by
    obtain ⟨a, ha⟩ := hs.onto (x - y)
    have hb : t (l a) = 0 := by rw [← hl, ha, map_sub, hx, sub_self]
    have hc : u (r a) = 0 := by rw [← hr, ha, map_sub, hy, sub_self]
    obtain ⟨b, hb'⟩ := (ht.ker _).mp hb
    obtain ⟨c, hc'⟩ := (hu.ker _).mp hc
    have he : p b = q c := by
      apply reg
      change p (l g) * p b = p (l g) * q c
      rw [← map_mul, ← hb', H.comm, hc', map_mul, H.comm]
    obtain ⟨z, hz, hz'⟩ := H.glue b c he
    have he' : a = g * z :=
      H.sep _ _ (by rw [map_mul, hz, hb']) (by rw [map_mul, hz', hc'])
    exact sub_eq_zero.mp (ha.symm.trans ((hs.ker _).mpr ⟨_, he'⟩))
  glue x y h := by
    obtain ⟨b, rfl⟩ := ht.onto x
    obtain ⟨c, rfl⟩ := hu.onto y
    rw [hp, hq] at h
    obtain ⟨d, hd⟩ := (hv.ker (p b - q c)).mp (by rw [map_sub, h, sub_self])
    obtain ⟨e, f, hef⟩ := H.diff d
    have he : p (b - l g * e) = q (c - r g * f) := by
      rw [map_sub, map_sub, map_mul, map_mul, sub_eq_sub_iff_sub_eq_sub,
        hd, ← hef, mul_sub, H.comm]
    obtain ⟨a, ha, ha'⟩ := H.glue _ _ he
    exact ⟨s a, by rw [hl, ha, map_sub, map_mul, ht.kill, zero_mul, sub_zero],
      by rw [hr, ha', map_sub, map_mul, hu.kill, zero_mul, sub_zero]⟩
  diff d := by
    obtain ⟨z, rfl⟩ := hv.onto d
    obtain ⟨b, c, hbc⟩ := H.diff z
    exact ⟨t b, u c, by rw [hp, hq, ← map_sub, hbc]⟩

end Algebra

section Laurent
variable {B D : Type} [NormedCommRing B] [NonarchimedeanRing B] [IsTateRing B]
    [CommRing D]

/-- A one-variable presentation of a restriction to a rational singleton. -/
def SingletonPresentation (p : B →+* D) : Prop :=
  ∃ (u : B) (e : (restrictedMvPowerSeriesSubring 1 B ⧸
      Ideal.span {algebraMap B (restrictedMvPowerSeriesSubring 1 B) u - restrictedX 0}) ≃+* D),
    ∀ b, e (algebraMap B _ b) = p b

theorem SingletonPresentation.flat [CompleteSpace B] [IsNoetherianRing B]
    {p : B →+* D} (h : SingletonPresentation p) : p.Flat := by
  obtain ⟨u, e, he⟩ := h
  let S := restrictedMvPowerSeriesSubring 1 B ⧸
    Ideal.span {algebraMap B (restrictedMvPowerSeriesSubring 1 B) u - restrictedX 0}
  have hflat : (algebraMap B S).Flat :=
    RingHom.flat_algebraMap_iff.mpr (flat_quotient_algebraMap_sub_restrictedX B u)
  have heq : e.toRingHom.comp (algebraMap B S) = p := RingHom.ext he
  rw [← heq]
  exact hflat.comp (RingHom.Flat.of_bijective e.bijective)

end Laurent

section Banach
variable {𝕜 A B C D : Type} [NontriviallyNormedField 𝕜] [CommRing A]
    [NormedCommRing B] [NormedCommRing C] [NormedCommRing D]
    [NormedAlgebra 𝕜 B] [NormedAlgebra 𝕜 C] [NormedAlgebra 𝕜 D]
    [NonarchimedeanRing B] [NonarchimedeanRing C] [IsTateRing B] [IsTateRing C]
    [CompleteSpace B] [CompleteSpace C] [CompleteSpace D]
    [IsNoetherianRing B] [IsNoetherianRing C] [IsNoetherianRing D]

/-- The local noetherianity step in the quotient induction at a rational cut. -/
theorem noetherian_of_singletons (l : A →+* B) (r : A →+* C)
    (p : B →ₐ[𝕜] D) (q : C →ₐ[𝕜] D) (hp : Continuous p) (hq : Continuous q)
    (H : Cut l r p.toRingHom q.toRingHom) (dp : DenseRange p) (dq : DenseRange q)
    (fp : SingletonPresentation p.toRingHom) (fq : SingletonPresentation q.toRingHom) :
    IsNoetherianRing A :=
  noetherian_pullback l r p q hp hq H.comm H.sep H.glue fp.flat fq.flat dp dq H.diff

end Banach
end ScottishThirty.Patching

namespace ScottishThirty.Patching

/-- Set the finitely many free infinitesimal coordinates to zero using
the retraction r. Noetherianity of the quotient by each nonzero scalar
lift then suffices for noetherianity of the full algebra. -/
theorem noetherian_of_retract {A R : Type} [CommRing A] [CommRing R]
    [Algebra R A] [Module.Finite R A] (r : A →ₐ[R] R)
    (hq : ∀ g : R, g ≠ 0 → IsNoetherianRing (A ⧸ Ideal.span {algebraMap R A g})) :
    IsNoetherianRing A := by
  have hq' (g : R) (hg : g ≠ 0) : IsNoetherianRing (R ⧸ Ideal.span {g}) := by
    let f := (Ideal.Quotient.mk (Ideal.span {g})).comp r.toRingHom
    let J := Ideal.span {algebraMap R A g}
    have hf : Function.Surjective f := by
      intro x
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨algebraMap R A y, by simp [f]⟩
    have hJ : ∀ a ∈ J, f a = 0 := by
      intro a ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp ha
      rw [map_mul, show f (algebraMap R A g) = 0 from
        (by simp [f]), zero_mul]
    have : IsNoetherianRing (A ⧸ J) := hq g hg
    exact isNoetherianRing_of_surjective _ _ (Ideal.Quotient.lift J f hJ)
      (Ideal.Quotient.lift_surjective_of_surjective J hJ hf)
  have : IsNoetherianRing R := by
    rw [isNoetherianRing_iff_ideal_fg]
    intro I
    by_cases h : I = ⊥
    · rw [h]
      exact Submodule.fg_bot
    obtain ⟨g, hg, hg'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    let J := Ideal.span {g}
    have : IsNoetherianRing (R ⧸ J) := hq' g hg'
    apply Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (f := Ideal.Quotient.mk J)
    · exact IsNoetherian.noetherian _
    · rw [Ideal.mk_ker, inf_eq_right.mpr
        (show J ≤ I from (Ideal.span_singleton_le_iff_mem _).mpr hg)]
      exact Submodule.fg_span_singleton _
    · exact Ideal.Quotient.mk_surjective
  exact IsNoetherianRing.of_finite R A

open Set

/-- A local property stable under gluing at rational cuts holds on the
whole interval. The statement only assumes the local property for pieces
with rational endpoints, allowing the two original endpoints as well. -/
theorem rational_subdivision {a b : ℝ} (hab : a < b) (Q : ℝ → ℝ → Prop)
    (glue : ∀ l r : ℝ, a ≤ l → r ≤ b → (l = a ∨ ∃ q : ℚ, ↑q = l) →
      (r = b ∨ ∃ q : ℚ, ↑q = r) → ∀ t : ℚ, l < t → (t : ℝ) < r →
      Q l t → Q t r → Q l r)
    (loc : ∀ s ∈ Icc a b, ∃ U : Set ℝ, IsOpen U ∧ s ∈ U ∧
      ∀ l r : ℝ, a ≤ l → r ≤ b → l < r →
      (l = a ∨ ∃ q : ℚ, ↑q = l) → (r = b ∨ ∃ q : ℚ, ↑q = r) →
      Icc l r ⊆ U → Q l r) : Q a b := by
  choose U hopen hmem hsmall using fun s : Icc a b ↦ loc s s.property
  have hcover : Icc a b ⊆ ⋃ s, U s := fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hmem _⟩
  obtain ⟨δ, hδ, h⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hopen hcover
  have part (n : ℕ) (l r : ℝ) (hl : a ≤ l) (hr : r ≤ b) (hlr : l < r)
      (hl' : l = a ∨ ∃ q : ℚ, ↑q = l) (hr' : r = b ∨ ∃ q : ℚ, ↑q = r)
      (hlen : (r - l) * (2 / 3 : ℝ) ^ n < δ) : Q l r := by
    induction n generalizing l r with
    | zero =>
      obtain ⟨s, hs⟩ := h l ⟨hl, hlr.le.trans hr⟩
      refine hsmall s l r hl hr hlr hl' hr' (fun x hx ↦ hs ?_)
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
      rw [pow_zero, mul_one] at hlen
      exact (sub_le_sub hx.2 (le_refl l)).trans_lt hlen
    | succ n ih =>
      obtain ⟨t, ht, ht'⟩ := exists_rat_btwn (show (2 * l + r) / 3 < (l + 2 * r) / 3 by linarith)
      have hlt : l < (t : ℝ) := by linarith
      have htr : (t : ℝ) < r := by linarith
      rw [pow_succ', ← mul_assoc] at hlen
      have hn : 0 ≤ (2 / 3 : ℝ) ^ n := pow_nonneg (by norm_num) _
      refine glue l r hl hr hl' hr' t hlt htr
        (ih _ _ hl (htr.le.trans hr) hlt hl' (.inr ⟨t, rfl⟩) ?_)
        (ih _ _ (hl.trans hlt.le) hr htr (.inr ⟨t, rfl⟩) hr' ?_)
      · exact (mul_le_mul_of_nonneg_right (by linarith) hn).trans_lt hlen
      · exact (mul_le_mul_of_nonneg_right (by linarith) hn).trans_lt hlen
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hδ (sub_pos.mpr hab))
    (by norm_num : (2 / 3 : ℝ) < 1)
  exact part n _ _ le_rfl le_rfl hab (.inl rfl) (.inl rfl)
    (by rw [mul_comm]; exact (lt_div_iff₀ (sub_pos.mpr hab)).mp hn)

end ScottishThirty.Patching
