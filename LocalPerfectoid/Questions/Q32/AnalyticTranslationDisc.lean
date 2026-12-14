module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationSplit
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.Huber.Normed

/-!
# Sheafiness of Tate algebras over characteristic-p perfectoid algebras

The split Frobenius on constants extends to the closed unit polydisc.
On a power series, keep the coefficients in multidegrees divisible by
p, apply the original splitting and divide their multidegrees by p.
The Gauss norm makes the new splitting continuous. This proves stable
uniformity, hence sheafiness, with no noetherian hypothesis on the base.
-/

@[expose] public section

noncomputable section

namespace LocalPerfectoid.ScottishBook

open Filter Topology TauCeti.Huber TauCeti.Perfectoid MvPowerSeries

local notation:max "Disc" σ:max A:max =>
  IsRestricted.subring (R := A) (fun _ : σ => 1)

variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedCommRing A] [IsUltrametricDist A]
    (σ : Type*)

namespace Cartier
variable (F : Cartier p A)

/-- Coefficientwise Cartier operator in multidegrees divisible by p. -/
def discOp : Disc σ A →+ Disc σ A where
  toFun f := ⟨(fun n => F.op (coeff (p • n) (f : MvPowerSeries σ A)) : MvPowerSeries σ A), by
    have h : Tendsto (fun t : σ →₀ ℕ => coeff t (f : MvPowerSeries σ A)) cofinite (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr (by
        have hh : MvPowerSeries.IsRestricted (fun _ : σ => 1) f.val := f.property
        simpa [MvPowerSeries.IsRestricted] using hh)
    have h' := h.comp (nsmul_right_injective (M := σ →₀ ℕ) (Fact.out : p.Prime).ne_zero).tendsto_cofinite
    have hF : Tendsto F.op (𝓝 0) (𝓝 0) := by simpa using F.cont.tendsto 0
    change MvPowerSeries.IsRestricted (fun _ : σ => 1) _
    simpa [MvPowerSeries.IsRestricted, coeff_apply] using! tendsto_zero_iff_norm_tendsto_zero.mp (hF.comp h')⟩
  map_zero' := Subtype.ext (MvPowerSeries.ext fun n => by
    change F.op (coeff (p • n) (0 : MvPowerSeries σ A)) = coeff n 0
    simp)
  map_add' f g := Subtype.ext (MvPowerSeries.ext fun n => by
    change F.op (coeff (p • n) (f.val + g.val)) =
      F.op (coeff (p • n) f.val) + F.op (coeff (p • n) g.val)
    rw [map_add, map_add])

theorem coeff_discOp (f : Disc σ A) (n : σ →₀ ℕ) :
    coeff n (F.discOp σ f : MvPowerSeries σ A) = F.op (coeff (p • n) (f : MvPowerSeries σ A)) :=
  rfl

theorem continuous_discOp : Continuous (F.discOp σ) := by
  apply continuous_of_continuousAt_zero
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨δ,hδ,hh⟩ := Metric.continuousAt_iff.mp (F.cont.continuousAt (x := 0)) ε hε
  refine ⟨δ,hδ,fun {f} hf => ?_⟩
  rw [dist_zero_right] at hf
  rw [map_zero, dist_zero_right]
  obtain ⟨n,hn⟩ := exists_norm_coeff_eq_norm (F.discOp σ f)
  rw [← hn, coeff_discOp]
  have ht := (norm_coeff_le_norm f (p • n)).trans_lt hf
  rw [← dist_zero_right] at ht
  simpa using hh ht

theorem discOp_one : F.discOp σ 1 = 1 := by
  classical
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro n
  rw [coeff_discOp, OneMemClass.coe_one, coeff_one, coeff_one]
  have he : p • n = 0 ↔ n = 0 := by
    constructor
    · exact fun h => nsmul_right_injective (Fact.out : p.Prime).ne_zero (h.trans (smul_zero p).symm)
    · rintro rfl; simp
  simp only [he]
  split <;> simp [F.one]

private theorem le_smul (i j : σ →₀ ℕ) : p • i ≤ p • j ↔ i ≤ j := by
  change (∀ k, (p • i) k ≤ (p • j) k) ↔ ∀ k, i k ≤ j k
  simp only [Finsupp.smul_apply, smul_eq_mul, Nat.mul_le_mul_left_iff (Fact.out : p.Prime).pos]

private theorem smul_sub_of_le {i j : σ →₀ ℕ} (h : i ≤ j) :
    p • j - p • i = p • (j - i) := by
  apply add_right_cancel (b := p • i)
  rw [tsub_add_cancel_of_le ((le_smul (p := p) σ i j).mpr h), ← smul_add, tsub_add_cancel_of_le h]

def mono (i : σ →₀ ℕ) (a : A) : Disc σ A := ⟨monomial i a, isRestricted_monomial _ _ _⟩

theorem discOp_monomial (i : σ →₀ ℕ) (a : A) (g : Disc σ A) :
    F.discOp σ (mono σ i a ^ p * g) = mono σ i a * F.discOp σ g := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro n
  rw [coeff_discOp, Subring.coe_mul, Subring.coe_mul, Subring.coe_pow]
  change F.op (coeff (p • n) (monomial i a ^ p * g.val)) =
    coeff n (monomial i a * (F.discOp σ g).val)
  simp only [monomial_pow, coeff_monomial_mul, coeff_monomial_mul, le_smul]
  split
  · rename_i h
    rw [smul_sub_of_le σ h, F.linear, coeff_discOp]
  · exact map_zero _

theorem discOp_linear [CharP A p] (f g : Disc σ A) :
    F.discOp σ (f ^ p * g) = f * F.discOp σ g := by
  have hi : Function.Injective (algebraMap A (Disc σ A)) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    simpa only [norm_algebraMap_isRestrictedSubring, norm_zero, norm_eq_zero] using congrArg norm ha
  have : CharP (Disc σ A) p :=
    ((algebraMap A (Disc σ A)).charP_iff hi p).mp inferInstance
  have hd := dense_setOfPred_coe_eq_sum_monomial (c := fun _ : σ => (1:ℝ))
    (R := A) dense_univ
  have hc : IsClosed {x : Disc σ A | F.discOp σ (x ^ p * g) = x * F.discOp σ g} :=
    isClosed_eq ((F.continuous_discOp σ).comp ((continuous_id.pow p).mul continuous_const))
      (continuous_id.mul continuous_const)
  refine closure_minimal ?_ hc (hd f)
  rintro x ⟨I,b,_,hx⟩
  have he : x = ∑ i ∈ I, mono σ i (b i) :=
    Subtype.ext (by rw [hx, AddSubmonoidClass.coe_finsetSum]; rfl)
  change F.discOp σ (x ^ p * g) = x * F.discOp σ g
  rw [he, sum_pow_char, Finset.sum_mul, map_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl (fun i _ => F.discOp_monomial σ i (b i) g)

def disc [CharP A p] : Cartier p (Disc σ A) where
  op := F.discOp σ
  cont := F.continuous_discOp σ
  one := F.discOp_one σ
  linear := F.discOp_linear σ

end Cartier

variable [IsTateRing A]

theorem disc_isTateRing : IsTateRing (Disc σ A) := by
  obtain ⟨π,hπ⟩ := IsTateRing.exists_isPseudoUniformizer (A := A)
  have ht : Tendsto (π ^ · : ℕ → A) atTop (𝓝 0) := hπ.isTopologicallyNilpotent
  obtain ⟨m, hm⟩ := (ht.eventually (Metric.ball_mem_nhds 0 one_pos)).exists
  apply IsTateRing.of_isUnit_norm_lt_one ((hπ.isUnit.pow m).map (algebraMap A (Disc σ A)))
  rw [norm_algebraMap_isRestrictedSubring]
  exact mem_ball_zero_iff.mp hm

theorem problem32_disc (p : ℕ) [Fact p.Prime] [CharP A p] [CompleteSpace A]
    [IsPerfectoidTateRing p A] :
    letI := disc_isTateRing (A := A) σ
    IsStablyUniform (Disc σ A) ∧ IsSheafyRing (Disc σ A) := by
  let _ := disc_isTateRing (A := A) σ
  have : PerfectRing A p := IsPerfectoidTateRing.perfectRing
  let F : Cartier p A := {
    op := (frobeniusEquiv A p).symm.toRingHom.toAddMonoidHom
    cont := (frobeniusEquiv A p).toEquiv.continuous_symm_iff.mpr (isOpenMap_frobenius p)
    one := map_one (frobeniusEquiv A p).symm
    linear x y := by
      change (frobeniusEquiv A p).symm (frobeniusEquiv A p x * y) =
        x * (frobeniusEquiv A p).symm y
      rw [map_mul, RingEquiv.symm_apply_apply] }
  have : IsStablyUniform (Disc σ A) := (F.disc σ).stablyUniform
  exact ⟨this,isSheafyRing_of_isStablyUniform⟩

end LocalPerfectoid.ScottishBook
