module

public import LocalPerfectoid.Questions.Q32.AnalyticTranslationField

/-!
# Problem 32 for hypersurfaces, including semistable charts

For an equation Xᵐ + g where one coordinate occurs exactly once in Xᵐ
and is absent from g, take m squarefree and apply the coefficient splitting
to Xᵐ(Xᵐ + g)^(p-1) times the input, then divide the result by Xᵐ.
It takes 1 to 1 and preserves the principal ideal. This includes annuli
XY = a and the higher dimensional charts ∏ Xᵢ = g(Y), for arbitrary
restricted power series g in the remaining variables.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook
open MvPowerSeries TauCeti.Huber TauCeti.Perfectoid
local notation:max "Disc" σ:max A:max =>
  MvPowerSeries.IsRestricted.subring (R := A) (fun _ : σ => 1)

namespace Cartier
variable {p : ℕ} [Fact p.Prime]

/-- Twist the splitting by a trace-one multiple of the equation to
the power p−1. The resulting splitting descends to the hypersurface. -/
def hypersurface {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (F : R →+ R) (hc : Continuous F) (hFl : ∀ a b, F (a ^ p * b) = a * F b)
    (x f : R) (h : F (x * f ^ (p-1)) = 1) :
    Cartier p (R ⧸ Ideal.span {f}) := by
  let G : Cartier p R := {
    op := F.comp (AddMonoidHom.mulLeft (x * f ^ (p-1)))
    cont := hc.comp (continuous_const.mul continuous_id)
    one := by simpa using h
    linear a b := by
      change F (x * f ^ (p-1) * (a ^ p * b)) = a * F (x * f ^ (p-1) * b)
      rw [← hFl]
      congr 1
      ac_rfl }
  apply G.quotient
  intro y hy
  obtain ⟨z,rfl⟩ := Ideal.mem_span_singleton.mp hy
  refine Ideal.mem_span_singleton.mpr ⟨F (x*z), ?_⟩
  change F (x * f ^ (p-1) * (f*z)) = f * F (x*z)
  have he : f ^ (p-1) * f = f ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  rw [← hFl, ← he]
  congr 1
  ac_rfl

variable {A : Type*} [NormedCommRing A] [IsUltrametricDist A] {σ : Type*}

/-- All nonzero terms have the same degree in a given variable. -/
def axisDegree (i : σ) (k : ℕ) (f : Disc σ A) : Prop :=
  ∀ n, coeff n f.val ≠ 0 → n i = k

theorem axisDegree.mul {i : σ} {k l : ℕ} {f g : Disc σ A}
    (hf : axisDegree i k f) (hg : axisDegree i l g) : axisDegree i (k+l) (f*g) := by
  classical
  intro n hn
  rw [Subring.coe_mul, coeff_mul] at hn
  obtain ⟨⟨a,b⟩,hab,hn⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  rw [← Finset.mem_antidiagonal.mp hab, Finsupp.add_apply]
  exact congrArg₂ (· + ·) (hf a (left_ne_zero_of_mul hn)) (hg b (right_ne_zero_of_mul hn))

theorem axisDegree.pow {i : σ} {k : ℕ} {f : Disc σ A}
    (hf : axisDegree i k f) (l : ℕ) : axisDegree i (l*k) (f^l) := by
  classical
  induction l with
  | zero =>
    intro n hn
    rw [pow_zero, OneMemClass.coe_one, coeff_one] at hn
    by_cases e : n = 0
    · simp [e]
    · simp [e] at hn
  | succ l ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul hf

variable (F : Cartier p A)
theorem discOp_eq_zero {i : σ} {k : ℕ} {f : Disc σ A}
    (hf : axisDegree i k f) (hk : ¬p ∣ k) : F.discOp σ f = 0 := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro n
  have hz : coeff (p • n) f.val = 0 := by
    by_contra h
    apply hk
    exact ⟨n i, by rw [← hf _ h, Finsupp.smul_apply, smul_eq_mul]⟩
  rw [coeff_discOp, hz, map_zero, ZeroMemClass.coe_zero, map_zero]

theorem discOp_trace [CharP A p] (i : σ) (m : σ →₀ ℕ) (hm : m i = 1)
    (g : Disc σ A) (hg : axisDegree i 0 g) :
    F.discOp σ (mono σ m 1 * (mono σ m 1 + g) ^ (p-1)) = mono σ m 1 := by
  classical
  let x := mono σ m (1:A)
  have hx : axisDegree i 1 x := by
    intro n hn
    change coeff n (monomial m (1:A)) ≠ 0 at hn
    rw [coeff_monomial] at hn
    by_cases e : n = m
    · rwa [e]
    · simp [e] at hn
  change F.discOp σ (x * (x+g) ^ (p-1)) = x
  rw [add_pow, Finset.mul_sum, map_sum, Finset.sum_eq_single (p-1)]
  · rw [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
      ← pow_succ', Nat.sub_add_cancel (Fact.out : p.Prime).pos]
    exact (F.disc σ).retract x
  · intro k hk he
    have hlt : k < p-1 := by rw [Finset.mem_range] at hk; omega
    rw [← mul_assoc, ← nsmul_eq_mul', map_nsmul]
    have hw := hx.mul ((hx.pow k).mul (hg.pow (p-1-k)))
    rw [F.discOp_eq_zero hw (Nat.not_dvd_of_pos_of_lt (by simp) (by simp; omega)), smul_zero]
  · simp

def dropAxis (m : σ →₀ ℕ) : Disc σ A →+ Disc σ A where
  toFun := shift m
  map_zero' := Subtype.ext (MvPowerSeries.ext fun n => by
    rw [shift_coeff, ZeroMemClass.coe_zero, map_zero, map_zero])
  map_add' f g := Subtype.ext (MvPowerSeries.ext fun n => by
    rw [shift_coeff, Subring.coe_add, Subring.coe_add, map_add, map_add, shift_coeff, shift_coeff])

theorem continuous_dropAxis (m : σ →₀ ℕ) :
    Continuous (dropAxis (A := A) m) := by
  apply continuous_of_continuousAt_zero
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε,hε,fun {f} hf => ?_⟩
  rw [dist_zero_right] at hf
  rw [map_zero, dist_zero_right]
  obtain ⟨n,hn⟩ := exists_norm_coeff_eq_norm (shift m f)
  change ‖shift m f‖ < ε
  rw [← hn, shift_coeff]
  exact (norm_coeff_le_norm f _).trans_lt hf

theorem mono_cancel (m : σ →₀ ℕ) {x y : Disc σ A}
    (h : mono σ m 1 * x = mono σ m 1 * y) : x = y := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro n
  have e := congrArg (fun z : Disc σ A => coeff (m+n) z.val) h
  change coeff (m+n) (monomial m 1 * x.val) = coeff (m+n) (monomial m 1 * y.val) at e
  simpa only [coeff_add_monomial_mul, one_mul] using e

/-- A splitting for Xᵐ + g with m squarefree, where g may depend
arbitrarily on all the variables except i, and m i = 1. -/
def semistable [CharP A p] (i : σ) (m : σ →₀ ℕ) (hm : m i = 1)
    (hs : ∀ j, m j ≤ 1) (g : Disc σ A) (hg : axisDegree i 0 g) :
    Cartier p (Disc σ A ⧸ Ideal.span {mono σ m 1 + g}) := by
  let B := (F.discOp σ).comp (dropAxis ((p-1) • m))
  let x := mono σ m (1:A)
  have he (y : Disc σ A) : F.discOp σ (x*y) = x * B y := F.discOp_squarefree m hs y
  refine hypersurface B ((F.continuous_discOp σ).comp (continuous_dropAxis _)) ?_ 1 _ ?_
  · intro a b
    apply mono_cancel m
    change x * B _ = x * (a * B b)
    rw [← he, ← mul_assoc, mul_comm x, mul_assoc, F.discOp_linear, he]
    ac_rfl
  · rw [one_mul]
    apply mono_cancel m
    change x * B _ = x * 1
    rw [mul_one, ← he]
    exact F.discOp_trace i m hm g hg

end Cartier

open Cartier

variable (K : Type*) [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  (A : Type*) [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A]
  [IsTateRing A] [NormedAlgebra K A]

/-- Problem 32 for a family of hypersurfaces including semistable charts. -/
theorem problem32_semistable
  (p : ℕ) [Fact p.Prime] [CharP K p] [IsPerfectoidTateRing p K]
    [CharP A p] [IsPerfectoidTateRing p A]
    {n : ℕ} (i : Fin n) (m : Fin n →₀ ℕ) (hm : m i = 1)
    (hs : ∀ j, m j ≤ 1) (g : Disc (Fin n) K)
    (hg : ∀ d, coeff d g.val ≠ 0 → d i = 0) :
    letI := IsAdicHom.of_isTateRing (continuous_algebraMap K A)
    letI := quotientAdic K (Ideal.span {mono (Fin n) m 1 + g})
    IsSheafyRing (CompletedTensor K A (Disc (Fin n) K ⧸ Ideal.span {mono (Fin n) m 1 + g})) := by
  let _ := IsAdicHom.of_isTateRing (continuous_algebraMap K A)
  let _ := quotientAdic K (Ideal.span {mono (Fin n) m 1 + g})
  have : PerfectRing K p := IsPerfectoidTateRing.perfectRing
  have : PerfectRing A p := IsPerfectoidTateRing.perfectRing
  exact (ofPerfect A p).completedTensor_sheafy K ((ofPerfect K p).semistable i m hm hs g hg)

/-- Equation X₀ ⋯ Xₙ = a in the unit polydisc. -/
def chartIdeal (n : ℕ) (a : K) : Ideal (Disc (Fin (n+1)) K) :=
  Ideal.span {mono _ (Finsupp.equivFunOnFinite.symm fun _ => 1) 1 + mono _ 0 (-a)}

/-- In particular, the tensor product with a closed annulus XY = a
(the case n = 1) is sheafy for every parameter a. -/
theorem problem32_chart
  (p : ℕ) [Fact p.Prime] [CharP K p] [IsPerfectoidTateRing p K]
    [CharP A p] [IsPerfectoidTateRing p A]
    (n : ℕ) (a : K) :
    letI := IsAdicHom.of_isTateRing (continuous_algebraMap K A)
    letI := quotientAdic K (chartIdeal K n a)
    IsSheafyRing (CompletedTensor K A (Disc (Fin (n+1)) K ⧸ chartIdeal K n a)) := by
  apply problem32_semistable K A p (0 : Fin (n+1))
    (Finsupp.equivFunOnFinite.symm fun _ => 1) (by simp) (by simp) (mono _ 0 (-a))
  intro d hd
  change coeff d (monomial 0 (-a)) ≠ 0 at hd
  by_cases e : d = 0
  · simp [e]
  · rw [coeff_monomial, ite_eq_right e] at hd
    contradiction

end LocalPerfectoid.ScottishBook
