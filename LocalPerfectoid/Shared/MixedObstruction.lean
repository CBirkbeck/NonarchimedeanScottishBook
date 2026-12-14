module

public import LocalPerfectoid.Shared.MixedRoots
public import LocalPerfectoid.Shared.SparseAmbient
public import LocalPerfectoid.Shared.SparseElements
public import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The mixed characteristic obstruction in the sparse ring

We test the actual completed sparse ring using Tau Ceti's perfectoidness
predicate. A p-th root modulo p would be within distance strictly less
than one of the ambient monomial root, by the binomial estimate. The
Gauss coefficient and evaluation bounds exclude this on the whole closure.
-/

@[expose] public section

namespace LocalPerfectoid.Sparse

open TauCeti.Huber TauCeti.Perfectoid

namespace Coords
variable {p : ℕ} [Fact p.Prime] {F : Type*}
    [NontriviallyNormedField F] [IsUltrametricDist F] (A : Coords F p)

/-- The finite coefficient obstruction persists for all integral elements
of the completed ring, including in mixed characteristic. -/
theorem no_approx_root (hp : ‖(p:F)‖ < 1) (hG : A.Gauss)
    (hZ : ‖A.Z.val (p:ℚ)⁻¹‖ = 1) {x : F} (hx : x ∈ A.ring) (hx' : ‖x‖ ≤ 1) :
    1 ≤ ‖A.Z.val 1 - x ^ p‖ := by
  by_contra! h
  let z := A.Z.val (p:ℚ)⁻¹
  have hb : ‖(z - x)^p - (A.Z.val 1 - x^p)‖ ≤ ‖(p:F)‖ := by
    simpa only [pow_zero, Nat.zero_add, pow_one, A.Z.root_pow] using
      Mixed.binomial_estimate (Fact.out : p.Prime) hZ.le hx' 0
  have hh : ‖z - x‖ ^ p < 1 := by
    rw [← norm_pow]
    have hsum := IsUltrametricDist.norm_add_le_max
      ((z - x)^p - (A.Z.val 1 - x^p)) (A.Z.val 1 - x^p)
    rw [sub_add_cancel] at hsum
    exact hsum.trans_lt (max_lt (hb.trans_lt hp) h)
  have hd : dist z x < 1 := by
    rw [dist_eq_norm]
    exact lt_of_not_ge fun h' => hh.not_ge (one_le_pow₀ h')
  change x ∈ closure (A.polynomials : Set F) at hx
  obtain ⟨y,hy,hy'⟩ := Metric.mem_closure_iff.mp hx 1 zero_lt_one
  exact (A.distance_ge_one hG hy).not_gt
    ((IsUltrametricDist.dist_triangle_max z x y).trans_lt (max_lt hd hy'))

/-- Nonperfectoidness of the actual uniform sparse ring, without assuming that
the ambient field has characteristic p. -/
theorem mixed_not_perfectoid [CompleteSpace F] (h : A.hasParameter) (hp : ‖(p:F)‖ < 1)
    (hG : A.Gauss) (hZ : ‖A.Z.val (p:ℚ)⁻¹‖ = 1) :
    letI := A.tate h
    letI := A.complete
    ¬ IsPerfectoidTateRing p A.ring := by
  let _ := A.tate h
  let _ := A.complete
  intro hperf
  obtain ⟨v,hv,hvn,hv'⟩ := h
  have hu : IsPseudoUniformizer v := isPseudoUniformizer_iff_norm_lt_one.mpr ⟨hvn,hv'⟩
  let B := powerBoundedSubring A.ring
  let e : B →+* F := A.ring.subtype.comp B.subtype
  have hb (a : B) : ‖e a‖ ≤ 1 :=
    isPowerBounded_iff_norm_le_one.mp <| (A.ring.isPowerBounded_coe_iff hu
      (A.scalar_mem hv)).mpr (mem_powerBoundedSubring.mp a.property)
  have hzn : ‖A.Z.val 1‖ = 1 := by rw [← A.Z.root_pow, norm_pow, hZ, one_pow]
  let z : A.ring := ⟨A.Z.val 1,A.z_mem⟩
  have hz : z ∈ B := mem_powerBoundedSubring.mpr (IsPowerBounded.of_norm_le_one hzn.le)
  obtain ⟨y,d,he⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow
    (p := p) (⟨z,hz⟩ : B)
  have he' := congrArg e he
  rw [map_sub, map_pow, map_mul, map_natCast] at he'
  change A.Z.val 1 - e y ^ p = (p : F) * e d at he'
  apply (A.no_approx_root hp hG hZ (x := e y) y.val.property (hb y)).not_gt
  rw [he', norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (hb d)).trans_lt hp

end Coords

open Filter Topology AddMonoidAlgebra

variable {p : ℕ} [Fact p.Prime] {K L F : Type} [NontriviallyNormedField K]
  [NontriviallyNormedField L] [NontriviallyNormedField F]

private theorem tower_iterate (π : Powers K p) (k n : ℕ) :
    π.val ((p:ℚ) ^ (k+n))⁻¹ ^ (p^n) = π.val ((p:ℚ) ^ k)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.add_succ, pow_succ' p n, pow_mul, π.root_step, ih]

namespace GaussMap
variable (g : GaussMap K ℚ L) (h : GaussMap L (ℚ × ℚ × ℚ) F)

/-- At every p-power denominator the finite binomial approximants converge
to the prescribed power. -/
def Corrected (π : Powers K p) (q : Powers L p) : Prop :=
  ∀ k : ℕ, Tendsto (fun n : ℕ =>
    (g.C (π.val ((p:ℚ) ^ (k+n))⁻¹) - g.X ((p:ℚ) ^ (k+n))⁻¹) ^ (p^n))
    atTop (𝓝 (q.val ((p:ℚ)^k)⁻¹))

/-- Mixed-characteristic replacement for the exact difference of roots. -/
theorem exists_Q_mixed [IsUltrametricDist L] [CompleteSpace L] (π : Powers K p)
    (hp : ‖(p : K)‖ < ‖π.val 1‖) (hs : ‖π.val 1‖ < 1) :
    ∃ q : Powers L p, ‖q.val 1‖ = 1 ∧
      ‖g.X 1 + q.val 1 - g.C (π.val 1)‖ ≤ ‖(p : K)‖ ∧ g.Corrected π q := by
  let x := fun k : ℕ => g.C (π.val ((p:ℚ) ^ k)⁻¹)
  let y := fun k : ℕ => g.X ((p:ℚ) ^ k)⁻¹
  have hx (k : ℕ) : ‖x k‖ ≤ 1 := by
    rw [show x k = g.C _ from rfl, g.norm_C]
    exact π.norm_le_one hs.le (InGrid.inv_pow p k)
      (inv_nonneg.mpr (pow_nonneg (Nat.cast_nonneg _) _))
  have hy (k : ℕ) : ‖y k‖ ≤ 1 := (g.norm_X _).le
  have hxp (k : ℕ) : x (k+1) ^ p = x k := by
    simp only [x, ← map_pow, π.root_step]
  have hyp (k : ℕ) : y (k+1) ^ p = y k := (g.powersP p).root_step _
  have hp' : ‖(p : L)‖ = ‖(p : K)‖ := by rw [← map_natCast g.C, g.norm_C]
  obtain ⟨z, hz, hzp, -, -, he⟩ := Mixed.corrected_difference
    (Fact.out : p.Prime) (hp'.trans_lt (hp.trans hs)) hx hy hxp hyp
  have hclose : ‖g.X 1 + z 0 - g.C (π.val 1)‖ ≤ ‖(p : K)‖ := by
    rw [show g.X 1 + z 0 - g.C (π.val 1) = z 0 - (g.C (π.val 1) - g.X 1) by
      rw [sub_sub_eq_add_sub, add_comm (z 0)]]
    simpa only [x, y, pow_zero, inv_one, hp'] using he 0
  have hnorm : ‖z 0‖ = 1 := by
    have hsum : ‖g.X 1 + z 0‖ < 1 := by
      have hd := IsUltrametricDist.norm_add_le_max (g.X 1 + z 0 - g.C (π.val 1))
        (g.C (π.val 1))
      rw [sub_add_cancel, g.norm_C] at hd
      exact hd.trans_lt (max_lt (hclose.trans_lt (hp.trans hs)) hs)
    exact (IsUltrametricDist.norm_eq_of_add_norm_lt_max
      (hsum.trans_le ((g.norm_X 1).symm.le.trans (le_max_left _ _)))).symm.trans (g.norm_X _)
  have hn := norm_pos_iff.mp (show 0 < ‖z 0‖ by rw [hnorm]; exact zero_lt_one)
  refine ⟨Powers.ofRoots p z hn hzp, ?_, ?_, ?_⟩
  · rwa [Powers.ofRoots_one]
  · rwa [Powers.ofRoots_one]
  · intro k
    rw [Powers.ofRoots_root]
    exact hz k

/-- Each term admits finite binomial approximations with the correct constant
coefficient, independent of the approximation depth. -/
private theorem approx_term (π : Powers K p) (q : Powers L p) (hq : g.Corrected π q)
    (t : Term F) (ht : (g.coords h q).grid t ∧ 0 ≤ t.m ∧ 0 ≤ t.n) :
    ∃ f : ℕ → AddMonoidAlgebra K ℚ,
      Tendsto (fun n => (g.extend h).emb (f n)) atTop (𝓝 ((g.coords h q).coeff t)) ∧
      ∀ n, (g.extend h).C ((f n).coeff 0) =
        Coords.atZero (π.mapTo (h.C.comp g.C)) t := by
  obtain ⟨hg, hm, hn⟩ := ht
  obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp hg.1
  change h.C (g.C c) = t.c at hc
  obtain ⟨k,a,hk⟩ := hg.2.2.1.degree hn
  have hp : 0 < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn' : t.n = (a : ℚ) / (p : ℚ)^k := by
    rw [eq_div_iff (pow_pos hp _).ne', ← Nat.cast_pow]
    exact hk
  choose f hf hf' using (fun n : ℕ =>
    g.expand c (π.val ((p : ℚ)^(k+n))⁻¹) hm (inv_pos.mpr (pow_pos hp (k+n))) (p^n * a))
  refine ⟨f, ?_, ?_⟩
  · have hC : Isometry h.C := .of_dist_eq fun a b => by
      rw [dist_eq_norm, ← map_sub, h.norm_C, dist_eq_norm]
    have hlim := (hC.continuous.tendsto _).comp (((hq k).pow a).const_mul (g.C c * g.X t.m))
    change Tendsto (fun n => h.C (g.emb (f n))) atTop
      (𝓝 (t.c * h.C (g.X t.m) * h.C (q.val t.n)))
    simp only [hf, pow_mul, hn', q.val_div_pow]
    simpa only [Function.comp_def, map_mul, hc] using hlim
  · intro n
    change h.C (g.C ((f n).coeff 0)) =
      if t.m = 0 then t.c * h.C (g.C (π.val t.n)) else 0
    rw [hf', pow_mul, tower_iterate, hn', π.val_div_pow]
    split <;> simp only [map_zero, map_mul, hc]

/-- Evaluation at P = 0 remains contractive for the corrected tower. -/
theorem evaluation_mixed (π : Powers K p) (q : Powers L p) (hq : g.Corrected π q)
    (l : List (Term F))
    (hl : ∀ t ∈ l, (g.coords h q).grid t ∧ 0 ≤ t.m ∧ 0 ≤ t.n) :
    ‖(l.map (Coords.atZero (π.mapTo (h.C.comp g.C)))).sum‖ ≤
      ‖(l.map (g.coords h q).coeff).sum‖ := by
  let x := Coords.atZero (π.mapTo (h.C.comp g.C))
  let y := (g.coords h q).coeff
  let e := g.extend h
  have hl' : ∃ f : ℕ → AddMonoidAlgebra K ℚ,
      Tendsto (fun n => e.emb (f n)) atTop (𝓝 ((l.map y).sum)) ∧
      ∀ n, e.C ((f n).coeff 0) = (l.map x).sum := by
    induction l with
    | nil =>
      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp
      · simp
    | cons t l ih =>
      obtain ⟨f,hf,hf'⟩ := g.approx_term h π q hq t (hl t (by simp))
      obtain ⟨u,hu,hu'⟩ := ih fun t ht => hl t (List.mem_cons_of_mem _ ht)
      refine ⟨fun n => f n + u n, ?_, ?_⟩
      · simp only [map_add, List.map_cons, List.sum_cons]
        exact hf.add hu
      · intro n
        rw [coeff_add, Finsupp.add_apply, map_add, List.map_cons, List.sum_cons, hu', hf']
  obtain ⟨f,hf,hf'⟩ := hl'
  apply ge_of_tendsto' hf.norm
  intro n
  change ‖(l.map x).sum‖ ≤ ‖e.emb (f n)‖
  rw [← hf' n, e.norm_C]
  exact e.coeff_le _ _

end GaussMap

/-- The characteristic-zero data replacing the equal-characteristic identity
P + Q = w² by a controlled error. -/
structure Coords.MixedModel (A : Coords F p) where
  w : F
  mem : w ∈ A.K
  ne : w ≠ 0
  small : ‖w‖ < 1
  large : ‖(p : F)‖ < ‖w‖ ^ 2
  fourth : w ^ 4 = (p : F)
  pq : ‖A.P.val 1 + A.Q.val 1 - w ^ 2‖ ≤ ‖(p : F)‖
  norms : A.UnitNorms
  roots : ∀ x ∈ A.K, ∃ y ∈ A.K, y ^ p = x
  gauss : A.Gauss

namespace GaussMap
variable (g : GaussMap K ℚ L) (h : GaussMap L (ℚ × ℚ × ℚ) F)

include g h in
/-- Construct all five coordinates using the actual two Gauss embeddings. -/
theorem mixed_model_corrected [CharZero K] [IsAlgClosed K] [IsUltrametricDist L] [CompleteSpace L]
    (hp : ‖(p:K)‖ < 1) :
    ∃ (π : Powers K p) (q : Powers L p), g.Corrected π q ∧ Nonempty (g.coords h q).MixedModel := by
  obtain ⟨w,hw⟩ := IsAlgClosed.exists_pow_nat_eq (p:K) (n := 4) (by decide)
  have hw0 : w ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide : 4 ≠ 0)] at hw
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hw.symm
  have hw' : ‖w‖ < 1 :=
    lt_of_pow_lt_pow_left₀ 4 zero_le_one (by rw [← norm_pow, hw, one_pow]; exact hp)
  have hs : ‖w ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hw' (by decide)
  have hl : ‖(p : K)‖ < ‖w ^ 2‖ := by
    have hz := norm_pos_iff.mpr (pow_ne_zero 2 hw0)
    rw [← hw, show (4:ℕ) = 2*2 from rfl, pow_mul, norm_pow (w^2), sq]
    exact (mul_lt_mul_of_pos_left hs hz).trans_eq (mul_one _)
  choose f hf using (fun a : K => IsAlgClosed.exists_pow_nat_eq a (Fact.out : p.Prime).pos)
  let r := fun n : ℕ => (f^[n]) (w ^ 2)
  have hr (n : ℕ) : r (n+1) ^ p = r n := by rw [show r (n+1) = f (r n) from
    Function.iterate_succ_apply' _ _ _, hf]
  let π := Powers.ofRoots p r (pow_ne_zero 2 hw0) hr
  have hπ : π.val 1 = w ^ 2 := Powers.ofRoots_one _ _ _ _
  obtain ⟨q,hn,hsum,hq⟩ := g.exists_Q_mixed π (hπ.symm ▸ hl) (hπ.symm ▸ hs)
  have hpn : ‖(p : F)‖ = ‖(p : K)‖ := by
    rw [← map_natCast h.C, ← map_natCast g.C, h.norm_C, g.norm_C]
  refine ⟨π,q,hq, ⟨{
    w := h.C (g.C w)
    mem := RingHom.mem_fieldRange.mpr ⟨w, rfl⟩
    ne := (map_ne_zero_iff _ (h.C.comp g.C).injective).mpr hw0
    small := by simpa only [h.norm_C, g.norm_C] using hw'
    large := by rw [hpn, h.norm_C, g.norm_C, ← norm_pow]; exact hl
    fourth := by rw [← map_pow, ← map_pow, hw, map_natCast, map_natCast]
    pq := ?_
    norms := ?_
    roots := ?_
    gauss := ⟨g.projection h q, π.mapTo (h.C.comp g.C), g.evaluation_mixed h π q hq⟩
  }⟩⟩
  · change ‖h.C (g.X 1) + h.C (q.val 1) - h.C (g.C w) ^ 2‖ ≤ _
    rw [← map_pow, ← map_add, ← map_sub, h.norm_C, ← map_pow, ← hπ, hpn]
    exact hsum
  · refine ⟨fun a _ => ?_, fun a ha => ?_, fun a _ => h.norm_X _, fun a _ => h.norm_X _,
      fun a _ => h.norm_X _⟩
    · change ‖h.C (g.X a)‖ = 1
      rw [h.norm_C, g.norm_X]
    · change ‖h.C (q.val a)‖ = 1
      rw [h.norm_C, q.norm_eq_one hn ha]
  · intro x hx
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.mp hx
    exact ⟨(h.C.comp g.C) (f c), RingHom.mem_fieldRange.mpr ⟨_, rfl⟩, by rw [← map_pow, hf]⟩

include g h in
/-- Construct all five coordinates using the actual two Gauss embeddings. -/
theorem mixed_model [CharZero K] [IsAlgClosed K] [IsUltrametricDist L] [CompleteSpace L]
    (hp : ‖(p:K)‖ < 1) :
    ∃ A : Coords F p, Nonempty A.MixedModel := by
  obtain ⟨_,q,_,hM⟩ := g.mixed_model_corrected h hp
  exact ⟨g.coords h q,hM⟩

end GaussMap

/-- This construction works over every algebraically closed nonarchimedean
field of characteristic zero with p of norm strictly less than one. -/
theorem exists_mixed_model (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] [IsAlgClosed K]
    (hp : ‖(p : K)‖ < 1) :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F) (_ : CharZero F) (A : Coords F p), Nonempty A.MixedModel := by
  obtain ⟨L, nL, uL, cL, ⟨g⟩⟩ := GaussMap.exists_complete K ℚ
  obtain ⟨F, nF, uF, cF, ⟨h⟩⟩ := GaussMap.exists_complete L (ℚ × ℚ × ℚ)
  have : CharZero F := charZero_of_injective_ringHom (h.C.comp g.C).injective
  exact ⟨F, nF, uF, cF, this, g.mixed_model h hp⟩

namespace Coords.MixedModel
variable {A : Coords F p} (M : A.MixedModel)
include M

omit [Fact p.Prime] in
theorem param : A.hasParameter := ⟨M.w,M.mem,M.ne,M.small⟩

omit [Fact p.Prime] in
theorem small_prime : ‖(p:F)‖ < 1 :=
  M.large.trans (pow_lt_one₀ (norm_nonneg _) M.small (by decide))

theorem not_perfectoid [IsUltrametricDist F] [CompleteSpace F] :
    letI := A.tate M.param
    letI := A.complete
    ¬ IsPerfectoidTateRing p A.ring :=
  A.mixed_not_perfectoid M.param M.small_prime M.gauss (M.norms.Z _ (inv_degree p).inGrid)

end Coords.MixedModel

end LocalPerfectoid.Sparse
