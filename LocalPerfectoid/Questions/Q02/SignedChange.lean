module

public import LocalPerfectoid.Questions.Q02.FibreProduct

/-!
# A signed change of the torus coordinates

Choose a₁ = p z/w, and take w₁ and W₁ to be the first roots of
the two torus variables. The change on W₁ is specified by a limit
of finite polynomials in the overlap, without any tilting hypotheses.
The estimates below use the same δ for all the monomials.

This file does not assert existence of the charts. It derives strict
surjectivity and nonperfectoidness from data on the charts.
-/

@[expose] public section
open Filter Topology IsUltrametricDist LocalPerfectoid.Mixed
open TauCeti.Huber TauCeti.Perfectoid

namespace ScottishBook.Question02.Carry

variable {p : ℕ} {B C D : Type*} [NormedCommRing B] [NormedCommRing C]
  [NormedCommRing D] {f : B →+* D} {g : C →+* D} {δ : ℝ}

/-- One coordinate change. The annulus coordinate restricts to the
corrected difference at **level one** times the disc coordinate. -/
structure Change (p : ℕ) (δ : ℝ) (f : B →+* D) (g : C →+* D) (z : D) where
  w : B
  W : C
  a : ℕ → D
  hw : ‖w‖ ≤ 1
  hW : ‖W‖ ≤ 1
  hwD : ‖f w‖ ≤ 1
  ha : ∀ n, ‖a n‖ ≤ 1
  hpow : ∀ n, a (n + 1) ^ p = a n
  ha₁ : ‖a 1‖ ≤ ‖(p : D)‖
  ha₂ : ‖a 2‖ ≤ δ
  scale : (f w) ^ p * a 1 = (p : D) * z
  change : Tendsto (fun n ↦ f w * approx p (fun _ ↦ 1) a 1 n) atTop (𝓝 (g W))

variable [NormOneClass D] [IsUltrametricDist D] [NormMulClass D] [CompleteSpace D]

theorem Change.bounds (hp : p.Prime) (hp3 : 3 ≤ p) (hρ : ‖(p : D)‖ ≤ δ)
    (hs : δ < 1) {z : D} (T : Change p δ f g z) :
    ‖g T.W - f T.w‖ ≤ ‖(p : D)‖ ∧
      ‖(p : D) ^ 2 * z - (f (T.w ^ p) - g (T.W ^ p))‖ ≤ ‖(p : D)‖ ^ 2 * δ := by
  obtain ⟨q, hlim, hq, -, hclose, hzero⟩ :=
    tower hp hp3 T.ha T.hpow hρ hs T.ha₂ T.ha₁
  have hW := tendsto_nhds_unique T.change ((hlim 1).const_mul (f T.w))
  constructor
  · rw [hW, ← mul_sub_one, norm_mul]
    apply (mul_le_of_le_one_left (norm_nonneg _) T.hwD).trans
    apply triangle (hclose 1)
    simpa using T.ha₁
  · rw [map_pow, map_pow, hW, mul_pow, hq 0]
    have H : (p : D) ^ 2 * z - (f T.w ^ p - f T.w ^ p * q 0) =
        f T.w ^ p * (q 0 - (1 - (p : D) * T.a 1)) := by
      rw [show (p : D) ^ 2 * z = (p : D) * ((p : D) * z) by ring, ← T.scale]
      ring
    rw [H, norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) T.hwD)).trans hzero

variable [IsUltrametricDist B] [IsUltrametricDist C] [NormOneClass B] [NormOneClass C]
  [CompleteSpace B] [CompleteSpace C] {K ι : Type*} [NontriviallyNormedField K]
  [NormedSpace K B] [NormedSpace K C] [NormedSpace K D] [SMulCommClass K D D]

/-- The splitting estimate has no hypothesis about a lift on the overlap. -/
theorem split (hp : p.Prime) (hp3 : 3 ≤ p) (hu : IsUnit (p : D))
    (hρ : ‖(p : D)‖ ≤ δ) (hs : δ < 1)
    (hf : Continuous f) (hg : Continuous g)
    (hfK : ∀ (a : K) (x : B), f (a • x) = a • f x)
    (hgK : ∀ (a : K) (x : C), g (a • x) = a • g x)
    {z : ι → D} (hz : GaussFamily K z) (T : ∀ i, Change p δ f g (z i))
    (x : D) : ∃ y, boundary f g y = x ∧ ‖y‖ ≤ (‖(p : D)‖ ^ 2)⁻¹ * ‖x‖ := by
  let := ultra_prod (B := B) (C := C)
  have hn : 0 < ‖(p : D)‖ := by
    have he := congrArg norm hu.unit.mul_inv
    rw [norm_mul, norm_one, hu.unit_spec] at he
    exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
      rw [← h, zero_mul] at he
      exact zero_ne_one he
  have hc : Continuous (boundary f g) := (hf.comp continuous_fst).sub (hg.comp continuous_snd)
  have hk (a : K) (v : B × C) : boundary f g (a • v) = a • boundary f g v := by
    change f (a • v.1) - g (a • v.2) = a • (f v.1 - g v.2)
    rw [hfK, hgK, smul_sub]
  have H := lift_of_monomials (boundary f g) hc hk (hu.pow 2).unit
    (fun a t ↦ mul_smul_comm a _ t) (hn.trans_le hρ) hs hz
  rw [IsUnit.unit_spec, norm_pow] at H
  apply H _ x
  intro i
  refine ⟨((T i).w ^ p, (T i).W ^ p), ?_, ((T i).bounds hp hp3 hρ hs).2⟩
  exact max_le ((_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (T i).hw))
    ((_root_.norm_pow_le _ _).trans (pow_le_one₀ (norm_nonneg _) (T i).hW))

/-- A coefficient at which the bound is attained on the annulus
prevents a global p-th root. All ring and topology predicates refer to the
subring of the product, and the change of coordinates is given by limits. -/
theorem signed_obstruction [Fact p.Prime] (hp3 : 3 ≤ p)
    (hub : IsUnit (p : B)) (huc : IsUnit (p : C))
    (hb : ‖(p : B)‖ < 1) (hc : ‖(p : C)‖ < 1)
    (hB : IsPowMul (norm : B → ℝ)) (hC : IsPowMul (norm : C → ℝ))
    (hρ : ‖(p : D)‖ ≤ δ) (hs : δ < 1)
    (hf : Continuous f) (hg : Continuous g)
    (hfK : ∀ (a : K) (x : B), f (a • x) = a • f x)
    (hgK : ∀ (a : K) (x : C), g (a • x) = a • g x)
    {z : ι → D} (hz : GaussFamily K z) (T : ∀ i, Change p δ f g (z i))
    (i : ι) (t : C) (ht : ‖t‖ ≤ 1) (hte : g (t ^ p) = (p : D) ^ 2 * z i)
    {F : Type*} [NormedAddCommGroup F] [IsUltrametricDist F] (P : D →+ F)
    (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (hPb : ∀ b, P (f b) = 0)
    (hPc : ∀ c, ‖P (g c)‖ ≤ ‖P (g t)‖ * ‖c‖) (hPt : ‖(p : D)‖ < ‖P (g t)‖) :
    letI := tate_equaliser f g hub huc hb hc
    letI := complete_equaliser hf hg
    IsUniform (equaliser f g) ∧ ¬ IsPerfectoidTateRing p (equaliser f g) := by
  let := tate_equaliser f g hub huc hb hc
  let := complete_equaliser hf hg
  have hp : p.Prime := Fact.out
  have hu : IsUnit (p : D) := by simpa only [map_natCast] using hub.map f
  have hn : 0 < ‖(p : D)‖ := by
    have he := congrArg norm hu.unit.mul_inv
    rw [norm_mul, norm_one, hu.unit_spec] at he
    exact lt_of_le_of_ne (norm_nonneg _) fun h ↦ by
      rw [← h, zero_mul] at he
      exact zero_ne_one he
  refine ⟨uniform_equaliser f g hub huc hb hc hB hC,
    not_perfectoid_of_no_root hub huc hb hc hB hC ?_⟩
  obtain ⟨hw, he⟩ := (T i).bounds hp hp3 hρ hs
  apply no_root hp hc (fun c ↦ hC c hp.pos) f g (r := ‖(p : D)‖ ^ 2) _
    (T i).w (T i).W t (T i).hw (T i).hW ht _ P hPb hPc
  · have H' := (hP _).trans_lt (hw.trans_lt hPt)
    rwa [map_sub, hPb, sub_zero] at H'
  · intro x hx
    obtain ⟨y, hy, hyn⟩ := split hp hp3 hu hρ hs hf hg hfK hgK hz T x
    exact ⟨y, hy, hyn.trans_lt ((inv_mul_lt_iff₀ (by positivity : 0 < ‖(p : D)‖ ^ 2)).mpr
      (by rwa [mul_one]))⟩
  · rw [map_add, hte, ← sub_sub, norm_sub_rev]
    exact he.trans_lt (mul_lt_of_lt_one_right (by positivity) hs)

end ScottishBook.Question02.Carry
end
