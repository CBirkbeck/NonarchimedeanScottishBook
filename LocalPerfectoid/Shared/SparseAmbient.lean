module

public import LocalPerfectoid.Shared.Common
public import LocalPerfectoid.Shared.SparseGauss
public import LocalPerfectoid.Shared.GridPower

/-!
# Concrete coordinates for the sparse model

Apply the Gauss construction twice. The first step adjoins P with all its
rational powers. The second step independently adjoins X, Y and Z. In the first
field, the powers of Q come from the explicit compatible system of differences
of roots of the scalar and of P. Only the original scalar field needs to be
perfect.
-/

@[expose] public section
namespace LocalPerfectoid.Sparse

noncomputable section

open AddMonoidAlgebra

variable {K L F : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
    [NontriviallyNormedField F] {p : ℕ}

/-- Transport a system of powers to a larger field. -/
def Powers.mapTo (x : Powers K p) (f : K →+* L) : Powers L p where
  val q := f (x.val q)
  zero := by rw [x.zero, map_one]
  add ha hb := by rw [x.add ha hb, map_mul]

namespace GaussMap

variable (g : GaussMap K ℚ L) (h : GaussMap L (ℚ × ℚ × ℚ) F)

/-- The embedding of the first monomial algebra in the final field. -/
def extend : GaussMap K ℚ F where
  emb := h.C.comp g.emb
  norm_eq f := by rw [RingHom.comp_apply, h.norm_C, g.norm_eq]

/-- Rational powers of the first independent variable. -/
def powersP (p : ℕ) : Powers L p where
  val := g.X
  zero := g.X_zero
  add _ _ := g.X_add _ _

/-- The five coordinates and the embedded constant field. -/
def coords (q : Powers L p) : Coords F p where
  K := (h.C.comp g.C).fieldRange
  P := (g.powersP p).mapTo h.C
  Q := q.mapTo h.C
  X :=
    { val := fun a => h.X (a,0,0)
      zero := h.X_zero
      add := by
        intro a b _ _
        rw [← h.X_add]
        simp }
  Y :=
    { val := fun a => h.X (0,a,0)
      zero := h.X_zero
      add := by
        intro a b _ _
        rw [← h.X_add]
        simp }
  Z :=
    { val := fun a => h.X (0,0,a)
      zero := h.X_zero
      add := by
        intro a b _ _
        rw [← h.X_add]
        simp }

/-- All terms in the X,Y,Z expansion do come from the first field. -/
theorem coeff_range (q : Powers L p) (t : Term F) (ht : t.c ∈ (g.coords h q).K) :
    (g.coords h q).coeff t ∈ h.C.fieldRange := by
  obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.mp ht
  change h.C (g.C c) = t.c at hc
  refine RingHom.mem_fieldRange.mpr ⟨g.C c * g.X t.m * q.val t.n, ?_⟩
  rw [map_mul, map_mul, hc]
  rfl

theorem value_XYZ (q : Powers L p) (t : Term F) :
    (g.coords h q).value t = (g.coords h q).coeff t * h.X (t.i,t.j,t.d) := by
  change _ * h.X (t.i,0,0) * h.X (0,t.j,0) * h.X (0,0,t.d) = _
  rw [mul_assoc, mul_assoc, ← h.X_add, ← h.X_add]
  simp

/-- The first contractive estimate in the Gauss model. -/
theorem projection (q : Powers L p) (l : List (Term F))
    (hl : ∀ t ∈ l, (g.coords h q).grid t) (a b e : ℚ) :
    ‖((Coords.block a b e l).map (g.coords h q).coeff).sum‖ ≤
      ‖(l.map (g.coords h q).value).sum‖ := by
  let A := g.coords h q
  let x : Term F → F := fun t =>
    if t.i = a ∧ t.j = b ∧ t.d = e then A.coeff t else 0
  have hlist (s : List (Term F)) :
      ((Coords.block a b e s).map A.coeff).sum = (s.map x).sum := by
    induction s with
    | nil => rfl
    | cons t s ih =>
      by_cases hh : t.i = a ∧ t.j = b ∧ t.d = e <;>
        simp [Coords.block, hh, x] at ih ⊢ <;> exact ih
  rw [hlist]
  apply h.list_norm_le _ _ _ (a,b,e)
  intro t ht
  obtain ⟨c,hc⟩ := RingHom.mem_fieldRange.mp (g.coeff_range h q t (hl t ht).1)
  refine ⟨single (t.i,t.j,t.d) c, ?_, ?_⟩
  · rw [h.single_formula, hc, g.value_XYZ]
  · rw [coeff_single, Finsupp.single_apply]
    simp only [Prod.mk.injEq, x, A]
    split <;> simp [hc]

variable [Fact p.Prime]

/-- Construct the compatible powers of Q as differences of compatible roots. -/
theorem exists_Q [IsUltrametricDist L] [CharP L p] (π : Powers K p)
    (hs : ‖π.val 1‖ < 1) :
    ∃ q : Powers L p, ‖q.val 1‖ = 1 ∧ g.X 1 + q.val 1 = g.C (π.val 1) ∧
      ∀ k : ℕ, q.val ((p : ℚ)^k)⁻¹ =
        g.C (π.val ((p : ℚ)^k)⁻¹) - g.X ((p : ℚ)^k)⁻¹ := by
  let x := fun k : ℕ => g.C (π.val ((p : ℚ)^k)⁻¹) - g.X ((p : ℚ)^k)⁻¹
  have h0 : x 0 = g.C (π.val 1) - g.X 1 := by simp [x]
  have hn : ‖x 0‖ = 1 := by
    have hlt : ‖g.C (π.val 1)‖ < ‖-g.X 1‖ := by simpa using hs
    rw [h0, sub_eq_add_neg,
      IsNonarchimedean.add_eq_right_of_lt norm_neg hlt
        IsUltrametricDist.isNonarchimedean_norm, norm_neg, g.norm_X]
  have hx : x 0 ≠ 0 := norm_pos_iff.mp (by rw [hn]; exact zero_lt_one)
  have hstep (k : ℕ) : x (k+1) ^ p = x k := by
    have hP : g.X ((p : ℚ) ^ (k+1))⁻¹ ^ p = g.X ((p : ℚ)^k)⁻¹ :=
      (g.powersP p).root_step k
    dsimp only [x]
    rw [sub_pow_char, ← map_pow, π.root_step, hP]
  refine ⟨Powers.ofRoots p x hx hstep, ?_, ?_, Powers.ofRoots_root p x hx hstep⟩
  · rwa [Powers.ofRoots_one]
  · rw [Powers.ofRoots_one, h0, add_sub_cancel]

/-- On nonnegative exponents, evaluation at P = 0 is the constant term in
the first monomial algebra. -/
theorem evaluation (π : Powers K p) (q : Powers L p)
    (hq : ∀ k : ℕ, q.val ((p : ℚ)^k)⁻¹ =
      g.C (π.val ((p : ℚ)^k)⁻¹) - g.X ((p : ℚ)^k)⁻¹)
    (l : List (Term F))
    (hl : ∀ t ∈ l, (g.coords h q).grid t ∧ 0 ≤ t.m ∧ 0 ≤ t.n) :
    ‖(l.map (Coords.atZero (π.mapTo (h.C.comp g.C)))).sum‖ ≤
      ‖(l.map (g.coords h q).coeff).sum‖ := by
  apply (g.extend h).list_norm_le _ _ _ 0
  intro t ht
  obtain ⟨hg, hm, hn⟩ := hl t ht
  obtain ⟨c, hc⟩ := RingHom.mem_fieldRange.mp hg.1
  change h.C (g.C c) = t.c at hc
  obtain ⟨k, n, hk⟩ := hg.2.2.1.degree hn
  have hp : 0 < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hn' : t.n = (n : ℚ) / (p : ℚ)^k := by
    rw [eq_div_iff (pow_pos hp _).ne', ← Nat.cast_pow]
    exact hk
  obtain ⟨f, hf, hf'⟩ := g.expand c (π.val ((p : ℚ)^k)⁻¹) hm
    (inv_pos.mpr (pow_pos hp k)) n
  refine ⟨f, ?_, ?_⟩
  · change h.C (g.emb f) = t.c * h.C (g.X t.m) * h.C (q.val t.n)
    rw [hn', q.val_div_pow, hq, hf, map_mul, map_mul, hc]
  · change h.C (g.C (f.coeff 0)) =
      if t.m = 0 then t.c * h.C (g.C (π.val t.n)) else 0
    rw [hf', hn', π.val_div_pow]
    split <;> simp only [map_zero, map_mul, hc]

include g h in
/-- Assemble both layers of Gauss fields into a sparse model. -/
theorem model [IsUltrametricDist L] [CharP L p] [CharP K p] [PerfectRing K p] :
    ∃ A : Coords F p, Nonempty A.Model := by
  obtain ⟨w, hw, hw'⟩ := NormedField.exists_norm_lt_one K
  have hw0 := norm_pos_iff.mp hw
  let r := fun k : ℕ => ((frobeniusEquiv K p).symm^[k]) (w ^ 2)
  have hr : ∀ k : ℕ, r (k+1) ^ p = r k := by
    intro k
    simp only [r, Function.iterate_succ_apply', frobeniusEquiv_symm_pow_p]
  let π := Powers.ofRoots p r (pow_ne_zero 2 hw0) hr
  have hπ : π.val 1 = w ^ 2 := Powers.ofRoots_one _ _ _ _
  have hπ' : ‖π.val 1‖ < 1 := by
    rw [hπ, norm_pow]
    exact pow_lt_one₀ hw.le hw' (by decide)
  obtain ⟨q, hn, hsum, hq⟩ := g.exists_Q π hπ'
  refine ⟨g.coords h q, ⟨{
    w := h.C (g.C w)
    mem := RingHom.mem_fieldRange.mpr ⟨w, rfl⟩
    ne := (map_ne_zero_iff _ (h.C.comp g.C).injective).mpr hw0
    small := by simpa only [h.norm_C, g.norm_C] using hw'
    pq := ?_
    norms := ?_
    roots := ?_
    gauss := ⟨g.projection h q, π.mapTo (h.C.comp g.C), g.evaluation h π q hq⟩
  }⟩⟩
  · change h.C (g.X 1) + h.C (q.val 1) = _
    rw [← map_add, hsum, hπ, map_pow, map_pow]
  · refine ⟨fun a _ => ?_, fun a ha => ?_, fun a _ => h.norm_X _, fun a _ => h.norm_X _,
      fun a _ => h.norm_X _⟩
    · change ‖h.C (g.X a)‖ = 1
      rw [h.norm_C, g.norm_X]
    · change ‖h.C (q.val a)‖ = 1
      rw [h.norm_C, q.norm_eq_one hn ha]
  · intro x hx
    obtain ⟨c, rfl⟩ := RingHom.mem_fieldRange.mp hx
    refine ⟨(h.C.comp g.C) ((frobeniusEquiv K p).symm c),
      RingHom.mem_fieldRange.mpr ⟨_, rfl⟩, ?_⟩
    rw [← map_pow, frobeniusEquiv_symm_pow_p]

end GaussMap

/-- Any nontrivially normed perfect ultrametric field in characteristic p
provides a concrete ambient complete field satisfying all Gauss hypotheses. -/
theorem exists_model (p : ℕ) [Fact p.Prime] (K : Type)
    [NontriviallyNormedField K] [IsUltrametricDist K] [CharP K p] [PerfectRing K p] :
    ∃ (F : Type) (_ : NontriviallyNormedField F) (_ : IsUltrametricDist F)
      (_ : CompleteSpace F) (_ : CharP F p) (A : Coords F p), Nonempty A.Model := by
  obtain ⟨L, nL, uL, _, ⟨g⟩⟩ := GaussMap.exists_complete K ℚ
  have : CharP L p := charP_of_injective_ringHom g.C.injective p
  obtain ⟨F, nF, uF, cF, ⟨h⟩⟩ := GaussMap.exists_complete L (ℚ × ℚ × ℚ)
  have : CharP F p := charP_of_injective_ringHom h.C.injective p
  exact ⟨F, nF, uF, cF, this, g.model h⟩

end
end LocalPerfectoid.Sparse
