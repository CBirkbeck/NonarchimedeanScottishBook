module

public import LocalPerfectoid.Questions.Q30.PairSurjection
public import LocalPerfectoid.Questions.Q30.IntervalRoot

/-!
# Division by the disc variable on an interval

The horizontal equations always descend under a shift of coefficients
when the constant coefficient vanishes. The remaining obstruction is a
stronger root degree bound. This is detected at just one radius. At the
left endpoint the bound follows from the horizontal equations once all
free derivatives vanish.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Deformation.Range

open Annulus Radii Disc Filter Topology PairedLift

variable {F : Type} [Field F] {l r t : ℝ}

private def down (x : Raw F l r) : Raw F l r :=
  Patching.Restricted.ofCoeff (fun μ ↦ entry (μ 0 + 1) x) (by
    have e : Function.Injective (fun μ : Fin 1 →₀ ℕ ↦ μ 0) :=
      (Finsupp.uniqueEquiv (0 : Fin 1)).injective
    have ht := (entry_null x).comp (tendsto_add_atTop_nat 1)
    rw [← Nat.cofinite_eq_atTop] at ht
    exact ht.comp e.tendsto_cofinite)

private theorem entry_down (x : Raw F l r) (n : ℕ) :
    entry n (down x) = entry (n+1) x := by
  change entry ((Finsupp.single (0 : Fin 1) n) 0 + 1) x = _
  rw [Finsupp.single_eq_same]

private theorem low_fixed (h : l ≤ r) (x : Piece F l r) (hx : entry 0 x.val = 0)
    (hf : ∀ i, s i < l → freeRoot l i (restrict le_rfl le_rfl h x) = 0)
    (n : ℕ) : Low (rootOp l) n (atRadius le_rfl h x.val n) := by
  induction n with
  | zero => rw [Low,atRadius,hx,map_zero]
  | succ n ih =>
    rw [Low]
    intro i
    by_cases hi : l ≤ s i
    · rw [((x.property l le_rfl h).2 i hi).2 n]
      have hd := Low.op (commute i hi) ih
      cases n with
      | zero =>
        rw [Low] at hd
        rw [hd,mul_zero]
        exact low_zero _ _
      | succ n =>
        have hp : Low (rootOp (F := F) l) 1 (term (1,0) 1) := by
          rw [Low]
          intro j
          rw [rootOp_mono]
          exact low_zero _ _
        simpa only [zero_add] using low_mul (rootOp_rule l) hp hd
    have hz : rootOp l i (atRadius le_rfl h x.val (n+1)) = 0 := by
      change rootOp l i (entry (n+1) (restrict le_rfl le_rfl h x).val) = 0
      rw [← freeRoot_entry,hf i (lt_of_not_ge hi),Subring.coe_zero,map_zero]
    rw [hz]
    exact low_zero _ _

private theorem down_mem (x : Piece F l r) (hx : entry 0 x.val = 0)
    (hd : ∀ u (hl : l ≤ u) (hr : u ≤ r) n, Low (rootOp u) n (atRadius hl hr x.val n)) :
    down x.val ∈ chart F l r := by
  intro u hl hr
  have he (n) : atRadius hl hr (down x.val) n = atRadius hl hr x.val (n+1) := by
    rw [atRadius,entry_down,atRadius]
  constructor
  · intro n
    rw [he]
    exact hd _ hl hr _
  intro i hi
  have ha := ((x.property u hl hr).2 i hi).2
  refine ⟨?_, ?_⟩
  · rw [he,ha,atRadius,hx,map_zero,map_zero,mul_zero]
  intro n
  rw [he,he,ha]

/-- Multiplication by X preserves the norm even on a restricted interval. -/
theorem norm_variableX_mul (x : Piece F l r) : ‖variableX F l r * x‖ = ‖x‖ := by
  rw [mul_comm]
  apply le_antisymm (shift_norm x)
  change ‖x.val‖ ≤ ‖x.val * X‖
  exact Disc.norm_le fun n ↦ (entry_mul_X n x.val).symm ▸ entry_bound (n+1) (x.val * X)

theorem variableX_cancel {x y : Piece F l r} (h : variableX F l r * x = variableX F l r * y) :
    x = y := by
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← norm_variableX_mul, mul_sub, h, sub_self, norm_zero]

theorem low_interval (hl : l ≤ t) (hr : t ≤ r) (n : ℕ) (z : SectionRing F l r) :
    Low (rootOp t) n (ev hl hr z) ↔ Low (intervalPartial (hl.trans hr)) n z :=
  low_map _ (ev_inj hl hr) (fun i x ↦ (ev_intervalPartial hl hr i x).symm) n z

/-- A one-radius degree test for divisibility. Degree zero in this test
means exactly vanishing of the constant coefficient. -/
theorem variableX_dvd_iff_low (hl : l ≤ t) (hr : t ≤ r) (x : Piece F l r) :
    variableX F l r ∣ x ↔ ∀ n, Low (rootOp t) n (atRadius hl hr x.val n) := by
  constructor
  · rintro ⟨y,rfl⟩ n
    rw [mul_comm]
    change Low (rootOp t) n (ev hl hr (entry n (y.val * X)))
    cases n with
    | zero => rw [entry_zero_mul_X,map_zero]; exact low_zero _ _
    | succ n =>
      rw [entry_mul_X]
      exact (y.property t hl hr).1 n
  intro h
  have hx : entry 0 x.val = 0 := by
    apply ev_inj hl hr
    rw [map_zero]
    exact h 0
  have hd (u : ℝ) (h₁ : l ≤ u) (h₂ : u ≤ r) (n : ℕ) :
      Low (rootOp u) n (atRadius h₁ h₂ x.val n) :=
    (low_interval h₁ h₂ _ _).mpr ((low_interval hl hr _ _).mp (h n))
  refine ⟨⟨down x.val, down_mem x hx hd⟩,?_⟩
  apply Subtype.ext
  change x.val = X * down x.val
  rw [mul_comm]
  apply Disc.ext
  rintro (_|n)
  · rw [hx,entry_zero_mul_X]
  · rw [entry_mul_X,entry_down]

/-- Vanishing of the free derivatives at the left endpoint permits
division by X without loss of norm on the entire interval. -/
theorem divide_fixed (h : l ≤ r) (x : Piece F l r) (hx : entry 0 x.val = 0)
    (hf : ∀ i, s i < l → freeRoot l i (restrict le_rfl le_rfl h x) = 0) :
    ∃ y : Piece F l r, x = variableX F l r * y ∧ ‖y‖ ≤ ‖x‖ := by
  obtain ⟨y,hy⟩ := (variableX_dvd_iff_low le_rfl h x).mpr (low_fixed h x hx hf)
  exact ⟨y,hy,by rw [hy,norm_variableX_mul]⟩

/-- A single fibre detects division, even if there are free derivatives. -/
theorem variableX_dvd_restrict_iff (hl : l ≤ t) (hr : t ≤ r) (x : Piece F l r) :
    variableX F t t ∣ restrict hl le_rfl hr x ↔ variableX F l r ∣ x := by
  rw [variableX_dvd_iff_low (t := t) le_rfl le_rfl,variableX_dvd_iff_low hl hr]
  simp only [atRadius,ev_self]
  rfl

/-- The full filtration by powers is measured by the same degree bound,
with the exponent subtracted from each coefficient's allowance. -/
theorem variableX_pow_dvd_iff_low (hl : l ≤ t) (hr : t ≤ r) (x : Piece F l r) (m : ℕ) :
    variableX F l r ^ m ∣ x ↔
      ∀ n, Low (rootOp t) (n+1-m) (atRadius hl hr x.val n) := by
  induction m generalizing x with
  | zero =>
    rw [pow_zero]
    exact iff_of_true (one_dvd _) ((x.property t hl hr).1)
  | succ m ih =>
    have step (y : Piece F l r) (n : ℕ) :
        atRadius hl hr (variableX F l r * y).val (n+1) = atRadius hl hr y.val n := by
      rw [mul_comm]
      change ev hl hr (entry (n+1) (y.val * X)) = _
      rw [entry_mul_X]
      rfl
    rw [pow_succ']
    constructor
    · rintro ⟨y,rfl⟩ n
      rw [mul_assoc]
      cases n with
      | zero =>
        rw [mul_comm]
        change Low _ _ (ev hl hr (entry 0 ((_ : Piece F l r).val * X)))
        rw [entry_zero_mul_X,map_zero]
        exact low_zero _ _
      | succ n =>
        rw [step,Nat.succ_sub_succ_eq_sub]
        exact (ih _).mp (dvd_mul_right _ _) n
    intro hd
    have hg (k j : ℕ) (u : Fibre F t) (hk : k ≤ j) (hu : Low (rootOp t) k u) :
        Low (rootOp t) j u := by
      induction k generalizing u j with
      | zero =>
        rw [Low] at hu
        rw [hu]
        exact low_zero _ _
      | succ k hi =>
        cases j with
        | zero => omega
        | succ j =>
          rw [Low] at hu ⊢
          exact fun i ↦ hi j _ (Nat.le_of_succ_le_succ hk) (hu i)
    obtain ⟨y,rfl⟩ := (variableX_dvd_iff_low hl hr x).mpr
      (fun n ↦ hg _ _ _ (by omega) (hd n))
    apply mul_dvd_mul_left
    apply (ih y).mpr
    intro n
    simpa only [step,Nat.succ_sub_succ_eq_sub] using hd (n+1)

theorem variableX_pow_dvd_restrict_iff (hl : l ≤ t) (hr : t ≤ r) (x : Piece F l r) (m : ℕ) :
    variableX F t t ^ m ∣ restrict hl le_rfl hr x ↔ variableX F l r ^ m ∣ x := by
  rw [variableX_pow_dvd_iff_low (t := t) le_rfl le_rfl,variableX_pow_dvd_iff_low hl hr]
  simp only [atRadius,ev_self]
  rfl

/-- Each step of the filtration is closed for the chart norm. -/
theorem isClosed_variableX_pow (h : l ≤ r) (m : ℕ) :
    IsClosed {x : Piece F l r | variableX F l r ^ m ∣ x} := by
  simp only [variableX_pow_dvd_iff_low le_rfl h,Set.ofPred_forall]
  exact isClosed_iInter fun n ↦
    (closed_low (rootOp_cont (F := F) l) (n+1-m)).preimage
      ((atRadius_cont le_rfl h n).comp continuous_subtypeVal)

/-- The resulting filtration is separated. -/
theorem variableX_separated (h : l ≤ r) (x : Piece F l r)
    (hx : ∀ m : ℕ, variableX F l r ^ m ∣ x) : x = 0 := by
  apply Subtype.ext
  apply Disc.ext
  intro n
  have he := (variableX_pow_dvd_iff_low le_rfl h x (n+1)).mp (hx _) n
  rw [Nat.sub_self,Low,atRadius,map_eq_zero_iff _ (ev_inj _ _)] at he
  rw [he,Subring.coe_zero,map_zero]

section Squares
variable [CharP F 2]

private theorem derivative_square (hl : l ≤ t) (hr : t ≤ r) (x : Raw F l r)
    (d : Fibre F t →+ Fibre F t) (hd : ∀ y z, d (y*z) = y * d z + z * d y) (n : ℕ) :
    d (atRadius hl hr (x^2) n) = 0 := by
  have : Nontrivial (Fibre F t) := NormOneClass.nontrivial
  let : CharP (Fibre F t) 2 := charP_of_injective_ringHom (c (k := Residue F) t t).injective 2
  have he : translate d (atRadius hl hr (x^2)) = 0 := by
    rw [sq,translate_mul (RingHom.id _) d _ _ _ _ (atRadius_mul hl hr x x),
      mul_comm,CharTwo.add_self_eq_zero]
    intro y z
    rw [hd,mul_comm z]
    rfl
  simpa only [translate,PowerSeries.coeff_mk,map_zero] using congrArg (PowerSeries.coeff n) he

/-- Every ambient square belongs to the chart, also on intervals with free roots. -/
theorem square_mem_chart (x : Raw F l r) : x ^ 2 ∈ chart F l r := by
  intro t hl hr
  have hv (n i : ℕ) := derivative_square hl hr x (rootOp t i) (rootOp_rule t i) n
  constructor
  · intro n
    rw [Low]
    intro i
    rw [hv]
    exact low_zero _ _
  intro i hi
  refine ⟨hv 0 i,fun n ↦ ?_⟩
  rw [hv,derivative_square hl hr x (δ i hi) (δ_rule i hi),mul_zero]

omit [CharP F 2] in
private theorem down_pow (m : ℕ) (x : Raw F l r) (hx : ∀ n < m, entry n x = 0) :
    ∃ y : Raw F l r, x = X ^ m * y := by
  induction m generalizing x with
  | zero => exact ⟨x,by simp⟩
  | succ m ih =>
    obtain ⟨y,hy⟩ := ih (down x) (fun n hn ↦ by rw [entry_down,hx _ (by omega)])
    refine ⟨y,?_⟩
    rw [pow_succ',mul_assoc,← hy,mul_comm]
    apply Disc.ext
    rintro (_|n)
    · rw [hx _ (by omega),entry_zero_mul_X]
    · rw [entry_mul_X,entry_down]

/-- After squaring, ambient divisibility by every power of X
passes to the horizontal chart with the doubled exponent. -/
theorem variableX_pow_sq_dvd_sq (m : ℕ) (x : Piece F l r)
    (hx : ∀ n < m, entry n x.val = 0) :
    (variableX F l r ^ m) ^ 2 ∣ x ^ 2 := by
  obtain ⟨y,he⟩ := down_pow m x.val hx
  refine ⟨⟨_,square_mem_chart y⟩,Subtype.ext ?_⟩
  change x.val ^ 2 = (X ^ m) ^ 2 * y ^ 2
  exact (congrArg (· ^ 2) he).trans (mul_pow _ _ _)

/-- Thus the ambient order filtration on the chart is exactly the inverse
image, under squaring, of the even steps of its X-adic filtration. -/
theorem variableX_pow_sq_dvd_sq_iff (h : l ≤ r) (m : ℕ) (x : Piece F l r) :
    (variableX F l r ^ m) ^ 2 ∣ x ^ 2 ↔ ∀ n < m, entry n x.val = 0 := by
  refine ⟨fun hx ↦ ?_,variableX_pow_sq_dvd_sq m x⟩
  rw [← pow_mul,variableX_pow_dvd_iff_low le_rfl h] at hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    have he := hx (n+n)
    rw [Nat.sub_eq_zero_of_le (by omega),Low,sq] at he
    change atRadius le_rfl h (x.val * x.val) (n+n) = 0 at he
    rw [atRadius_mul,Finset.sum_eq_single (n,n)] at he
    · apply ev_inj le_rfl h
      rw [map_zero]
      let : NormMulClass (Fibre F l) := ⟨Annulus.norm_product_all⟩
      have hn := congrArg norm he
      rw [norm_mul,norm_zero] at hn
      exact norm_eq_zero.mp ((mul_eq_zero.mp hn).elim id id)
    · rintro ⟨i,j⟩ hij hne
      change atRadius le_rfl h x.val i * atRadius le_rfl h x.val j = 0
      have hij' : i+j = n+n := Finset.mem_antidiagonal.mp hij
      have hor : i < n ∨ j < n := by
        by_contra! hn'
        exact hne (Prod.ext (by dsimp; omega) (by dsimp; omega))
      rcases hor with hi | hj
      · rw [atRadius,ih i hi (by omega),map_zero,zero_mul]
      · rw [mul_comm,atRadius,ih j hj (by omega),map_zero,zero_mul]
    · simp

end Squares
end ScottishThirty.Deformation.Range
end
