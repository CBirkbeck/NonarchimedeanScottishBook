module

public import LocalPerfectoid.Shared.Solution
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A Gauss algebra with a missing square root

This file treats the ring and field-valued parts of the example in Problem 34.
Exponents are expressed in U, so the parameter T is U². The allowed exponents
are the nonnegative p-power grid with the odd exponents at or below 1 removed.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section

open LocalPerfectoid.Sparse TauCeti.Huber TauCeti.Perfectoid AddMonoidAlgebra
open Classical

variable {p : ℕ} {x y : ℚ}

/-- The exponent monoid for the intermediate algebra. -/
def Allowed (p : ℕ) (x : ℚ) : Prop :=
  InGrid p x ∧ 0 ≤ x ∧ (1 < x ∨ InGrid p (x / 2))

def Base (p : ℕ) (x : ℚ) : Prop := 0 ≤ x ∧ InGrid p (x / 2)

def Full (p : ℕ) (x : ℚ) : Prop := 0 ≤ x ∧ InGrid p x

theorem base_allowed (h : Base p x) : Allowed p x := by
  have hx : InGrid p (x/2+x/2) := h.2.add h.2
  rw [show x/2+x/2=x by ring] at hx
  exact ⟨hx, h.1, .inr h.2⟩

theorem allowed_add (hx : Allowed p x) (hy : Allowed p y) : Allowed p (x+y) := by
  refine ⟨hx.1.add hy.1, add_nonneg hx.2.1 hy.2.1, ?_⟩
  rcases hx.2.2 with h|h
  · exact .inl (by linarith [hy.2.1])
  rcases hy.2.2 with k|k
  · exact .inl (by linarith [hx.2.1])
  exact .inr (by rw [add_div]; exact h.add k)

theorem forbidden (hp : Odd p) : ¬Allowed p 1 := by
  rintro ⟨_, _, h|⟨k, m, hm⟩⟩
  · exact lt_irrefl _ h
  have h : ((p ^ k : ℕ) : ℤ) = 2*m := by
    apply Int.cast_injective (α := ℚ)
    push_cast at hm ⊢
    linarith
  obtain ⟨a, ha⟩ := hp.pow (n := k)
  omega

theorem base_two (p : ℕ) : Base p 2 := by
  refine ⟨by norm_num, ?_⟩
  simpa using InGrid.of_nat p 1

theorem allowed_nat (p n : ℕ) (hn : 1 < n) : Allowed p n :=
  ⟨InGrid.of_nat p n, Nat.cast_nonneg _, .inl (by exact_mod_cast hn)⟩

variable {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  (g : GaussMap K ℚ F)

/-- Algebraic span, then closure in the completed Gauss field. -/
def poly (M : ℚ → Prop) : Subring F :=
  Subring.closure (Set.range g.C ∪ g.X '' {q | M q})

abbrev disc (M : ℚ → Prop) := (poly g M).topologicalClosure

theorem mem_C (M : ℚ → Prop) (c : K) : g.C c ∈ poly g M :=
  Subring.subset_closure (.inl ⟨c, rfl⟩)

theorem mem_X {M : ℚ → Prop} (h : M x) : g.X x ∈ poly g M :=
  Subring.subset_closure (.inr ⟨x, h, rfl⟩)

theorem disc_X {M : ℚ → Prop} (h : M x) : g.X x ∈ disc g M :=
  (poly g M).le_topologicalClosure (mem_X g h)

theorem disc_mono {M N : ℚ → Prop} (h : ∀ x, M x → N x) : disc g M ≤ disc g N := by
  apply Subring.topologicalClosure_minimal _ _ (poly g N).isClosed_topologicalClosure
  apply le_trans _ (poly g N).le_topologicalClosure
  refine Subring.closure_le.mpr ?_
  rintro _ (⟨c,rfl⟩|⟨x,hx,rfl⟩)
  · exact mem_C g N c
  · exact mem_X g (h x hx)

/-- An additive induction principle, using the monoid law to absorb products. -/
private theorem poly_induction {M : ℚ → Prop} (hz : M 0)
    (ha : ∀ {x y}, M x → M y → M (x+y)) (P : F → Prop)
    (zero : P 0) (add : ∀ a b, P a → P b → P (a+b))
    (term : ∀ c : K, ∀ q, M q → P (g.C c * g.X q))
    {z : F} (h : z ∈ poly g M) : P z := by
  let Q : F → Prop := fun a => ∀ R : F → Prop, R 0 → (∀ b c, R b → R c → R (b+c)) →
    (∀ d : K, ∀ q, M q → R (g.C d * g.X q)) → R a
  have H : Q z := by
    induction h using Subring.closure_induction with
    | mem a ha' =>
      rintro R _ _ ht
      rcases ha' with ⟨d,rfl⟩|⟨r,hr,rfl⟩
      · simpa using ht d 0 hz
      · simpa using ht 1 r hr
    | zero => exact fun _ h0 _ _ => h0
    | one => exact fun _ _ _ ht => by simpa using ht 1 0 hz
    | add a b _ _ ia ib =>
      exact fun R h0 hs ht => hs _ _ (ia R h0 hs ht) (ib R h0 hs ht)
    | neg a _ ia =>
      intro R h0 hs ht
      refine ia (fun x => R (-x)) (by simpa) ?_ ?_
      · intro b c hb hc; rw [neg_add]; exact hs _ _ hb hc
      · intro c q hq; simpa using ht (-c) q hq
    | mul a b _ _ ia ib =>
      intro R h0 hs ht
      refine ia (fun x => R (x*b)) (by simpa) ?_ ?_
      · intro d e hd he; rw [add_mul]; exact hs _ _ hd he
      intro d q hq
      refine ib (fun x => R (g.C d * g.X q * x)) (by simpa) ?_ ?_
      · intro v w hv hw; rw [mul_add]; exact hs _ _ hv hw
      intro c r hr
      rw [mul_mul_mul_comm, ← map_mul, ← g.X_add]
      exact ht _ _ (ha hq hr)
  exact H P zero add term

theorem missing (hp : Odd p) : g.X 1 ∉ disc g (Allowed p) := by
  intro h
  obtain ⟨z,hz,he⟩ := Metric.mem_closure_iff.mp
    (show g.X 1 ∈ closure (poly g (Allowed p) : Set F) from h) 1 zero_lt_one
  have h0 : Allowed p 0 := base_allowed ⟨le_rfl, by simpa using InGrid.of_nat p 0⟩
  obtain ⟨f,hf,hc⟩ := poly_induction g h0 allowed_add
    (fun z => ∃ f : AddMonoidAlgebra K ℚ, g.emb f = z ∧ f.coeff 1 = 0)
    ⟨0, by simp⟩ (by
      rintro _ _ ⟨f,rfl,hf⟩ ⟨k,rfl,hk⟩
      exact ⟨f+k, by simp [hf,hk]⟩) (by
      intro c q hq
      have hn : q ≠ 1 := fun h => forbidden hp (h ▸ hq)
      exact ⟨single q c, g.single_formula _ _, by simp [coeff_single, Ne.symm hn]⟩) hz
  have hle := g.coeff_le (single 1 1 - f) 1
  rw [dist_eq_norm] at he
  apply (not_le.mpr he)
  simpa [coeff_single, Finsupp.single_apply, hf,hc,GaussMap.X] using hle

abbrev A (p : ℕ) := disc g (Base p)
abbrev B (p : ℕ) := disc g (Allowed p)
abbrev D (p : ℕ) := disc g (Full p)

theorem le_AB (p : ℕ) : A g p ≤ B g p := disc_mono g (fun _ => base_allowed)

theorem le_BD (p : ℕ) : B g p ≤ D g p := disc_mono g (fun _ h => ⟨h.2.1,h.1⟩)

def i (p : ℕ) := Subring.inclusion (le_AB g p)

def T (p : ℕ) : B g p := ⟨g.X 2, disc_X g (base_allowed (base_two p))⟩

def TU (p : ℕ) : B g p :=
  ⟨g.X 3, disc_X g (by simpa using allowed_nat p 3 (by decide))⟩

theorem TU_eq (p : ℕ) : (TU g p : F) = g.X 2 * g.X 1 := by
  rw [← g.X_add]
  change g.X 3 = _
  norm_num

theorem T_ne_zero (p : ℕ) : T g p ≠ 0 := by
  intro h
  have he : g.X 2 = 0 := congrArg Subtype.val h
  exact one_ne_zero (α := ℝ) (by simpa [he] using (g.norm_X 2).symm)

theorem no_quotient (hp : Odd p) (a : B g p) : T g p * a ≠ TU g p := by
  intro h
  have he : g.X 2 * (a : F) = (TU g p : F) := congrArg Subtype.val h
  rw [TU_eq] at he
  have h' : g.X 2 ≠ 0 := norm_ne_zero_iff.mp (by simp)
  exact missing g hp ((mul_left_cancel₀ h' he : (a : F) = g.X 1) ▸ a.property)

theorem conductor (p : ℕ) {u : F} (hu : u ∈ D g p) : g.X 2 * u ∈ B g p := by
  have h0 : Full p 0 := ⟨le_rfl, by simpa using InGrid.of_nat p 0⟩
  have ha : ∀ {x y}, Full p x → Full p y → Full p (x+y) :=
    fun hx hy => ⟨add_nonneg hx.1 hy.1, hx.2.add hy.2⟩
  refine closure_minimal (s := (poly g (Full p) : Set F))
    (t := (fun v => g.X 2 * v) ⁻¹' (B g p : Set F)) ?_
    (IsClosed.preimage (continuous_const.mul continuous_id)
      (poly g (Allowed p)).isClosed_topologicalClosure) hu
  intro v hv
  refine poly_induction g h0 ha (fun v => g.X 2 * v ∈ B g p) (by simp)
    (fun a b h k => by rw [mul_add]; exact (B g p).add_mem h k) ?_ hv
  intro c q hq
  rw [mul_left_comm, ← g.X_add]
  refine (B g p).mul_mem ((poly g (Allowed p)).le_topologicalClosure (mem_C g _ _))
    (disc_X g ⟨(base_allowed (base_two p)).1.add hq.2, ?_, .inl ?_⟩) <;> linarith [hq.1]

theorem X_pow (q : ℚ) (n : ℕ) : g.X q ^ n = g.X (n * q) := by
  rw [GaussMap.X, ← map_pow, single_pow, one_pow,nsmul_eq_mul]
  rfl

variable [Fact p.Prime] [CharP K p] [PerfectRing K p] [CharP F p] [CompleteSpace F]

theorem disc_perfect {M : ℚ → Prop} (h : ∀ x, M x → M (x / p)) :
    PerfectRing (disc g M) p := by
  have hp := (Fact.out : p.Prime).ne_zero
  have : CharP (poly g M) p :=
    ((poly g M).subtype.charP_iff (poly g M).subtype_injective p).mpr inferInstance
  have : PerfectRing (poly g M) p := by
    apply PerfectRing.ofSurjective
    intro a
    have ha : ∃ v ∈ poly g M, v^p = (a:F) := by
      obtain ⟨a,ha⟩ := a
      change ∃ v ∈ poly g M, v^p = a
      induction ha using Subring.closure_induction with
      | mem x hx =>
        rcases hx with ⟨c,rfl⟩|⟨q,hq,rfl⟩
        · obtain ⟨d,hd⟩ := surjective_frobenius K p c
          exact ⟨g.C d, mem_C g M d, by rw [← map_pow, ← frobenius_def, hd]⟩
        · exact ⟨g.X (q/p), mem_X g (h _ hq), by
            rw [X_pow, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp)]⟩
      | zero => exact ⟨0, (poly g M).zero_mem, zero_pow hp⟩
      | one => exact ⟨1, (poly g M).one_mem, one_pow p⟩
      | add _ _ _ _ hx hy =>
        obtain ⟨x,hx,rfl⟩ := hx
        obtain ⟨y,hy,rfl⟩ := hy
        exact ⟨x+y, (poly g M).add_mem hx hy, add_pow_char _ _ _⟩
      | mul _ _ _ _ hx hy =>
        obtain ⟨x,hx,rfl⟩ := hx
        obtain ⟨y,hy,rfl⟩ := hy
        exact ⟨x*y, (poly g M).mul_mem hx hy, mul_pow _ _ _⟩
      | neg _ _ hx =>
        obtain ⟨x,hx,rfl⟩ := hx
        exact ⟨-x, (poly g M).neg_mem hx, map_neg (frobenius F p) x⟩
    obtain ⟨v,hv,he⟩ := ha
    exact ⟨⟨v,hv⟩, Subtype.ext he⟩
  exact perfectRing_closure _ p

theorem base_perfect (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [CharP F p] : PerfectRing (A g p) p := by
  refine disc_perfect g (fun x hx => ⟨div_nonneg hx.1 (Nat.cast_nonneg _), ?_⟩)
  rw [div_right_comm]
  exact hx.2.divide

theorem full_perfect (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
    [CharP F p] : PerfectRing (D g p) p :=
  disc_perfect g (fun _ hx => ⟨div_nonneg hx.1 (Nat.cast_nonneg _), hx.2.divide⟩)

/-- Inverting T makes every element a p-th power, even without completing. -/
theorem numerator_root (b : B g p) : ∃ a : B g p, a ^ p = T g p ^ p * b := by
  have := full_perfect g p
  have : CharP (D g p) p :=
    ((D g p).subtype.charP_iff (D g p).subtype_injective p).mpr inferInstance
  obtain ⟨v,hv⟩ := surjective_frobenius (D g p) p ⟨b, le_BD g p b.property⟩
  have he : (v:F)^p = (b:F) := congrArg Subtype.val hv
  refine ⟨⟨g.X 2 * v, conductor g p v.property⟩, Subtype.ext ?_⟩
  change (g.X 2 * (v:F))^p = (g.X 2)^p * (b:F)
  rw [mul_pow,he]

theorem roots_away {E : Type*} [CommRing E] (f : B g p →+* E)
    (hT : IsUnit (f (T g p))) (b : B g p) : ∃ y : E, y^p = f b := by
  obtain ⟨a,ha⟩ := numerator_root g b
  obtain ⟨y,hy⟩ := hT.dvd (a := f a)
  refine ⟨y, (hT.pow p).mul_left_cancel ?_⟩
  rw [← mul_pow, ← hy, ← map_pow, ha, map_mul, map_pow]

/- No module splitting into a perfect algebra. Continuity is not needed. -/
omit [CharP K p] [PerfectRing K p] [CompleteSpace F] [CharP F p] in
theorem no_split (hp : Odd p) {E : Type*} [CommRing E] [CharP E p] [PerfectRing E p]
    (f : B g p →+* E) (s : E → B g p)
    (left : ∀ b, s (f b) = b) (lin : ∀ b y, s (f b * y) = b * s y) : False := by
  let up : B g p := ⟨g.X p, disc_X g (allowed_nat p p (Fact.out : p.Prime).one_lt)⟩
  have h : TU g p ^ p = T g p ^ p * up := by
    apply Subtype.ext
    change (TU g p : F) ^ p = (g.X 2)^p * g.X p
    rw [TU_eq, mul_pow, X_pow g 1, mul_one]
  obtain ⟨y, hy⟩ := surjective_frobenius E p (f up)
  have he : f (T g p) * y = f (TU g p) := by
    apply (frobeniusEquiv E p).injective
    change (_ * y)^p = _ ^ p
    rw [mul_pow, ← map_pow, ← map_pow, h, map_mul]
    rw [frobenius_def] at hy
    rw [hy]
  apply no_quotient g hp (s y)
  rw [← lin, he, left]

omit [CharP K p] [PerfectRing K p] [CompleteSpace F] in
theorem imperfect (hp : Odd p) : ¬ PerfectRing (B g p) p := by
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  intro h
  exact no_split g hp (RingHom.id _) id (fun _ => rfl) (fun _ _ => rfl)

omit [CharP K p] [PerfectRing K p] [CompleteSpace F] [CharP F p] in
theorem tate [IsUltrametricDist F] (M : ℚ → Prop) : IsTateRing (disc g M) := by
  obtain ⟨w,hw,hlt⟩ := NormedField.exists_norm_lt_one K
  have hw0 : g.C w ≠ 0 := norm_pos_iff.mp (by rw [g.norm_C]; exact hw)
  refine (disc g M).isTateRing_of_isPseudoUniformizer (Units.mk0 _ hw0)
    (isPseudoUniformizer_iff_norm_lt_one.mpr ⟨hw0, by simpa⟩)
    ((poly g M).le_topologicalClosure (mem_C _ _ w)) ?_
  change (g.C w)⁻¹ ∈ _
  rw [← map_inv₀]
  exact (poly g M).le_topologicalClosure (mem_C _ _ _)

omit [CharP K p] [PerfectRing K p] [CompleteSpace F] [CharP F p] in
theorem uniform [IsUltrametricDist F] (M : ℚ → Prop) :
    letI := tate g M
    IsUniform (disc g M) := by
  let _ := tate g M
  obtain ⟨w,hw,hlt⟩ := NormedField.exists_norm_lt_one K
  have hw0 : g.C w ≠ 0 := norm_pos_iff.mp (by rw [g.norm_C]; exact hw)
  have hu : IsPseudoUniformizer (g.C w) :=
    isPseudoUniformizer_iff_norm_lt_one.mpr ⟨hw0, by simpa⟩
  refine isUniform_iff.mpr ?_
  exact ((disc g M).isBounded_preimage_subtype
    (IsUniform.isBounded_setOf_isPowerBounded (A := F))).subset fun z hz =>
    ((disc g M).isPowerBounded_coe_iff hu
      ((poly g M).le_topologicalClosure (mem_C g M w))).mpr hz

omit [CharP K p] [PerfectRing K p] in
theorem not_perfectoid [IsUltrametricDist F] (hp : Odd p) :
    letI := tate g (Allowed p)
    letI := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
    ¬ IsPerfectoidTateRing p (B g p) := by
  let _ := tate g (Allowed p)
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  intro h
  exact imperfect g hp (IsPerfectoidTateRing.perfectRing (p := p) (R := B g p))

/- Odd powers have the form U times a strictly positive even monomial. -/
omit [Fact p.Prime] in
theorem parity (hp : Odd p) (hx : Allowed p x) :
    Base p x ∨ ∃ q, 0 < q ∧ Base p q ∧ x = 1+q := by
  by_cases he : InGrid p (x/2)
  · exact .inl ⟨hx.2.1,he⟩
  have hl := hx.2.2.resolve_right he
  have hg := hx.1
  obtain ⟨k,n,hn⟩ := hg
  obtain ⟨a, ha⟩ := hp.pow (n := k)
  have ho : ¬ 2 ∣ n := by
    rintro ⟨m,hm⟩
    apply he
    refine ⟨k,m,?_⟩
    rw [div_mul_eq_mul_div, hn,hm]
    push_cast
    ring
  refine .inr ⟨x-1, by linarith, ⟨by linarith, k, (n-1)/2 - a, ?_⟩, by ring⟩
  have hh : n = 2*((n-1)/2)+1 := by omega
  have hq : ((p^k:ℕ):ℚ) = 2*a+1 := by rw [ha]; push_cast; rfl
  have hn' : (n:ℚ) = 2*(((n-1)/2:ℤ):ℚ)+1 := by exact_mod_cast hh
  rw [div_mul_eq_mul_div, sub_mul, hn]
  push_cast only [Int.cast_sub, Int.cast_natCast]
  linarith

section TestObjects

omit [CharP K p] [PerfectRing K p] [CompleteSpace F] [CharP F p]

def mono {p : ℕ} {q : ℚ} (hq : Allowed p q) : B g p := ⟨g.X q, disc_X g hq⟩

def even {p : ℕ} {q : ℚ} (hq : Base p q) : B g p := mono g (base_allowed hq)

omit [Fact p.Prime] in
theorem even_mem {q : ℚ} (hq : Base p q) : even g hq ∈ (i g p).range :=
  ⟨⟨g.X q, disc_X g hq⟩,rfl⟩

omit [Fact p.Prime] in
/-- A closed subring containing the base and the positive odd blocks is the whole ring. -/
theorem generate (hp : Odd p) (S : Subring (B g p)) (hc : IsClosed (S : Set (B g p)))
    (he : (i g p).range ≤ S)
    (ho : ∀ q, 0 < q → Base p q → ∀ h : Allowed p (1+q), mono g h ∈ S) :
    ∀ b : B g p, b ∈ S := by
  let R := S.map (B g p).subtype
  have hr : IsClosed (R : Set F) :=
    (poly g (Allowed p)).isClosed_topologicalClosure.isClosedMap_subtypeVal _ hc
  have hle : B g p ≤ R := by
    refine Subring.topologicalClosure_minimal _ (Subring.closure_le.mpr ?_) hr
    rintro _ (⟨c,rfl⟩|⟨q,hq,rfl⟩)
    · let a : A g p := ⟨g.C c,(poly g _).le_topologicalClosure (mem_C g _ _)⟩
      exact ⟨i g p a,he ⟨a,rfl⟩,rfl⟩
    · rcases parity hp hq with h | ⟨q,hpos,hq',rfl⟩
      · exact ⟨even g h,he (even_mem g h),rfl⟩
      · exact ⟨mono g hq,ho q hpos hq' hq,rfl⟩
  intro b
  obtain ⟨x,hx,heq⟩ := hle b.property
  exact (show x = b from Subtype.ext heq) ▸ hx

variable {E : Type*} [CommRing E]

/-- On any point over T = 0 the positive even exponents map to zero. -/
theorem zero_even [IsReduced E] (f : B g p →+* E) (hf : f (T g p) = 0)
    (q : ℚ) (hq : 0 < q) (he : Base p q) : f (even g he) = 0 := by
  obtain ⟨k,n,hn⟩ := he.2.degree (by positivity)
  have hp : 0 < (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero] at hn
    rw [Nat.cast_pow] at hn
    exact (ne_of_gt (by positivity)) hn
  have heq : (even g he) ^ (p^k) = T g p ^ n := by
    apply Subtype.ext
    change g.X q ^ (p^k) = g.X 2 ^ n
    rw [X_pow, X_pow]
    congr 1
    linarith
  apply IsNilpotent.eq_zero
  exact ⟨p^k,by rw [← map_pow,heq,map_pow,hf,zero_pow hn0]⟩

/-- No nilpotent odd part survives a map over the origin, even to nonreduced tests. -/
theorem zero_odd (f : B g p →+* E)
    (hf : ∀ q, 0 < q → ∀ h : Base p q, f (even g h) = 0)
    (q : ℚ) (hq : 0 < q) (he : Base p q) (h : Allowed p (1+q)) : f (mono g h) = 0 := by
  have hp : 1 < (p:ℚ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hpos : 0 < q / p := div_pos hq (by linarith)
  have hb : Base p (q/p) := ⟨hpos.le, by rw [div_right_comm]; exact he.2.divide⟩
  have hl := div_lt_self hq hp
  have hk : Allowed p (1+q-q/p) :=
    ⟨h.1.sub (base_allowed hb).1, by linarith, .inl (by linarith)⟩
  have H : mono g h = even g hb * mono g hk := by
    apply Subtype.ext
    change g.X _ = g.X _ * g.X _
    rw [← g.X_add,add_sub_cancel]
  rw [H,map_mul,hf _ hpos, zero_mul]

theorem TU_square (p : ℕ) : TU g p ^ 2 = T g p ^ 3 := by
  apply Subtype.ext
  change g.X 3 ^ 2 = g.X 2 ^ 3
  rw [X_pow, X_pow]
  norm_num

omit [Fact p.Prime] in
theorem recover_odd {q : ℚ} (hq : Base p q) (h : Allowed p (1+q)) :
    T g p * mono g h = TU g p * even g hq := by
  apply Subtype.ext
  change g.X 2 * g.X (1+q) = g.X 3 * g.X q
  rw [← g.X_add, ← g.X_add, ← add_assoc]
  norm_num

omit [Fact p.Prime] in
theorem recover_root (f : B g p →+* E) (ht : IsUnit (f (T g p))) :
    ∃ w : E, w ^ 2 = f (T g p) ∧ f (TU g p) = f (T g p) * w := by
  obtain ⟨w, hw⟩ := ht.dvd (a := f (TU g p))
  refine ⟨w, (ht.pow 2).mul_left_cancel ?_,hw⟩
  rw [← mul_pow, ← hw, ← map_pow, TU_square, map_pow, pow_succ]

variable [TopologicalSpace E] [T2Space E]

theorem origin_ext (hp : Odd p) {f u : B g p →+* E} (hf : Continuous f) (hu : Continuous u)
    (hb : ∀ a, f (i g p a) = u (i g p a))
    (h0 : ∀ q, 0 < q → ∀ h : Base p q, f (even g h) = 0) : f = u := by
  have he : (i g p).range ≤ f.eqLocus u := by
    rintro _ ⟨a,rfl⟩
    exact hb a
  have hu0 : ∀ q, 0 < q → ∀ h : Base p q, u (even g h) = 0 := by
    intro q hq h
    rw [← show f (even g h) = u (even g h) from he (even_mem g h), h0 _ hq]
  apply RingHom.ext
  refine generate g hp (f.eqLocus u) (isClosed_eq hf hu) he ?_
  intro q hq h h'
  exact (zero_odd g f h0 q hq h h').trans (zero_odd g u hu0 q hq h h').symm

omit [Fact p.Prime] in
theorem away_ext (hp : Odd p) {f u : B g p →+* E} (hf : Continuous f) (hu : Continuous u)
    (hb : ∀ a, f (i g p a) = u (i g p a))
    (ht : IsUnit (f (T g p))) (hw : f (TU g p) = u (TU g p)) : f = u := by
  have he : (i g p).range ≤ f.eqLocus u := by
    rintro _ ⟨a,rfl⟩
    exact hb a
  apply RingHom.ext
  refine generate g hp (f.eqLocus u) (isClosed_eq hf hu) he ?_
  intro q hq h h'
  have hT : f (T g p) = u (T g p) := he (even_mem g (base_two p))
  have hq' : f (even g h) = u (even g h) := he (even_mem g h)
  change f (mono g h') = u (mono g h')
  apply ht.mul_left_cancel
  rw [← map_mul,recover_odd g h h',map_mul,hw,hq',hT,←map_mul,←map_mul,recover_odd g h h']

end TestObjects

/- Frobenius has closed image in a complete field in characteristic p. -/
omit [CharP K p] [PerfectRing K p] [CompleteSpace F] [CharP F p] in
theorem closed_frobenius (H : Type*) [NormedField H] [CharP H p] [CompleteSpace H] :
    IsClosed ((frobenius H p).fieldRange : Set H) := by
  apply IsSeqClosed.isClosed
  intro v x hv hx
  choose y hy using fun n => RingHom.mem_fieldRange.mp (hv n)
  have hc : CauchySeq y := by
    refine Metric.cauchySeq_iff.mpr ?_
    intro ε hε
    obtain ⟨N,hN⟩ := Metric.cauchySeq_iff.mp hx.cauchySeq (ε^p) (pow_pos hε _)
    refine ⟨N, fun m hm n hn => ?_⟩
    have h := hN m hm n hn
    rw [← hy m, ← hy n, dist_eq_norm, ← map_sub, frobenius_def, norm_pow] at h
    rw [dist_eq_norm, ←pow_lt_pow_iff_left₀ (norm_nonneg _) hε.le
      (Fact.out : p.Prime).ne_zero]
    exact h
  obtain ⟨u,hu⟩ := cauchySeq_tendsto_of_complete hc
  refine RingHom.mem_fieldRange.mpr ⟨u, ?_⟩
  have he : v = fun n => y n ^ p := funext fun n => (hy n).symm
  rw [he] at hx
  exact tendsto_nhds_unique (hu.pow p) hx

/-- Every continuous image in a complete valued field is made of p-th powers.
In particular its completed residue field is perfect, with no classification
of the points of the spectrum. -/
theorem image_has_roots (hp : Odd p) {H : Type*} [NormedField H] [CharP H p]
    [CompleteSpace H] (f : B g p →+* H) (hf : Continuous f) (b : B g p) :
    ∃ y : H, y ^ p = f b := by
  by_cases ht : f (T g p) = 0
  · let L := (frobenius H p).fieldRange
    let S := L.toSubring.comap f
    have hc : IsClosed (S : Set (B g p)) := (closed_frobenius H).preimage hf
    have he : (i g p).range ≤ S := by
      rintro _ ⟨a,rfl⟩
      have := base_perfect g p
      have : CharP (A g p) p :=
        ((A g p).subtype.charP_iff (A g p).subtype_injective p).mpr inferInstance
      obtain ⟨y,hy⟩ := surjective_frobenius (A g p) p a
      rw [frobenius_def] at hy
      change f (i g p a) ∈ L
      refine RingHom.mem_fieldRange.mpr ⟨f (i g p y),?_⟩
      rw [frobenius_def,← map_pow,← map_pow,hy]
    have h : f b ∈ L := by
      refine generate g hp S hc he ?_ b
      intro q hq h h'
      change f (mono g h') ∈ L
      rw [zero_odd g f (zero_even g f ht) q hq h h']
      exact L.zero_mem
    exact RingHom.mem_fieldRange.mp h
  exact roots_away g f (isUnit_iff_ne_zero.mpr ht) b

theorem perfect_residue (hp : Odd p) {H : Type*} [NormedField H] [CharP H p]
    [CompleteSpace H] (f : B g p →+* H) (hf : Continuous f)
    (hd : Dense (Subfield.closure (Set.range f) : Set H)) : PerfectRing H p := by
  apply PerfectRing.ofSurjective
  intro x
  have he : Subfield.closure (Set.range f) ≤ (frobenius H p).fieldRange := by
    apply Subfield.closure_le.mpr
    rintro _ ⟨b,rfl⟩
    exact RingHom.mem_fieldRange.mpr (image_has_roots g hp f hf b)
  exact RingHom.mem_fieldRange.mp (closure_minimal he (closed_frobenius H) (hd x))

/- Multiplication by T takes D to B and is continuous for the Gauss norms. -/
def timesT (p : ℕ) (d : D g p) : B g p := ⟨g.X 2 * d, conductor g p d.property⟩

omit [CharP K p] [PerfectRing K p] [CompleteSpace F] [CharP F p] [Fact p.Prime] in
theorem factor {E : Type*} [CommRing E] [TopologicalSpace E] [IsTopologicalRing E]
    (f : B g p →+* E) (hf : Continuous f) (ht : IsUnit (f (T g p))) :
    ∃ ψ : D g p →+* E, Continuous ψ ∧ ψ.comp (Subring.inclusion (le_BD g p)) = f := by
  let v := fun d => (↑ht.unit⁻¹ : E) * f (timesT g p d)
  have h (d : D g p) : f (T g p) * v d = f (timesT g p d) := by
    dsimp [v]
    rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]
  have hc : Continuous (timesT g p) :=
    (continuous_const.mul continuous_subtypeVal).subtype_mk _
  have hv : Continuous v := continuous_const.mul (hf.comp hc)
  let ψ : D g p →+* E := {
    toFun := v
    map_zero' := by
      apply ht.mul_left_cancel
      rw [h,mul_zero,show timesT g p 0 = 0 from Subtype.ext (mul_zero _),map_zero]
    map_one' := by
      apply ht.mul_left_cancel
      rw [h,mul_one,show timesT g p 1 = T g p from Subtype.ext (mul_one _)]
    map_add' := by
      intro a b
      apply ht.mul_left_cancel
      rw [h,mul_add,h,h,←map_add]
      exact congrArg f (Subtype.ext (mul_add _ _ _))
    map_mul' := by
      intro a b
      apply ht.mul_left_cancel
      apply ht.mul_left_cancel
      rw [h, ← mul_assoc _ (v a), h, mul_left_comm _ _ (v b), h, ←map_mul,←map_mul]
      apply congrArg f
      apply Subtype.ext
      change g.X 2 * (g.X 2 * ((a:F)*(b:F))) =
        g.X 2 * (a:F) * (g.X 2 * (b:F))
      ring }
  refine ⟨ψ,hv, RingHom.ext ?_⟩
  intro b
  apply ht.mul_left_cancel
  change f (T g p) * v _ = _
  rw [h, ← map_mul]
  rfl

/-- Every actual completed rational chart on which T becomes invertible is
perfectoid. In particular this applies to all annular charts |w| ≤ |T|. -/
theorem perfectoid_away [IsUltrametricDist F] (c : RationalChart (B g p))
    (P : PairOfDefinition (B g p)) (ht : IsUnit (c.ι P (T g p))) :
    letI := tate g (Allowed p)
    c.Perfectoid P p := by
  let _ := tate g (Allowed p)
  let _ := tate g (Full p)
  let _ := (poly g (Full p)).isClosed_topologicalClosure.completeSpace_coe
  have : CharP (D g p) p :=
    ((D g p).subtype.charP_iff (D g p).subtype_injective p).mpr inferInstance
  have := full_perfect g p
  obtain ⟨ψ,hψ,h⟩ := factor g (c.ι P) (c.continuous_ι P) ht
  have hι : Isometry (Subring.inclusion (le_BD g p)) := Isometry.of_dist_eq fun _ _ => rfl
  exact c.perfectoid_of_factor P p _ hι.continuous ψ hψ h

/-- A common statement of the analytic and algebraic consequences proved here.
Stable uniformity and the full adic fibre product are separate issues. -/
def GaussExample (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ (R : Type) (_ : NormedCommRing R) (_ : IsDomain R) (_ : CharP R p)
    (_ : IsUltrametricDist R) (_ : CompleteSpace R) (_ : IsTateRing R)
    (S : Type) (_ : NormedCommRing S) (_ : IsDomain S) (_ : CharP S p)
    (_ : IsUltrametricDist S) (_ : CompleteSpace S) (_ : IsTateRing S)
    (j : R →+* S) (t : R),
    IsPerfectoidTateRing p R ∧ Isometry j ∧ t ≠ 0 ∧ IsUniform S ∧
    (¬ IsPerfectoidTateRing p S) ∧
    (∀ (c : RationalChart S) (P : PairOfDefinition S),
      IsUnit (c.ι P (j t)) → c.Perfectoid P p) ∧
    (∀ (H : Type) [NormedField H] [CompleteSpace H] [CharP H p] (f : S →+* H),
      Continuous f → Dense (Subfield.closure (Set.range f) : Set H) → PerfectRing H p) ∧
    (∀ (E : Type) [CommRing E] [CharP E p] [PerfectRing E p] (f : S →+* E) (s : E → S),
      (∀ b, s (f b) = b) → (∀ b y, s (f b * y) = b * s y) → False)

theorem gauss_example (p : ℕ) (h : p.Prime) (hne : p ≠ 2) :
    letI : Fact p.Prime := ⟨h⟩
    GaussExample p := by
  have : Fact p.Prime := ⟨h⟩
  have hp := h.odd_of_ne_two hne
  obtain ⟨K,_,_,_,_⟩ := exists_scalar_field p
  obtain ⟨F,_,_,_,⟨g⟩⟩ := GaussMap.exists_complete K ℚ
  have : CharP F p := charP_of_injective_ringHom g.C.injective p
  have : CharP (B g p) p :=
    ((B g p).subtype.charP_iff (B g p).subtype_injective p).mpr inferInstance
  have : CharP (A g p) p :=
    ((A g p).subtype.charP_iff (A g p).subtype_injective p).mpr inferInstance
  let _ := tate g (Base p)
  let _ := tate g (Allowed p)
  let _ := (poly g (Base p)).isClosed_topologicalClosure.completeSpace_coe
  let _ := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  have := base_perfect g p
  let t : A g p := ⟨g.X 2,disc_X g (base_two p)⟩
  refine ⟨A g p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, B g p, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, i g p, t, IsPerfectoidTateRing.of_perfectRing, Isometry.of_dist_eq (fun _ _ => rfl),
    ?_, uniform g _, not_perfectoid g hp, ?_, ?_, ?_⟩
  · exact fun ht => T_ne_zero g p ((congrArg (i g p) ht).trans (map_zero _))
  · exact fun c P ht => perfectoid_away g c P ht
  · exact fun H _ _ _ f hf hd => perfect_residue g hp f hf hd
  · exact fun E _ _ _ f s hl hm => no_split g hp f s hl hm

theorem gauss_example_three : GaussExample 3 := gauss_example 3 Nat.prime_three (by decide)

end
end LocalPerfectoid.Fibres
