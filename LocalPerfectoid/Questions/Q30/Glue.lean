module

public import LocalPerfectoid.Questions.Q30.Principal

/-!
# Restriction and gluing for the interval graphs

At a cut, first glue each ordinary coefficient. The two endpoint bounds
make the resulting family null. The left interval has the same free
coordinates as the whole interval, so it suffices that its tests reflect
the global derivative equations. Density on a rational singleton
reduces to ordinary density and approximation of the free variables.
Surjectivity of the difference map enters when assembling a `Patching.Cut`.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Graph

open Filter Topology ZeroAtInftyContinuousMap
open scoped ZeroAtInfty
local instance : TopologicalSpace (Finset ℕ) := ⊥
local instance : DiscreteTopology (Finset ℕ) := ⟨rfl⟩

variable {A B C D : Type} [NormedCommRing A] [NormedCommRing B]
    [NormedCommRing C] [NormedCommRing D] [IsUltrametricDist A] [IsUltrametricDist B]
    [IsUltrametricDist C] [IsUltrametricDist D]

namespace Ambient

/-- Apply a continuous ring homomorphism to all coefficients. -/
def map (f : A →+* B) (hf : Continuous f) : Ambient A →+* Ambient B where
  toFun x := show Family B from
    { toFun := fun s ↦ f (coeff x s)
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        have h := (hf.tendsto 0).comp (zero_at_infty x.family)
        rw [map_zero] at h
        exact h }
  map_zero' := by ext s; exact map_zero f
  map_one' := by
    ext s
    change f (coeff 1 s) = coeff 1 s
    by_cases h : s = ∅ <;> simp [h]
  map_add' x y := by ext s; exact map_add f (coeff x s) (coeff y s)
  map_mul' x y := by
    ext s
    change f (coeff (x * y) s) = ∑ t ∈ s.powerset, f (coeff x t) * f (coeff y (s \ t))
    rw [coeff_mul, map_sum]
    simp only [map_mul]

@[simp] theorem coeff_map (f : A →+* B) (hf : Continuous f) (x : Ambient A)
    (s : Finset ℕ) : coeff (map f hf x) s = f (coeff x s) := rfl

@[simp] theorem map_id :
    map (RingHom.id A) continuous_id = RingHom.id (Ambient A) := by
  apply RingHom.ext
  intro x
  ext s
  rfl

theorem map_comp (g : B →+* C) (hg : Continuous g) (f : A →+* B) (hf : Continuous f) :
    map (g.comp f) (hg.comp hf) = (map g hg).comp (map f hf) := by
  apply RingHom.ext
  intro x
  ext s
  rfl

theorem map_injective {f : A →+* B} {hf : Continuous f} (hi : Function.Injective f) :
    Function.Injective (map f hf) := by
  intro x y h
  ext s
  exact hi (congrArg (fun z ↦ coeff z s) h)

/-- Continuity is sufficient even if no Lipschitz constant is supplied. -/
theorem continuous_map (f : A →+* B) (hf : Continuous f) : Continuous (map f hf) := by
  apply Metric.continuous_iff.mpr
  intro x ε he
  obtain ⟨δ, hd, h⟩ := Metric.continuous_iff.mp hf 0 (ε / 2) (half_pos he)
  refine ⟨δ, hd, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy
  rw [dist_eq_norm, ← map_sub]
  apply lt_of_le_of_lt _ (half_lt_self he)
  apply norm_le
  intro s
  rw [coeff_map]
  have hs := h _ (show dist (coeff (y - x) s) 0 < δ by
    rw [dist_zero_right]; exact (coeff_le _ _).trans_lt hy)
  rw [map_zero, dist_zero_right] at hs
  exact hs.le

theorem norm_map_le {f : A →+* B} {hf : Continuous f}
    (h : ∀ x, ‖f x‖ ≤ ‖x‖) (x : Ambient A) : ‖map f hf x‖ ≤ ‖x‖ :=
  norm_le _ fun s ↦ (h _).trans (coeff_le x s)

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    {hl : Continuous l} {hr : Continuous r} {hp : Continuous p} {hq : Continuous q}

theorem norm_eq_max (hn : ∀ a, ‖a‖ = max ‖l a‖ ‖r a‖) (x : Ambient A) :
    ‖x‖ = max ‖map l hl x‖ ‖map r hr x‖ := by
  apply le_antisymm
  · apply norm_le
    intro s
    rw [hn]
    exact max_le_max (coeff_le (map l hl x) s) (coeff_le (map r hr x) s)
  exact max_le (norm_map_le (fun a ↦ (le_max_left _ _).trans_eq (hn a).symm) x)
    (norm_map_le (fun a ↦ (le_max_right _ _).trans_eq (hn a).symm) x)

theorem commutes (h : ∀ a, p (l a) = q (r a)) (x : Ambient A) :
    map p hp (map l hl x) = map q hq (map r hr x) := by
  ext s
  exact h _

/-- Glue each coefficient separately. For every positive threshold the
exceptional set is contained in the union of the two finite exceptional
sets on the sides. -/
theorem glue (hn : ∀ a, ‖a‖ = max ‖l a‖ ‖r a‖)
    (hg : ∀ b c, p b = q c → ∃ a, l a = b ∧ r a = c)
    (b : Ambient B) (c : Ambient C) (h : map p hp b = map q hq c) :
    ∃ a, map l hl a = b ∧ map r hr a = c := by
  choose f h₁ h₂ using fun s ↦ hg (coeff b s) (coeff c s) (congrArg (fun z ↦ coeff z s) h)
  let x : Family A :=
    { toFun := f
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite, Metric.tendsto_nhds]
        intro ε he
        rw [eventually_cofinite]
        apply ((finite_large b.family he).union (finite_large c.family he)).subset
        intro s hs
        by_contra hn'
        apply hs
        rw [dist_zero_right, hn, h₁, h₂]
        exact max_lt (not_not.mp (fun h ↦ hn' (.inl h))) (not_not.mp (fun h ↦ hn' (.inr h))) }
  exact ⟨x, ext h₁, ext h₂⟩

end Ambient

namespace Interval

variable {G : Tests A} {H : Tests B} {K : Tests C} {L : Tests D}
    {F E U V : Finset ℕ}

/-- A continuous ordinary restriction is compatible with the interval
constraints if free indices remain free and all surviving equations
are preserved. -/
structure Respects (G : Tests A) (F : Finset ℕ) (H : Tests B) (E : Finset ℕ)
    (f : A →+* B) : Prop where
  cont : Continuous f
  free : F ⊆ E
  equation : ∀ i ∉ E, ∀ a b : A, G.res i b = G.d i a → H.res i (f b) = H.d i (f a)

namespace Respects
variable {f : A →+* B} {g : B →+* C}

omit [IsUltrametricDist A] in
theorem identity (G : Tests A) (F : Finset ℕ) : Respects G F G F (RingHom.id A) :=
  ⟨continuous_id, Finset.Subset.refl _, fun _ _ _ _ h ↦ h⟩

omit [IsUltrametricDist A] [IsUltrametricDist B] [IsUltrametricDist C] in
theorem comp (hg : Respects H E K U g) (hf : Respects G F H E f) :
    Respects G F K U (g.comp f) :=
  ⟨hg.cont.comp hf.cont, hf.free.trans hg.free, fun i hi a b h ↦
    hg.equation i hi _ _ (hf.equation i (fun t ↦ hi (hg.free t)) a b h)⟩

/-- Restrict an element of the actual constrained ring. -/
def restrict (hf : Respects G F H E f) : ring G F →+* ring H E :=
  ((Ambient.map f hf.cont).comp (ring G F).subtype).codRestrict _ fun x i hi s hs ↦
    hf.equation i hi _ _ (x.property i (fun t ↦ hi (hf.free t)) s hs)

@[simp] theorem coeff_restrict (hf : Respects G F H E f) (x : ring G F) (s : Finset ℕ) :
    Ambient.coeff (hf.restrict x).val s = f (Ambient.coeff x.val s) := rfl

theorem continuous (hf : Respects G F H E f) : Continuous hf.restrict :=
  ((Ambient.continuous_map f hf.cont).comp continuous_subtypeVal).subtype_mk _

theorem norm_le (hf : Respects G F H E f) (hn : ∀ x, ‖f x‖ ≤ ‖x‖) (x : ring G F) :
    ‖hf.restrict x‖ ≤ ‖x‖ :=
  Ambient.norm_map_le (hf := hf.cont) hn x.val

theorem injective (hf : Respects G F H E f) (hi : Function.Injective f) :
    Function.Injective hf.restrict := by
  intro x y h
  exact Subtype.ext (Ambient.map_injective (hf := hf.cont) hi (congrArg Subtype.val h))

theorem restrict_comp (hg : Respects H E K U g) (hf : Respects G F H E f) :
    (hg.comp hf).restrict = hg.restrict.comp hf.restrict := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  ext s
  rfl

@[simp] theorem restrict_id (G : Tests A) (F : Finset ℕ) :
    (identity G F).restrict = RingHom.id (ring G F) := by
  apply RingHom.ext
  intro x
  apply Subtype.ext
  ext s
  rfl

end Respects

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}
    (hl : Respects G F H F l) (hr : Respects G F K U r)
    (hp : Respects H F L V p) (hq : Respects K U L V q)

theorem norm_eq_max (hn : ∀ a, ‖a‖ = max ‖l a‖ ‖r a‖) (x : ring G F) :
    ‖x‖ = max ‖hl.restrict x‖ ‖hr.restrict x‖ :=
  Ambient.norm_eq_max (hl := hl.cont) (hr := hr.cont) hn x.val

/-- Restriction to both sides is isometric for the sup norm. -/
theorem isometry (hn : ∀ a, ‖a‖ = max ‖l a‖ ‖r a‖) :
    Isometry (fun x ↦ (hl.restrict x, hr.restrict x)) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [dist_eq_norm, dist_eq_norm, Prod.norm_def]
  change max ‖hl.restrict x - hl.restrict y‖ ‖hr.restrict x - hr.restrict y‖ = _
  rw [← map_sub, ← map_sub, norm_eq_max hl hr hn (x - y)]

theorem commutes (hc : ∀ a, p (l a) = q (r a)) (x : ring G F) :
    hp.restrict (hl.restrict x) = hq.restrict (hr.restrict x) :=
  Subtype.ext (Ambient.commutes (hl := hl.cont) (hr := hr.cont)
    (hp := hp.cont) (hq := hq.cont) hc x.val)

/-- Matching interval sections glue under the ordinary matching
hypothesis. Derivative equations on the left detect every global
equation because no coordinate has become free there. -/
theorem glue (hn : ∀ a, ‖a‖ = max ‖l a‖ ‖r a‖)
    (hg : ∀ b c, p b = q c → ∃ a, l a = b ∧ r a = c)
    (href : ∀ i ∉ F, ∀ a b, H.res i (l b) = H.d i (l a) → G.res i b = G.d i a)
    (b : ring H F) (c : ring K U) (h : hp.restrict b = hq.restrict c) :
    ∃ a, hl.restrict a = b ∧ hr.restrict a = c := by
  obtain ⟨x, hx, hy⟩ := Ambient.glue (hl := hl.cont) (hr := hr.cont)
    (hp := hp.cont) (hq := hq.cont) hn hg b.val c.val (congrArg Subtype.val h)
  have hm : x ∈ ring G F := by
    intro i hi s hs
    apply href i hi
    change H.res i (Ambient.coeff (Ambient.map l hl.cont x) (insert i s)) =
      H.d i (Ambient.coeff (Ambient.map l hl.cont x) s)
    rw [hx]
    exact b.property i hi s hs
  exact ⟨⟨x, hm⟩, Subtype.ext hx, Subtype.ext hy⟩

/-- Of the four assertions of a cut, three lift coefficientwise.
The difference map requires the separate uniform correction estimate. -/
theorem cut (hn : ∀ a, ‖a‖ = max ‖l a‖ ‖r a‖) (hc : ∀ a, p (l a) = q (r a))
    (hg : ∀ b c, p b = q c → ∃ a, l a = b ∧ r a = c)
    (href : ∀ i ∉ F, ∀ a b, H.res i (l b) = H.d i (l a) → G.res i b = G.d i a)
    (hd : ∀ d, ∃ b c, hp.restrict b - hq.restrict c = d) :
    Patching.Cut hl.restrict hr.restrict hp.restrict hq.restrict where
  comm := commutes hl hr hp hq hc
  sep _ _ h₁ h₂ := (isometry hl hr hn).injective (Prod.ext h₁ h₂)
  glue := glue hl hr hp hq hn hg href
  diff := hd

/-- The lift of an ordinary element killed by all active derivations. -/
def horizontal (G : Tests A) (F : Finset ℕ) (a : A)
    (ha : ∀ i ∉ F, G.d i a = 0) : ring G F :=
  embed G F (pure a (by
    intro i
    change (if i ∈ F then 0 else G.d i) a = (0 : G.S i)
    by_cases hi : i ∈ F
    · rw [ite_eq_left hi]; rfl
    rw [ite_eq_right hi, ha i hi]))

@[simp] theorem coeff_horizontal (a : A) (ha : ∀ i ∉ F, G.d i a = 0) (s : Finset ℕ) :
    Ambient.coeff (horizontal G F a ha).val s = if s = ∅ then a else 0 := by
  change (if s = ∅ then a else if s = {0} then 0 else 0) = _
  simp

theorem coeff_horizontal_mul (a : A) (ha : ∀ i ∉ F, G.d i a = 0)
    (x : ring G F) (s : Finset ℕ) :
    Ambient.coeff (horizontal G F a ha * x).val s = a * Ambient.coeff x.val s := by
  change Ambient.coeff ((horizontal G F a ha).val * x.val) s = _
  simp [Ambient.coeff_mul, ite_mul]

theorem coeff_horizontal_pow_mul (a : A) (ha : ∀ i ∉ F, G.d i a = 0)
    (x : ring G F) (s : Finset ℕ) (n : ℕ) :
    Ambient.coeff (horizontal G F a ha ^ n * x).val s = a ^ n * Ambient.coeff x.val s := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_assoc, coeff_horizontal_mul, ih, ← mul_assoc, ← pow_succ']

/-- The endpoint shift used in the proof of noetherianity works on the
graph with exactly the same decay constant as on ordinary coefficients. -/
theorem Respects.endpoint {f : A →+* B} (hf : Respects G F H E f)
    (hd : DenseRange hf.restrict) (hn : ∀ x, ‖f x‖ ≤ ‖x‖)
    (u v : A) (hu : ∀ i ∉ F, G.d i u = 0) (hv : ∀ i ∉ F, G.d i v = 0)
    (he : v * u = 1) (hb : ‖f v‖ ≤ 1) (c : ℝ) (hc : 0 ≤ c) (hc' : c < 1)
    (decay : ∀ x : A, ∀ n : ℕ, ‖u ^ n * x‖ ≤ max ‖f x‖ (c ^ n * ‖x‖)) :
    Patching.Endpoint hf.restrict := by
  apply Patching.endpoint_of_decay _ hd (hf.norm_le hn) (horizontal G F u hu)
    (horizontal G F v hv) _ _ c hc hc'
  · intro x n
    apply Ambient.norm_le (horizontal G F u hu ^ n * x).val
    intro s
    rw [coeff_horizontal_pow_mul]
    exact (decay _ _).trans (max_le_max (Ambient.coeff_le (hf.restrict x).val s)
      (mul_le_mul_of_nonneg_left (Ambient.coeff_le x.val s) (pow_nonneg hc n)))
  · apply Subtype.ext
    apply Ambient.ext
    intro s
    rw [coeff_horizontal_mul, coeff_horizontal]
    change _ = Ambient.coeff (1 : Ambient A) s
    by_cases h : s = ∅ <;> simp [h, he]
  · apply Ambient.norm_le (hf.restrict (horizontal G F v hv)).val
    intro s
    by_cases h : s = ∅
    · simpa only [coeff_restrict, coeff_horizontal, ite_eq_left h] using hb
    rw [coeff_restrict, coeff_horizontal, ite_eq_right h, map_zero, norm_zero]
    exact zero_le_one

/-! ## Reducing density on a cut to ordinary density and free monomials -/

@[simp] theorem coeff_epsilon (G : Tests A) (F : Finset ℕ) (J : F.powerset)
    (s : Finset ℕ) : Ambient.coeff (epsilon G F J).val s = if s = J.val then 1 else 0 := rfl

def emptyIndex (F : Finset ℕ) : F.powerset :=
  ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩

@[simp] theorem epsilon_empty (G : Tests A) (F : Finset ℕ) :
    epsilon G F (emptyIndex F) = 1 := by
  apply Subtype.ext
  apply Ambient.ext
  intro s
  exact (coeff_epsilon _ _ _ _).trans (Ambient.coeff_one s).symm

def joinIndex (J K : F.powerset) : F.powerset :=
  ⟨J.val ∪ K.val, Finset.mem_powerset.mpr (Finset.union_subset
    (Finset.mem_powerset.mp J.property) (Finset.mem_powerset.mp K.property))⟩

theorem mul_epsilon (G : Tests A) (J K : F.powerset) :
    epsilon G F J * epsilon G F K =
      if Disjoint J.val K.val then epsilon G F (joinIndex J K) else 0 := by
  apply Subtype.ext
  apply Ambient.ext
  intro s
  rw [epsilon_mul, coeff_epsilon]
  by_cases h : J.val ⊆ s
  · rw [ite_eq_left h]
    by_cases he : s \ J.val = K.val
    · have hd : Disjoint J.val K.val := by
        rw [← he]
        exact Finset.disjoint_left.mpr fun _ hJ hs ↦ (Finset.mem_sdiff.mp hs).2 hJ
      have ht : (joinIndex J K).val = s := by
        change J.val ∪ K.val = _
        rw [← he, Finset.union_sdiff_of_subset h]
      rw [ite_eq_left he, ite_eq_left hd, coeff_epsilon, ht, ite_eq_left rfl]
    rw [ite_eq_right he]
    split
    next hd =>
      have ht : s ≠ (joinIndex J K).val :=
        fun hs ↦ he (hs ▸ Finset.union_sdiff_cancel_left hd)
      rw [coeff_epsilon, ite_eq_right ht]
    · rfl
  rw [ite_eq_right h]
  split
  · have ht : s ≠ (joinIndex J K).val := fun hs ↦ h (hs ▸ Finset.subset_union_left)
    rw [coeff_epsilon, ite_eq_right ht]
  · rfl

theorem epsilon_mul_le (J : F.powerset) (x : ring G F) :
    ‖epsilon G F J * x‖ ≤ ‖x‖ := by
  apply Ambient.norm_le (epsilon G F J * x).val
  intro s
  rw [epsilon_mul]
  split
  · exact Ambient.coeff_le x.val _
  rw [norm_zero]
  exact norm_nonneg _

/-- On an overlap all active derivatives are contractive. In this case
the graph with free coordinates discarded has the ordinary scalar norm. -/
theorem mute_norm (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (x : RingOf (mute G F)) : ‖x‖ = ‖scalar (mute G F) x‖ := by
  refine le_antisymm ?_ (at_le ∅ x)
  apply bound (vec x)
  intro s
  change ‖atSet s x‖ ≤ _
  induction s using Finset.induction_on with
  | empty => exact le_rfl
  | @insert i s hi ih =>
    have h := test x i s hi
    change G.res i (atSet (insert i s) x) = (if i ∈ F then 0 else G.d i) (atSet s x) at h
    by_cases he : i ∈ F
    · rw [ite_eq_left he] at h
      have hz : atSet (insert i s) x = 0 :=
        G.inj i (h.trans (map_zero _).symm)
      rw [hz, norm_zero]
      exact norm_nonneg _
    rw [ite_eq_right he] at h
    exact (hc i he _ _ h).trans ih

theorem embed_retract_dist
    (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖) (x y : ring G F) :
    dist (embed G F (retract G F x)) (embed G F (retract G F y)) =
      dist (Ambient.coeff x.val ∅) (Ambient.coeff y.val ∅) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  change ‖retract G F x - retract G F y‖ = _
  rw [mute_norm hc, map_sub]
  exact congrArg norm (congrArg₂ (· - ·) (part_empty x) (part_empty y))

/-- A closed subring which contains the free monomials and has dense
ordinary image is the entire overlap. Descending induction is necessary
because ordinary lifts can have unwanted free coefficients. -/
theorem mem_of_dense_scalar (S : Subring ↥(ring G F)) (hS : IsClosed (S : Set ↥(ring G F)))
    (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (he : ∀ J : F.powerset, epsilon G F J ∈ S)
    (hd : ∀ x : A, ∀ δ > 0, ∃ z ∈ S, dist x (Ambient.coeff z.val ∅) < δ)
    (x : ring G F) : x ∈ S := by
  classical
  suffices h : ∀ n : ℕ, ∀ J : F.powerset, F.card < J.val.card + n →
      ∀ y : ring G F, epsilon G F J * y ∈ S by
    simpa using h (F.card + 1) (emptyIndex F) (by omega) x
  intro n
  induction n with
  | zero =>
    intro J hJ
    have := Finset.card_le_card (Finset.mem_powerset.mp J.property)
    omega
  | succ n ih =>
    intro J hJ
    have tail (y : ring G F) :
        epsilon G F J * y - epsilon G F J * embed G F (retract G F y) ∈ S := by
      let v (K : F.powerset) :=
        epsilon G F K * embed G F (part y K (Finset.mem_powerset.mp K.property))
      have hs : ∑ K ∈ Finset.univ.erase (emptyIndex F), v K =
          y - embed G F (retract G F y) := by
        apply eq_sub_iff_add_eq.mpr
        have h := Finset.sum_erase_add Finset.univ v (Finset.mem_univ (emptyIndex F))
        have hv : v (emptyIndex F) = embed G F (retract G F y) := by
          unfold v
          rw [epsilon_empty, one_mul]
          rfl
        rw [hv] at h
        exact h.trans (expansion y)
      rw [← mul_sub, ← hs, Finset.mul_sum]
      apply S.sum_mem
      intro K hK
      unfold v
      rw [← mul_assoc, mul_epsilon]
      split
      next hdis =>
        have hpos : 0 < K.val.card := Finset.card_pos.mpr
          (Finset.ne_empty_iff_nonempty.mp (fun h ↦
            (Finset.mem_erase.mp hK).1 (Subtype.ext h)))
        apply ih (joinIndex J K)
        change F.card < (J.val ∪ K.val).card + n
        rw [Finset.card_union_of_disjoint hdis]
        omega
      rw [zero_mul]
      exact S.zero_mem
    intro y
    have hr : epsilon G F J * embed G F (retract G F y) ∈ S := by
      change _ ∈ (S : Set ↥(ring G F))
      rw [← hS.closure_eq]
      apply Metric.mem_closure_iff.mpr
      intro δ hδ
      obtain ⟨z, hz, hclose⟩ := hd (Ambient.coeff y.val ∅) δ hδ
      refine ⟨epsilon G F J * embed G F (retract G F z), ?_, ?_⟩
      · have hm := S.sub_mem (S.mul_mem (he J) hz) (tail z)
        rw [sub_sub_cancel] at hm
        exact hm
      · rw [dist_eq_norm, ← mul_sub]
        refine (epsilon_mul_le J _).trans_lt ?_
        rw [← dist_eq_norm, embed_retract_dist hc]
        exact hclose
    simpa only [sub_add_cancel] using S.add_mem (tail y) hr

/-- Density test for restriction to a rational singleton. The scalar
condition concerns ordinary coefficients alone. -/
theorem dense_of_scalar {T : Type} [CommRing T] (f : T →+* ring G F)
    (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (he : ∀ J : F.powerset, epsilon G F J ∈ closure (Set.range f))
    (hd : DenseRange (fun t ↦ Ambient.coeff (f t).val ∅)) :
    DenseRange f := by
  intro x
  refine mem_of_dense_scalar f.range.topologicalClosure f.range.isClosed_topologicalClosure
    hc he ?_ x
  intro a δ hδ
  obtain ⟨t, ht⟩ := hd.exists_dist_lt a hδ
  exact ⟨f t, f.range.le_topologicalClosure ⟨t, rfl⟩, ht⟩

/-- The individual square-zero variables generate all free monomials
in the closed image. -/
theorem dense_of_singletons {T : Type} [CommRing T] (f : T →+* ring G F)
    (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (he : ∀ i, ∀ hi : i ∈ F, epsilon G F ⟨{i}, Finset.mem_powerset.mpr
      (Finset.singleton_subset_iff.mpr hi)⟩ ∈ closure (Set.range f))
    (hd : DenseRange (fun t ↦ Ambient.coeff (f t).val ∅)) : DenseRange f := by
  let S := f.range.topologicalClosure
  refine dense_of_scalar f hc ?_ hd
  rintro ⟨J, hJ⟩
  change epsilon G F ⟨J, hJ⟩ ∈ S
  induction J using Finset.induction_on with
  | empty =>
    change epsilon G F (emptyIndex F) ∈ S
    rw [epsilon_empty]
    exact S.one_mem
  | @insert i J hi ih =>
    have h := Finset.mem_powerset.mp hJ
    have hi' := h (Finset.mem_insert_self i J)
    have hJ' := Finset.mem_powerset.mpr ((Finset.subset_insert i J).trans h)
    let u : F.powerset :=
      ⟨{i}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi')⟩
    let v : F.powerset := ⟨J, hJ'⟩
    have hdj : Disjoint u.val v.val := Finset.disjoint_singleton_left.mpr hi
    have hm := S.mul_mem (show epsilon G F u ∈ S from he i hi') (ih hJ')
    rw [mul_epsilon, ite_eq_left hdj] at hm
    have hv : joinIndex u v = ⟨insert i J, hJ⟩ := by
      apply Subtype.ext
      change {i} ∪ J = insert i J
      simp
    rw [← hv]
    exact hm

/-- With contractive active derivatives, the norm can be tested on
just the finitely many free coefficients. -/
theorem norm_le_of_free
    (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (x : ring G F) {C : ℝ} (h : ∀ s ⊆ F, ‖Ambient.coeff x.val s‖ ≤ C) : ‖x‖ ≤ C := by
  apply Ambient.norm_le x.val
  intro s
  induction s using Finset.strongInduction with
  | _ s ih =>
    by_cases hs : s ⊆ F
    · exact h s hs
    obtain ⟨i, hi, hi'⟩ := Finset.not_subset.mp hs
    have he := x.property i hi' (s.erase i) (Finset.notMem_erase _ _)
    rw [Finset.insert_erase hi] at he
    exact (hc i hi' _ _ he).trans (ih _ (Finset.erase_ssubset hi))

/-- Multiplication by any free monomial preserves the norm on the
summand with free coordinates turned off. -/
theorem norm_epsilon_mul_embed
    (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (J : F.powerset) (x : RingOf (mute G F)) :
    ‖epsilon G F J * embed G F x‖ = ‖x‖ := by
  apply le_antisymm (epsilon_mul_le J (embed G F x))
  refine le_trans ?_ (Ambient.coeff_le (epsilon G F J * embed G F x).val J.val)
  rw [epsilon_mul, ite_eq_left (Finset.Subset.refl _), Finset.sdiff_self]
  exact (mute_norm hc x).le

/-- Sufficient estimates for density. For each free index one needs
a lift with the prescribed nonempty free coefficients and arbitrarily
small ordinary value. No bounds on the lift in its source ring occur. -/
theorem dense_of_jets {T : Type} [CommRing T] (f : T →+* ring G F)
    (hc : ∀ i ∉ F, ∀ a b, G.res i b = G.d i a → ‖b‖ ≤ ‖a‖)
    (he : ∀ i ∈ F, ∀ δ > 0, ∃ t : T, ‖Ambient.coeff (f t).val ∅‖ < δ ∧
      ∀ s ⊆ F, s ≠ ∅ → Ambient.coeff (f t).val s = if s = {i} then 1 else 0)
    (hd : DenseRange (fun t ↦ Ambient.coeff (f t).val ∅)) :
    DenseRange f := by
  refine dense_of_singletons f hc ?_ hd
  intro i hi
  let J : F.powerset := ⟨{i}, Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi)⟩
  apply Metric.mem_closure_iff.mpr
  intro δ hδ
  obtain ⟨t, ht, ht'⟩ := he i hi δ hδ
  refine ⟨f t, Set.mem_range_self t, ?_⟩
  rw [dist_comm, dist_eq_norm]
  refine lt_of_le_of_lt (norm_le_of_free hc (f t - epsilon G F J) ?_) ht
  intro s hs
  change ‖Ambient.coeff (f t).val s - Ambient.coeff (epsilon G F J).val s‖ ≤ _
  rw [coeff_epsilon]
  by_cases h : s = ∅
  · have hJ : (∅ : Finset ℕ) ≠ J.val :=
      fun hh ↦ Finset.notMem_empty i (hh.symm ▸ (show i ∈ J.val from Finset.mem_singleton_self i))
    rw [h, ite_eq_right hJ, sub_zero]
  rw [ht' s hs h]
  change ‖(if s = {i} then (1 : A) else 0) - (if s = {i} then 1 else 0)‖ ≤ _
  rw [sub_self, norm_zero]
  exact norm_nonneg _

end Interval
end ScottishThirty.Graph
end
