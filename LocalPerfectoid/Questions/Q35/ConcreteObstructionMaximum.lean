module
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionSlopes

/-!
# A maximum principle and a Schwarz bound from the one-sided order laws

The maximum over a finite tree of concentric discs is attained at the
outer boundary. Otherwise consider the largest radius of a maximising
disc. Nonnegative orders on the inward paths to all denominator roots
force nonnegative order on the way out. The same argument counts each
marked direction containing a zero with multiplicity at least one.
-/

@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction.Paths

open Set Filter Topology
open scoped Classical

private theorem last_max {I : Type} {S : Finset I} {a t : ℝ} (H : I → ℝ → ℝ)
    (hc : ∀ i ∈ S, ContinuousOn (H i) (Icc a t)) (hs : S.Nonempty) (hat : a ≤ t) :
    ∃ i ∈ S, ∃ r ∈ Icc a t, (∀ j ∈ S, ∀ s ∈ Icc a t, H j s ≤ H i r) ∧
      ∀ j ∈ S, ∀ s ∈ Ioc r t, H j s < H i r := by
  let Y := ⋃ i ∈ S, (fun r ↦ (H i r, r)) '' Icc a t
  have hy (i) (hi : i ∈ S) (r) (hr : r ∈ Icc a t) : (H i r,r) ∈ Y :=
    mem_iUnion₂.mpr ⟨i,hi,r,hr,rfl⟩
  have hY : IsCompact Y := S.finite_toSet.isCompact_biUnion fun i hi ↦
    isCompact_Icc.image_of_continuousOn ((hc i hi).prodMk continuousOn_id)
  obtain ⟨i,hi⟩ := hs
  obtain ⟨x,hx,hmax⟩ := hY.exists_isMaxOn ⟨_, hy i hi a (left_mem_Icc.mpr hat)⟩
    continuous_fst.continuousOn
  have hZ := hY.inter_right (isClosed_eq continuous_fst (continuous_const (y := x.1)))
  obtain ⟨z,⟨hz,hzx⟩,hM⟩ := hZ.exists_isMaxOn ⟨x,hx,rfl⟩ continuous_snd.continuousOn
  obtain ⟨j,hj,r,hr,rfl⟩ := mem_iUnion₂.mp hz
  change H j r = x.1 at hzx
  have hb (k) (hk : k ∈ S) (s) (hs : s ∈ Icc a t) : H k s ≤ H j r := by
    rw [hzx]
    exact hmax (hy k hk s hs)
  refine ⟨j,hj,r,hr,hb,fun k hk s hs ↦ ?_⟩
  have ha : s ∈ Icc a t := ⟨hr.1.trans hs.1.le, hs.2⟩
  refine lt_of_le_of_ne (hb k hk s ha) fun he ↦ ?_
  exact hs.1.not_ge (hM (show (H k s, s) ∈ _ from ⟨hy k hk s ha, he.trans hzx⟩))


private theorem inner_order {r P : ℝ} (hr : 0 < r) (hP : 0 < P)
    {H : ℝ → ℝ} {m n k : ℕ}
    (h : ∀ᶠ s in 𝓝[<] r, H s * (s/r)^n = P * (s/r)^m)
    (hb : ∀ᶠ s in 𝓝[<] r, H s ≤ P * (s/r)^k) :
    n+k ≤ m := by
  obtain ⟨s,⟨hh,hb⟩,hs⟩ := ((h.and hb).and (eventually_mem_set.mpr
    (Ioo_mem_nhdsLT hr))).exists
  have hpos := div_pos hs.1 hr
  have he := mul_le_mul_of_nonneg_right hb (pow_nonneg hpos.le n)
  rw [hh,mul_assoc,← pow_add, add_comm k] at he
  exact le_of_not_gt fun hm ↦ (pow_lt_pow_right_of_lt_one₀ hpos
    ((div_lt_one hr).mpr hs.2) hm).not_ge (le_of_mul_le_mul_left he hP)

private theorem inner_order_zero {r P : ℝ} (hr : 0 < r) (hP : 0 < P)
    {H : ℝ → ℝ} {m n : ℕ}
    (h : ∀ᶠ s in 𝓝[<] r, H s * (s/r)^n = P * (s/r)^m)
    (hb : ∀ s ∈ Ioo 0 r, H s ≤ P) : n ≤ m := by
  apply inner_order (k := 0) hr hP h
  filter_upwards [Ioo_mem_nhdsLT hr] with s hs
  simpa using hb s hs

private theorem inner_order_pos {r P : ℝ} (hr : 0 < r) (hP : 0 < P)
    {H : ℝ → ℝ} {m n : ℕ}
    (h : ∀ᶠ s in 𝓝[<] r, H s * (s/r)^n = P * (s/r)^m)
    (hb : ∀ s ∈ Ioo 0 r, H s < P) : n+1 ≤ m := by
  have hl := inner_order_zero hr hP h (fun s hs ↦ (hb s hs).le)
  obtain ⟨s,hh,hs⟩ := (h.and (eventually_mem_set.mpr (Ioo_mem_nhdsLT hr))).exists
  apply Nat.succ_le_of_lt
  refine lt_of_le_of_ne hl fun he ↦ ?_
  subst m
  exact (hb s hs).ne (mul_right_cancel₀ (pow_pos (div_pos hs.1 hr) _).ne' hh)

private theorem outer_step {r t P : ℝ} (hr : 0 < r) (ht : r < t) (hP : 0 < P)
    {H : ℝ → ℝ} {m n k : ℕ}
    (h : ∀ᶠ s in 𝓝[>] r, H s * (s/r)^n = P * (s/r)^m)
    (hk : n+k ≤ m) : ∃ s ∈ Ioc r t, P * (s/r)^k ≤ H s := by
  obtain ⟨s,hh,hs⟩ := (h.and (eventually_mem_set.mpr (Ioc_mem_nhdsGT ht))).exists
  refine ⟨s,hs,le_of_mul_le_mul_right ?_ (pow_pos (div_pos (hr.trans hs.1) hr) n)⟩
  rw [hh,mul_assoc,← pow_add, add_comm k]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ ((one_le_div hr).mpr hs.1.le) hk) hP.le


variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  {ε : ℝ} {g : K → ℝ → ℝ} {F : Finset K} {a b : K} {r t : ℝ}

private theorem unit_of_close (ha : ‖a‖ ≤ 1) (ht : t ≤ 1) (hab : dist a b ≤ t) :
    ‖b‖ ≤ 1 := by
  rw [← dist_zero_left]
  exact (IsUltrametricDist.dist_triangle_max 0 a b).trans
    (max_le (by rwa [dist_zero_left]) (hab.trans ht))

namespace Slopes
variable (hg : Slopes ε g F) (he : 0 < ε)
include hg he

/-- Maximum principle on a closed disc of arbitrary radius. Only the
paths with centres in the finite set F of possible poles and the path
through the prescribed point a are used in the extremum argument. -/
theorem mono (ha : ‖a‖ ≤ 1) : MonotoneOn (g a) (Icc 0 1) := by
  intro s hs t ht hst
  let D := (insert a F).filter (fun b ↦ dist a b ≤ t)
  have hD : a ∈ D := Finset.mem_filter.mpr ⟨Finset.mem_insert_self _ _,by simpa using ht.1⟩
  have hdc (b : K) (hb : b ∈ D) : dist a b ≤ t := (Finset.mem_filter.mp hb).2
  have hd1 (b : K) (hb : b ∈ D) : ‖b‖ ≤ 1 := unit_of_close ha ht.2 (hdc _ hb)
  obtain ⟨b,hb,r,hr,hmax,hgt⟩ := last_max g (fun c hc ↦
    (hg.cont c (hd1 c hc)).mono (Icc_subset_Icc le_rfl ht.2)) ⟨a,hD⟩ ht.1
  have hl := hmax a hD s ⟨hs.1,hst⟩
  have hbu := hd1 _ hb
  by_contra! hbad
  have hv := (hg.lower a ha t ht).trans_lt (hbad.trans_le hl)
  have hpos := he.trans hv
  have hrt : r < t := lt_of_le_of_ne hr.2 fun h ↦ by
    subst r
    exact hbad.not_ge (hl.trans_eq (hg.eq a b ha hbu t ht (hdc _ hb)).symm)
  have hr0 : 0 < r := by
    refine lt_of_le_of_ne hr.1 fun h ↦ ?_
    subst r
    obtain ⟨x,hx,hx'⟩ := ((hg.flat b hbu hv).and
      (eventually_mem_set.mpr (Ioc_mem_nhdsGT hrt))).exists
    exact (hgt b hb x hx').ne hx
  obtain ⟨p,q,hq,ho,hi⟩ := hg.law b hbu r hr0 (hrt.trans_le ht.2) hv
  have hm (x : K) (hx : x ∈ q) (hbx : dist b x ≤ r) : inside q x r ≤ inside p x r := by
    have hd : x ∈ D := Finset.mem_filter.mpr
      ⟨Finset.mem_insert_of_mem (hq _ hx), (IsUltrametricDist.dist_triangle_max a b x).trans
        (max_le (hdc b hb) (hbx.trans hr.2))⟩
    exact inner_order_zero hr0 hpos (hi x (hd1 x hd) hbx) (fun s hs ↦
      hmax x hd s ⟨hs.1.le,hs.2.le.trans hr.2⟩)
  have hcnt : cnt q b r + 0 ≤ cnt p b r := by
    simpa using count_out (a := b) p q hr0 (S := ∅) (n := fun _ ↦ 0)
      (by simp [Separate]) (by simp) hm (by simp)
  obtain ⟨x,hx,h'⟩ := outer_step hr0 hrt hpos ho hcnt
  exact (hgt b hb x hx).not_ge (by simpa using h')


private theorem orders {p q : Multiset K} (ha : ‖a‖ ≤ 1) (hr : 0 < r) (hl : r ≤ 1)
    (hi : ∀ b : K, ‖b‖ ≤ 1 → dist a b ≤ r →
      ∀ᶠ s in 𝓝[<] r, g b s * (s/r) ^ inside q b r = g a r * (s/r) ^ inside p b r)
    (x : K) (_ : x ∈ q) (hax : dist a x ≤ r) :
    inside q x r ≤ inside p x r := by
  have hx := unit_of_close ha hl hax
  have hP := he.trans_le (hg.lower a ha r ⟨hr.le,hl⟩)
  refine inner_order_zero hr hP (hi x hx hax) ?_
  intro y hy
  rw [hg.eq a x ha hx r ⟨hr.le,hl⟩ hax]
  exact hg.mono he hx ⟨hy.1.le,hy.2.le.trans hl⟩ ⟨hr.le,hl⟩ hy.2.le

/-- A marked point where the difference vanishes contributes a positive
slope at every larger disc on which the size is above the cutoff. -/
theorem strict (ha : ‖a‖ ≤ 1) (hz : g a 0 = ε) (ht : t ≤ 1)
    (hv : ε < g a t) (s : ℝ) (hs : s ∈ Ioo 0 t) : g a s < g a t := by
  let C := {x | x ∈ Icc 0 t ∧ g a x = g a t}
  have htt := hs.1.trans hs.2
  have hC : IsCompact C := isCompact_Icc.of_isClosed_subset
    (isClosed_Icc.isClosed_eq ((hg.cont _ ha).mono (Icc_subset_Icc le_rfl ht))
      continuousOn_const) (fun x h ↦ h.1)
  obtain ⟨r,⟨hr,heq⟩,hmin⟩ :=
    hC.exists_isMinOn ⟨t,⟨htt.le,le_rfl⟩,rfl⟩ continuousOn_id
  have hbefore (x : ℝ) (hx : x ∈ Ioo 0 r) : g a x < g a t := by
    have hx' := hx.2.le.trans hr.2
    refine lt_of_le_of_ne
      (hg.mono he ha ⟨hx.1.le,hx'.trans ht⟩ ⟨htt.le,ht⟩ hx') fun hh ↦ ?_
    exact hx.2.not_ge (hmin (show x ∈ C from ⟨⟨hx.1.le,hx'⟩,hh⟩))
  by_cases hrt : r = t
  · exact hbefore s (hrt.symm ▸ hs)
  have hr0 : 0 < r := lt_of_le_of_ne hr.1 fun h ↦ by
    subst r
    exact hv.ne (hz.symm.trans heq)
  have hrt' := lt_of_le_of_ne hr.2 hrt
  have hP := he.trans (hv.trans_eq heq.symm)
  obtain ⟨p,q,-,ho,hi⟩ := hg.law _ ha r hr0 (hrt'.trans_le ht) (hv.trans_eq heq.symm)
  have hd : dist a a ≤ r := by simpa using hr0.le
  have hi' := inner_order_pos hr0 hP (hi a ha hd)
    (fun x hx ↦ (hbefore x hx).trans_eq heq.symm)
  have hcnt : cnt q a r + 1 ≤ cnt p a r := by
    simpa using count_out p q hr0 (S := {a}) (n := fun _ ↦ 1)
      (by simp [Separate]) (by simpa using hd)
      (hg.orders he ha hr0 (hr.2.trans ht) hi) (by simpa using hi')
  obtain ⟨x,hx,hup⟩ := outer_step hr0 hrt' hP ho hcnt
  have hle := hg.mono he ha ⟨hr0.le.trans hx.1.le,hx.2.trans ht⟩ ⟨htt.le,ht⟩ hx.2
  rw [← heq] at hle
  rw [pow_one] at hup
  exact ((lt_mul_of_one_lt_right hP ((one_lt_div hr0).mpr hx.1)).not_ge (hup.trans hle)).elim


omit hg he in
private theorem growth_iff {u v s r : ℝ} (hs : 0 < s) (hr : 0 < r) (k : ℕ) :
    u / s^k ≤ v / r^k ↔ u ≤ v * (s/r)^k := by
  rw [div_le_div_iff₀ (pow_pos hs _) (pow_pos hr _), div_pow, ← mul_div_assoc,
    le_div_iff₀ (pow_pos hr _)]

/-- Schwarz inequality for separated marked points. Maximise the size
divided by the required power of the radius. A last maximiser cannot
occur inside the annulus or at its inner boundary. -/
theorem schwarz_bound (S : Finset K) (ht : 0 < t) (ht1 : t < 1)
    (hsep : Separate t S) (hin : ∀ b ∈ S, ‖b‖ ≤ t)
    (hz : ∀ b ∈ S, g b 0 = ε) (hc : t ^ S.card = ε) :
    g 0 0 ≤ ε := by
  have hu : ‖(0 : K)‖ ≤ 1 := by simp
  let H := fun x ↦ g 0 x / x ^ S.card
  have hcont : ContinuousOn H (Icc t 1) := by
    apply ContinuousOn.div ((hg.cont 0 hu).mono (Icc_subset_Icc ht.le le_rfl))
      (by fun_prop)
    exact fun x hx ↦ (pow_pos (ht.trans_le hx.1) _).ne'
  obtain ⟨_,_,r,hr,hmax,hgt⟩ := last_max (S := ({()} : Finset Unit))
    (fun _ ↦ H) (fun _ _ ↦ hcont) (by simp) ht1.le
  have hmax' := hmax () (by simp)
  have hgt' := hgt () (by simp)
  have hr0 := ht.trans_le hr.1
  by_contra! hbad
  have hv (x : ℝ) (hx : x ∈ Icc t 1) : ε < g 0 x :=
    hbad.trans_le (hg.mono he hu ⟨le_rfl,zero_le_one⟩
      ⟨ht.le.trans hx.1,hx.2⟩ (ht.le.trans hx.1))
  have hbig : 1 < H r := by
    refine lt_of_lt_of_le ?_ (hmax' t ⟨le_rfl,ht1.le⟩)
    exact (one_lt_div (pow_pos ht _)).mpr (hc.trans_lt (hv t ⟨le_rfl,ht1.le⟩))
  have hr1 : r < 1 := by
    refine lt_of_le_of_ne hr.2 fun heq ↦ ?_
    subst r
    exact hbig.not_ge (by simpa [H] using hg.upper _ hu 1 ⟨zero_le_one,le_rfl⟩)
  obtain ⟨p,q,-,ho,hi⟩ := hg.law _ hu r hr0 hr1 (hv r hr)
  have hP := he.trans (hv r hr)
  have hdir := hg.orders he hu hr0 hr.2 hi
  have hcnt : cnt q 0 r + S.card ≤ cnt p 0 r := by
    rcases hr.1.eq_or_lt with heq|hlt
    · subst r
      have hdist (x : K) (hx : x ∈ S) : dist 0 x ≤ t := by
        simpa using hin _ hx
      have hmark (x : K) (hx : x ∈ S) : inside q x t + 1 ≤ inside p x t := by
        have hx1 := (hin x hx).trans ht1.le
        have heq := hg.eq _ x hu hx1 t ⟨ht.le,ht1.le⟩ (hdist x hx)
        apply inner_order_pos hr0 hP (hi x hx1 (hdist x hx))
        intro y hy
        rw [heq]
        exact hg.strict he hx1 (hz x hx) ht1.le ((hv _ hr).trans_eq heq) _ hy
      simpa using count_out p q ht hsep hdist hdir (n := fun _ ↦ 1) hmark
    · have hd : dist (0:K) 0 ≤ r := by simpa using hr0.le
      have hge : inside q 0 r + S.card ≤ inside p 0 r := by
        apply inner_order hr0 hP (hi _ hu hd)
        filter_upwards [Ioo_mem_nhdsLT hlt] with y hy
        exact (growth_iff (ht.trans hy.1) hr0 _).mp
          (hmax' y ⟨hy.1.le,hy.2.le.trans hr.2⟩)
      simpa using count_out p q hr0 (S := {0}) (n := fun _ ↦ S.card)
        (by simp [Separate]) (by simpa using hd) hdir (by simpa using hge)
  obtain ⟨s,hs,hstep⟩ := outer_step hr0 hr1 hP ho hcnt
  have hs' := hr0.trans hs.1
  have hle : H r ≤ H s := by
    rw [show H r = g 0 r / r ^ S.card from rfl,
      show H s = g 0 s / s ^ S.card from rfl,
      div_le_div_iff₀ (pow_pos hr0 _) (pow_pos hs' _)]
    rwa [div_pow, ← mul_div_assoc, div_le_iff₀ (pow_pos hr0 _)] at hstep
  exact (hgt' _ hs).not_ge hle

end Slopes
end LocalPerfectoid.ScottishBook.Obstruction.Paths
