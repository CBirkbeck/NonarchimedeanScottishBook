module
public import LocalPerfectoid.Questions.Q35.ConcreteObstructionLift

/-!
# The size of the difference on the two branches

At precision ε, approximate a bounded target element by fractions on
each branch. Ultrametricity makes the maximum of ε and the size of the
difference independent of these choices. This works at all real-valued
points, without embedding their residue fields in a common overfield.
-/
@[expose] public section
namespace LocalPerfectoid.ScottishBook.Obstruction

open TauCeti.Huber Polynomial Filter Topology
noncomputable section
variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]

abbrev FractionPair (R : Type*) := R × R

namespace FractionPair
variable {R : Type*} [CommRing R] (v : R → ℝ)

def dst (p q : FractionPair R) :=
  v (p.1*q.2-q.1*p.2) / (v p.2 * v q.2)

theorem sym (hv : Ultra v) (p q : FractionPair R) : dst v p q = dst v q p := by
  rw [dst, dst, mul_comm (v q.2), ← hv.neg (q.1*p.2-p.1*q.2), neg_sub]

theorem tri (h : Ultra v) (p q r : FractionPair R)
    (hp : 0 < v p.2) (hq : 0 < v q.2) (hr : 0 < v r.2) :
    dst v p r ≤ max (dst v p q) (dst v q r) := by
  let M := max (dst v p q) (dst v q r)
  have hl : v (p.1*q.2-q.1*p.2) ≤ M * (v p.2 * v q.2) :=
    (div_le_iff₀ (mul_pos hp hq)).mp (le_max_left (dst v p q) (dst v q r))
  have hh : v (q.1*r.2-r.1*q.2) ≤ M * (v q.2 * v r.2) :=
    (div_le_iff₀ (mul_pos hq hr)).mp (le_max_right (dst v p q) (dst v q r))
  apply (div_le_iff₀ (mul_pos hp hr)).mpr
  apply le_of_mul_le_mul_right _ hq
  change _ ≤ M * (v p.2 * v r.2) * v q.2
  rw [← h.mul, show (p.1*r.2-r.1*p.2)*q.2 =
    (p.1*q.2-q.1*p.2)*r.2 + (q.1*r.2-r.1*q.2)*p.2 by ring]
  apply (h.add _ _).trans
  rw [h.mul,h.mul]
  exact max_le ((mul_le_mul_of_nonneg_right hl hr.le).trans_eq (by ring))
    ((mul_le_mul_of_nonneg_right hh hp.le).trans_eq (by ring))

theorem clip (h : Ultra v) (p q a b : FractionPair R)
    (hp : 0 < v p.2) (hq : 0 < v q.2) (ha : 0 < v a.2) (hb : 0 < v b.2)
    {ε : ℝ} (hl : dst v p a ≤ ε) (hr : dst v q b ≤ ε) :
    max ε (dst v p q) = max ε (dst v a b) := by
  apply le_antisymm
  · refine max_le (le_max_left _ _) ((tri v h p a q hp ha hq).trans
      (max_le (hl.trans (le_max_left _ _)) ?_))
    rw [sym v h a q]
    exact (tri v h q b a hq hb ha).trans (max_le_max hr (sym v h b a).le)
  · refine max_le (le_max_left _ _) ((tri v h a p b ha hp hb).trans
      (max_le ((sym v h a p).le.trans (hl.trans (le_max_left _ _))) ?_))
    rw [sym v h p b]
    exact (tri v h b q p hb hq hp).trans
      (max_le_max ((sym v h b q).le.trans hr) (sym v h q p).le)
end FractionPair

open FractionPair

variable {A : Type} {B : Type*} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
    {u : Aˣ} {π : K} {f : A →+* B} {l : A →+* K[X]} {ε : ℝ} {b : B}

def push {R : Type*} [CommRing R] (g : A →+* R) (p : FractionPair A) : FractionPair R :=
  (g p.1, g p.2)

namespace Lift
variable (L : Lift f l) (v : DiscSpace K) (p : FractionPair A)

def near (b : B) (ε : ℝ) : Prop :=
  L.val v (b * f p.2 - f p.1) < ε * L.val v (f p.2)

omit [TopologicalSpace A] in
theorem open_near (b : B) (ε : ℝ) : IsOpen {w | L.near w p b ε} :=
  isOpen_lt ((continuous_apply _).comp L.cont)
    (continuous_const.mul ((continuous_apply _).comp L.cont))

theorem exists_near (hr : RankPreserving f u) (hl : l u = C π)
    (hp : 0 < ‖π‖) (hp' : ‖π‖ < 1) (b : B) (he : 0 < ε) :
    ∃ x, L.near v x b ε := by
  have hv : L.val v (f u) = ‖π‖ := by rw [L.val_map,hl,v.property.c]
  obtain ⟨a,c,h⟩ := hr.approx _ (L.integral v)
    (hp.trans_eq hv.symm) (hv.trans_lt hp') b ε he
  exact ⟨(a,c),h⟩

omit [TopologicalSpace A] in
theorem pos (h : L.near v p b ε) (he : 0 < ε) : 0 < v.val (push l p).2 := by
  change 0 < v.val (l p.2)
  rw [← L.val_map]
  exact pos_of_mul_pos_right (((L.integral v).1.nonneg _).trans_lt h) he.le

omit [TopologicalSpace A] in
theorem near_val (h : L.near v p b ε) (he : 0 < ε) :
    dst (L.val v) (b,1) (push f p) ≤ ε := by
  have hq : 0 < L.val v (f p.2) := (L.val_map v _).symm ▸ L.pos v p h he
  change L.val v (b * f p.2 - f p.1 * 1) / (L.val v 1 * L.val v (f p.2)) ≤ ε
  rw [(L.integral v).1.one, one_mul, mul_one]
  exact (div_le_iff₀ hq).mpr (le_of_lt h)

omit [TopologicalSpace A] in
theorem compare {q : FractionPair A}
    (h : L.near v p b ε) (k : L.near v q b ε) (he : 0 < ε) :
    dst v.val (push l p) (push l q) ≤ ε := by
  have hv := (L.integral v).1
  have hd : dst v.val (push l p) (push l q) = dst (L.val v) (push f p) (push f q) := by
    simp only [dst,push,← map_mul,← map_sub,L.val_map]
  rw [hd]
  refine (tri _ hv _ (b,1) _ ?_ ?_ ?_).trans
    (max_le ((sym _ hv _ _).le.trans (L.near_val v p h he)) (L.near_val v q k he))
  · exact pos_of_mul_pos_right ((hv.nonneg _).trans_lt h) he.le
  · simp [hv.one]
  · exact pos_of_mul_pos_right ((hv.nonneg _).trans_lt k) he.le
end Lift

variable {w : A} (d : Branch u w π)

def classical (a : K) (ha : ‖a‖ ≤ 1) : DiscSpace K :=
  ⟨fun p ↦ ‖p.eval a‖,
    ⟨⟨by simp, by simp, fun _ ↦ norm_nonneg _, fun _ _ ↦ by simp [norm_mul],
      fun p q ↦ by
        rw [eval_sub, sub_eq_add_neg]
        simpa using IsUltrametricDist.norm_add_le_max (p.eval a) (-q.eval a)⟩,
      fun _ ↦ by simp, by simpa using ha⟩⟩

structure Profile (ε : ℝ) (h : DiscSpace K → ℝ) : Prop where
  upper : ∀ v, h v ≤ 1
  lower : ∀ v, ε ≤ h v
  cont : Continuous h
  law : ∃ F : Finset K, ∀ v, ∃ p q : K[X], 0 < v.val q ∧
    (∀ a ∈ q.roots, a ∈ F) ∧
    ∀ᶠ u in 𝓝 v, h u = max ε (u.val p / u.val q)

namespace Branch
variable (L : Lift f d.left) (R : Lift f d.right)

def Cond (b : B) (ε : ℝ) (v : DiscSpace K) (z : FractionPair A × FractionPair A) :=
  L.near v z.1 b ε ∧ R.near v z.2 b ε

def pol (z : FractionPair A × FractionPair A) :=
  d.left z.1.1 * d.right z.2.2 - d.right z.2.1 * d.left z.1.2

def den (z : FractionPair A × FractionPair A) :=
  d.left z.1.2 * d.right z.2.2

def cmp (ε : ℝ) (v : DiscSpace K) (z : FractionPair A × FractionPair A) :=
  max ε (v.val (d.pol z) / v.val (d.den z))

theorem cmp_def (ε : ℝ) (v : DiscSpace K) (z : FractionPair A × FractionPair A) :
    d.cmp ε v z = max ε (dst v.val (push d.left z.1) (push d.right z.2)) := by
  rw [cmp, den, v.property.mul]
  rfl

theorem cond_open (b : B) (ε : ℝ) (z : FractionPair A × FractionPair A) :
    IsOpen {v | d.Cond L R b ε v z} :=
  (L.open_near z.1 b ε).inter (R.open_near z.2 b ε)

theorem cond_pos (he : 0 < ε) {v : DiscSpace K} {z : FractionPair A × FractionPair A}
    (hz : d.Cond L R b ε v z) : 0 < v.val (d.den z) := by
  rw [den,v.property.mul]
  exact mul_pos (L.pos _ _ hz.1 he) (R.pos _ _ hz.2 he)

theorem cmp_eq (he : 0 < ε) {v : DiscSpace K} {z z' : FractionPair A × FractionPair A}
    (hz : d.Cond L R b ε v z) (hz' : d.Cond L R b ε v z') :
    d.cmp ε v z = d.cmp ε v z' := by
  rw [cmp_def,cmp_def]
  exact clip v.val v.property.toUltra _ _ _ _
    (L.pos _ _ hz.1 he) (R.pos _ _ hz.2 he) (L.pos _ _ hz'.1 he) (R.pos _ _ hz'.2 he)
    (L.compare _ _ hz.1 hz'.1 he) (R.compare _ _ hz.2 hz'.2 he)


omit [TopologicalSpace A] in
theorem num_le (l : A →+* K[X]) (V : Lift f l) (he1 : ε ≤ 1)
    (hb : IsPowerBounded b) {v : DiscSpace K} {z : FractionPair A}
    (hz : V.near v z b ε) : v.val (l z.1) ≤ v.val (l z.2) := by
  rw [← V.val_map, ← V.val_map]
  have hv := (V.integral v).1
  have ha := hv.sub (b * f z.2) (b * f z.2 - f z.1)
  rw [sub_sub_cancel] at ha
  apply ha.trans
  apply max_le
  · rw [hv.mul]
    exact mul_le_of_le_one_left (hv.nonneg _) ((V.integral v).2 _ hb)
  · exact (le_of_lt hz).trans (mul_le_of_le_one_left (hv.nonneg _) he1)

theorem cmp_le (he : 0 < ε) (he1 : ε ≤ 1) (hb : IsPowerBounded b)
    {v : DiscSpace K} {z : FractionPair A × FractionPair A}
    (hz : d.Cond L R b ε v z) : d.cmp ε v z ≤ 1 := by
  unfold cmp
  refine max_le he1 ((div_le_one (d.cond_pos L R he hz)).mpr ?_)
  unfold pol den
  apply (v.property.sub _ _).trans
  rw [v.property.mul, v.property.mul, v.property.mul]
  apply max_le
  · exact mul_le_mul_of_nonneg_right (num_le _ L he1 hb hz.1) (v.property.nonneg _)
  · rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (num_le _ R he1 hb hz.2) (v.property.nonneg _)

theorem profile (hr : RankPreserving f u) (hp : 0 < ‖π‖)
    (hp' : ‖π‖ < 1) (he : 0 < ε) (he1 : ε ≤ 1) (hb : IsPowerBounded b) :
    ∃ h : DiscSpace K → ℝ, Profile ε h ∧
      ∀ v z, d.Cond L R b ε v z → h v = d.cmp ε v z := by
  classical
  have hs (v : DiscSpace K) : ∃ z, d.Cond L R b ε v z := by
    obtain ⟨a,ha⟩ := L.exists_near v hr d.lu hp hp' b he
    obtain ⟨c,hc⟩ := R.exists_near v hr d.ru hp hp' b he
    exact ⟨(a,c),ha,hc⟩
  choose Z hZ using hs
  let h := fun v ↦ d.cmp ε v (Z v)
  have hc (v : DiscSpace K) (z) (hz : d.Cond L R b ε v z) : h v = d.cmp ε v z :=
    d.cmp_eq L R he (hZ v) hz
  have locally (v : DiscSpace K) (z) (hz : d.Cond L R b ε v z) :
      ∀ᶠ x in 𝓝 v, h x = d.cmp ε x z := by
    filter_upwards [(d.cond_open L R b ε z).mem_nhds hz] with x hx
    exact hc _ _ hx
  refine ⟨h, ⟨fun v ↦ d.cmp_le L R he he1 hb (hZ v), fun v ↦ le_max_left _ _, ?_, ?_⟩,hc⟩
  · apply continuous_iff_continuousAt.mpr
    intro v
    have hd : h =ᶠ[𝓝 v] (fun x ↦ d.cmp ε x (Z v)) := locally v _ (hZ v)
    have c (p : K[X]) : ContinuousAt (fun x : DiscSpace K ↦ x.val p) v :=
      ((continuous_apply p).comp continuous_subtypeVal).continuousAt
    have hds : ContinuousAt (fun x ↦ d.cmp ε x (Z v)) v :=
      (continuousAt_const (y := ε)).max ((c (d.pol (Z v))).div (c _) (d.cond_pos L R he (hZ v)).ne')
    exact hds.congr hd.symm
  · obtain ⟨F,hF⟩ := (isCompact_univ (X := DiscSpace K)).elim_finite_subcover
      (fun z ↦ {v | d.Cond L R b ε v z}) (d.cond_open L R b ε)
      (fun v _ ↦ Set.mem_iUnion.mpr ⟨Z v,hZ v⟩)
    refine ⟨F.biUnion (fun z ↦ (d.den z).roots.toFinset), fun v ↦ ?_⟩
    obtain ⟨z,hz,hz'⟩ := Set.mem_iUnion₂.mp (hF (Set.mem_univ v))
    exact ⟨d.pol z,d.den z,d.cond_pos L R he hz',fun a ha ↦
      Finset.mem_biUnion.mpr ⟨z,hz,Multiset.mem_toFinset.mpr ha⟩,locally _ _ hz'⟩

end Branch
end
end LocalPerfectoid.ScottishBook.Obstruction
