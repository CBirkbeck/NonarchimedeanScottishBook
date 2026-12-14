module

public import LocalPerfectoid.Questions.Q32.NilLocalizationPush

/-!
# Localization of a split nilpotent extension

Changing numerators and denominator by nilpotents preserves a completed
rational localization. It thus suffices to localize the continuous
coordinate system on a chart pulled back from the quotient.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.SplitNil
open TauCeti TauCeti.Huber TauCeti.Localization LocalPerfectoid.Sparse

variable {A D ι : Type*} [CommRing A] [CommRing D] [Fintype ι]
  [TopologicalSpace A] [TopologicalSpace D]

theorem pb_nil [IsTopologicalRing A] [NonarchimedeanAddGroup A] {x y : A} (h : IsPowerBounded y)
    (hn : IsNilpotent (x-y)) : IsPowerBounded x := by
  obtain ⟨n,hn⟩ := hn
  have ht : IsPowerBounded (x-y) := by
    apply IsPowerBounded.of_pow (n := n+1) (Nat.succ_ne_zero _)
    rw [pow_succ,hn,zero_mul]
    exact isPowerBounded_zero
  simpa using ht.add h

omit [TopologicalSpace A] in
theorem fraction_nil {x y : A} {u v : Aˣ}
    (hn : IsNilpotent (x-y)) (hd : IsNilpotent ((u:A) - v)) :
    IsNilpotent (x * ↑u⁻¹ - y * ↑v⁻¹) := by
  have he : x * ↑u⁻¹ - y * ↑v⁻¹ = (x-y - (y * ↑v⁻¹) * ((u:A) - v)) * ↑u⁻¹ := by
    rw [mul_sub, mul_assoc y ↑v⁻¹ (v:A), Units.inv_mul, mul_one]
    rw [sub_sub_sub_cancel_right,sub_mul,mul_assoc (y*↑v⁻¹),Units.mul_inv,mul_one]
  rw [he, ← mem_nilradical]
  exact Ideal.mul_mem_right _ _ (Ideal.sub_mem _ (mem_nilradical.mpr hn)
    (Ideal.mul_mem_left _ _ (mem_nilradical.mpr hd)))

theorem morph [IsTopologicalRing D] (a b : RationalChart D) (Q : PairOfDefinition D)
    (hd : IsNilpotent (a.den - b.den))
    (hn : ∀ x ∈ a.nums, ∃ y ∈ b.nums, IsNilpotent (x-y)) :
    ∃ f : a.model Q →+* b.model Q, Continuous f ∧ f.comp (a.ι Q) = b.ι Q := by
  have ht : IsNilpotent (b.ι Q a.den - b.ι Q b.den) := by rw [← map_sub]; exact hd.map _
  have hu : IsUnit (b.ι Q a.den) := by
    simpa using ht.isUnit_add_right_of_commute (b.isUnit_ι Q) (Commute.all _ _)
  refine a.extend Q _ (b.continuous_ι Q) hu (fun x hx => ?_)
  obtain ⟨y,hy,hxy⟩ := hn _ hx
  refine pb_nil (b.isPowerBounded_fraction Q _ hy) (fraction_nil ?_ ht)
  rw [← map_sub]
  exact hxy.map _

variable [IsTopologicalRing A] [IsTateRing A] [IsTopologicalRing D] (d : SplitNil A D ι)

theorem localize (c : RationalChart D) (P : PairOfDefinition A) (Q : PairOfDefinition D) :
    ∃ e : SplitNil ((c.push d.proj).model P) (c.model Q) ι,
      (∀ i y, e.l i (c.ι Q y) = (c.push d.proj).ι P (d.l i y)) ∧
      (∀ x, e.inc ((c.push d.proj).ι P x) = c.ι Q (d.inc x)) ∧
      (∀ y, e.proj (c.ι Q y) = (c.push d.proj).ι P (d.proj y)) := by
  let a := c.push d.proj
  let b := a.push d.inc
  obtain ⟨e,hel,hei,hep⟩ := d.push a P Q
  have hd : IsNilpotent (c.den - b.den) := d.nil _
  obtain ⟨f,hf,hfe⟩ := morph c b Q hd (by
    intro x hx
    refine ⟨d.inc (d.proj x), ?_, d.nil _⟩
    exact (a.mem_push_nums _ _).mpr ⟨_,(c.mem_push_nums _ _).mpr ⟨_,hx,rfl⟩,rfl⟩)
  obtain ⟨g,hg,hge⟩ := morph b c Q (by simpa using hd.neg) (by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := (a.mem_push_nums _ _).mp hy
    obtain ⟨x,hx,rfl⟩ := (c.mem_push_nums _ _).mp hz
    exact ⟨x,hx,by simpa using (d.nil x).neg⟩)
  have fg (x : b.model Q) : f (g x) = x :=
    DFunLike.congr_fun (b.eq_id Q (f.comp g) (hf.comp hg)
      (by rw [RingHom.comp_assoc,hge,hfe])) x
  have gf (x : c.model Q) : g (f x) = x :=
    DFunLike.congr_fun (c.eq_id Q (g.comp f) (hg.comp hf)
      (by rw [RingHom.comp_assoc,hfe,hge])) x
  have fe (x : D) : f (c.ι Q x) = b.ι Q x := DFunLike.congr_fun hfe x
  have ge (x : D) : g (b.ι Q x) = c.ι Q x := DFunLike.congr_fun hge x
  refine ⟨⟨g.comp e.inc, e.proj.comp f, hg.comp e.ci, e.cp.comp hf, ?_, ?_,
    fun i => g (e.v i), fun i => (e.l i).comp f.toAddMonoidHom,
    fun i => (e.cl i).comp hf, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro x
    simp only [RingHom.comp_apply,fg,e.left]
  · intro y
    simpa only [map_sub,gf,RingHom.comp_apply] using (e.nil (f y)).map g
  · intro i x y
    change e.l i (f (g (e.inc x) * y)) = x * e.l i (f y)
    rw [map_mul,fg,e.lin]
  · intro y
    change ∑ i, g (e.inc (e.l i (f y))) * g (e.v i) = y
    simpa only [map_sum,map_mul,gf] using congrArg g (e.expand (f y))
  · intro i y
    exact (congrArg (e.l i) (fe y)).trans (hel i y)
  · intro x
    exact (congrArg g (hei x)).trans (ge _)
  · intro y
    exact (congrArg e.proj (fe y)).trans (hep y)

end LocalPerfectoid.ScottishBook.SplitNil
