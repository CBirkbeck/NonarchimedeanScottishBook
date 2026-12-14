module

public import LocalPerfectoid.Shared.Fibres
public import LocalPerfectoid.Shared.GridPower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Contraction of the imperfect disc in the constant tower

Coordinates are powers of U. Scaling by a nonzero scalar with compatible
roots gives a contractive endomorphism on the completed monoid algebra B.
As the parameter tends to zero the endomorphisms converge pointwise to the
constant term. The images of T and TU remain nonzero scalar multiples of
these monomials at every finite stage.
-/

@[expose] public section
namespace LocalPerfectoid.Fibres
noncomputable section

open LocalPerfectoid.Sparse TauCeti.Huber AddMonoidAlgebra
open Classical Filter Topology

variable {p : ℕ} {K F : Type} [NontriviallyNormedField K] [NontriviallyNormedField F]
  (g : GaussMap K ℚ F)

/-- Multipliers on the coefficients of allowed monomials. -/
structure Weight (K : Type) [NontriviallyNormedField K] (p : ℕ) where
  wt : ℚ → K
  zero : wt 0 = 1
  add : ∀ {q r}, Allowed p q → Allowed p r → wt (q+r) = wt q * wt r
  bound : ∀ q, ‖wt q‖ ≤ 1

namespace Weight

def origin (K : Type) [NontriviallyNormedField K] (p : ℕ) : Weight K p where
  wt q := if q = 0 then 1 else 0
  zero := by simp
  add := by
    intro q r h k
    simp only [add_eq_zero_iff_of_nonneg h.2.1 k.2.1]
    by_cases a : q = 0 <;> by_cases b : r = 0 <;> simp [a,b]
  bound := by intro q; split <;> simp

variable (w : Weight K p) {q : ℚ} {x y u v : F}

inductive Graph : F → F → Prop
  | zero : Graph 0 0
  | term (a : K) (i : ℚ) (hi : Allowed p i) :
      Graph (g.C a * g.X i) (g.C (a * w.wt i) * g.X i)
  | add {x y u v : F} (hx : Graph x u) (hy : Graph y v) :
      Graph (x+y) (u+v)

variable {g w}

theorem Graph.scalar (a : K) : Graph g w (g.C a) (g.C a) := by
  have h0 : Allowed p 0 := base_allowed ⟨le_rfl, by simpa using InGrid.of_nat p 0⟩
  simpa only [g.X_zero,w.zero,mul_one] using Graph.term (g := g) (w := w) a _ h0

theorem Graph.mono (h : Allowed p q) : Graph g w (g.X q) (g.C (w.wt q) * g.X q) := by
  simpa only [map_one,one_mul] using Graph.term (g := g) (w := w) 1 q h

theorem Graph.mul (h : Graph g w x u) (k : Graph g w y v) : Graph g w (x*y) (u*v) := by
  induction h with
  | zero => simpa using Graph.zero (g := g) (w := w)
  | term a i hi =>
    induction k with
    | zero => simpa using Graph.zero (g := g) (w := w)
    | term b j hj =>
      rw [mul_mul_mul_comm (g.C a), mul_mul_mul_comm (g.C (a * _)), ← g.X_add,
        ← map_mul, ← map_mul, mul_mul_mul_comm a, ← w.add hi hj]
      exact Graph.term _ _ (allowed_add hi hj)
    | add _ _ ih ik => rw [mul_add,mul_add]; exact ih.add ik
  | add _ _ ih ik => rw [add_mul,add_mul]; exact ih.add ik

theorem Graph.neg (h : Graph g w x u) : Graph g w (-x) (-u) := by
  simpa using (Graph.scalar (-1)).mul h

theorem Graph.sub (h : Graph g w x u) (k : Graph g w y v) : Graph g w (x-y) (u-v) := by
  simpa [sub_eq_add_neg] using h.add k.neg

theorem Graph.bound (h : Graph g w x u) : ‖u‖ ≤ ‖x‖ := by
  have ha : ∃ a b : AddMonoidAlgebra K ℚ, g.emb a = x ∧ g.emb b = u ∧
      ∀ i, b.coeff i = a.coeff i * w.wt i := by
    induction h with
    | zero => exact ⟨0,0,by simp⟩
    | term a i _ =>
      refine ⟨single i a, single i (a * w.wt i),g.single_formula i _, g.single_formula i _, ?_⟩
      intro j
      by_cases h : i = j <;> simp [coeff_single, h]
    | add _ _ ih ik =>
      obtain ⟨a,b,rfl,rfl,h⟩ := ih
      obtain ⟨c,d,rfl,rfl,k⟩ := ik
      exact ⟨a+c,b+d,by simp [h,k,add_mul]⟩
  obtain ⟨a,b,rfl,rfl,he⟩ := ha
  rw [g.norm_eq b]
  refine (gaussNorm_le_iff _ (norm_nonneg _)).mpr ?_
  intro i
  change ‖b.coeff i‖ ≤ _
  rw [he i, norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg _) (w.bound i)).trans (g.coeff_le a i)

theorem Graph.unique (h : Graph g w x u) (k : Graph g w x v) : u = v := by
  have ha := (h.sub k).bound
  rwa [sub_self,norm_zero,norm_le_zero_iff,sub_eq_zero] at ha

theorem Graph.mem (h : Graph g w x u) : u ∈ poly g (Allowed p) := by
  induction h with
  | zero => exact Subring.zero_mem _
  | add _ _ ih ik => exact Subring.add_mem _ ih ik
  | term _ _ hi => exact Subring.mul_mem _ (mem_C _ _ _) (mem_X _ hi)

variable (g w)
theorem graph_total (a : poly g (Allowed p)) :
    ∃ y : poly g (Allowed p), Graph g w (a:F) (y:F) := by
  have hx : ∃ y, Graph g w (a:F) y := by
    obtain ⟨a,ha⟩ := a
    change ∃ y, Graph g w a y
    induction ha using Subring.closure_induction with
    | mem z h =>
      rcases h with ⟨a,rfl⟩|⟨i,h,rfl⟩
      · exact ⟨_,.scalar a⟩
      · exact ⟨_,.mono h⟩
    | zero => exact ⟨0,.zero⟩
    | one => exact ⟨1, by simpa using (Graph.scalar (g := g) (w := w) 1)⟩
    | add _ _ _ _ ih ik => exact ⟨_,ih.choose_spec.add ik.choose_spec⟩
    | mul _ _ _ _ ih ik => exact ⟨_,ih.choose_spec.mul ik.choose_spec⟩
    | neg _ _ ih => exact ⟨_,ih.choose_spec.neg⟩
  exact ⟨⟨_,hx.choose_spec.mem⟩,hx.choose_spec⟩

def finiteScale : poly g (Allowed p) →+* poly g (Allowed p) where
  toFun x := (graph_total g w x).choose
  map_zero' := Subtype.ext ((graph_total g w 0).choose_spec.unique .zero)
  map_one' := Subtype.ext ((graph_total g w 1).choose_spec.unique
    (by simpa using Graph.scalar (g := g) (w := w) 1))
  map_add' x y := Subtype.ext ((graph_total g w (x+y)).choose_spec.unique
    ((graph_total g w x).choose_spec.add (graph_total g w y).choose_spec))
  map_mul' x y := Subtype.ext ((graph_total g w (x*y)).choose_spec.unique
    ((graph_total g w x).choose_spec.mul (graph_total g w y).choose_spec))

theorem scale_exists [CompleteSpace F] :
    ∃ φ : B g p →+* B g p, Continuous φ ∧ ∀ x : poly g (Allowed p),
      Graph g w (x:F) (φ (closureInclusion _ x) : F) := by
  have := (poly g (Allowed p)).isClosed_topologicalClosure.completeSpace_coe
  let f := (closureInclusion _).comp (finiteScale g w)
  have hc : Continuous f := by
    refine (LipschitzWith.of_dist_le_mul (K := 1) ?_).continuous
    intro x y
    rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul]
    exact ((graph_total g w x).choose_spec.sub (graph_total g w y).choose_spec).bound
  obtain ⟨φ,⟨hc,he⟩,_⟩ := extend_closure _ f hc
  refine ⟨φ,hc,fun x => ?_⟩
  rw [he]
  exact (graph_total g w x).choose_spec

variable [CompleteSpace F]

def scale := (scale_exists g w).choose

theorem continuous_scale : Continuous (scale g w) :=
  (scale_exists g w).choose_spec.1

theorem scale_spec (a : poly g (Allowed p)) :
    Graph g w (a:F) (scale g w (closureInclusion _ a) : F) :=
  (scale_exists g w).choose_spec.2 a

theorem scale_norm_le (a : B g p) : ‖scale g w a‖ ≤ ‖a‖ := by
  refine (dense_closureInclusion (poly g (Allowed p))).induction_on a
    (isClosed_le (continuous_scale g w).norm continuous_norm) ?_
  exact fun x => (scale_spec g w x).bound

theorem scale_dist_le (a b : B g p) : dist (scale g w a) (scale g w b) ≤ dist a b := by
  rw [dist_eq_norm,dist_eq_norm,← map_sub]
  exact scale_norm_le g w _

theorem scale_X (hq : Allowed p q) : (scale g w ⟨g.X q, disc_X g hq⟩ : F) =
    g.C (w.wt q) * g.X q :=
  (scale_spec g w ⟨_, mem_X g hq⟩).unique (.mono hq)

theorem scale_C (a : K) : (scale g w (closureInclusion _ ⟨_, mem_C g _ a⟩) : F) = g.C a :=
  (scale_spec g w ⟨_,mem_C g _ a⟩).unique (.scalar a)

variable [Fact p.Prime] (P : Powers K p) (hP : ‖P.val 1‖ < 1)

/-- Scaling by the n-th power of a chosen parameter. -/
def atLevel (h : ‖P.val 1‖ < 1) (n : ℕ) : Weight K p where
  wt q := if Allowed p q then (P.val q)^n else 0
  zero := by
    have h0 : Allowed p 0 := base_allowed ⟨le_rfl, by simpa using InGrid.of_nat p 0⟩
    simp [h0,P.zero]
  add := by
    intro i j hi hj
    simp only [ite_eq_left hi, ite_eq_left hj, ite_eq_left (allowed_add hi hj), P.add hi.1 hj.1, mul_pow]
  bound := by
    intro q
    split
    · rename_i hq
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (P.norm_le_one h.le hq.1 hq.2.1)
    · simp

include hP in
theorem tendsto_weight (hq : Allowed p q) :
    Tendsto (fun n => (atLevel P hP n).wt q) atTop (𝓝 ((origin K p).wt q)) := by
  by_cases he : q = 0
  · simp only [he,zero]
    exact tendsto_const_nhds
  simp only [atLevel, ite_eq_left hq, origin, ite_eq_right he]
  have hlt : 0 < q := lt_of_le_of_ne hq.2.1 (Ne.symm he)
  obtain ⟨k,m,hm⟩ := hq.1.degree hq.2.1
  have h0 := (Fact.out : p.Prime).ne_zero
  have hm0 : m ≠ 0 := by
    intro hm0
    rw [hm0,Nat.cast_zero] at hm
    exact (mul_pos hlt (Nat.cast_pos.mpr (pow_pos (Nat.pos_of_ne_zero h0) k))).ne hm.symm
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  apply (pow_lt_one_iff_of_nonneg (norm_nonneg _) (pow_ne_zero k h0)).mp
  rw [← norm_pow, ← (P.pow hq.1 _).2, mul_comm, hm, P.val_natCast, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hP hm0

omit [CompleteSpace F] [Fact p.Prime] in
theorem scalar_of_graph (h : Graph g (origin K p) x u) : u ∈ g.C.range := by
  induction h with
  | zero => exact Subring.zero_mem _
  | add _ _ ih ik => exact Subring.add_mem _ ih ik
  | term a i hi =>
    by_cases ha : i = 0
    · simpa [ha] using (RingHom.mem_range_self g.C (a * (origin K p).wt 0))
    · simp [origin,ha]

omit [Fact p.Prime] in
theorem scalar_approx (a : B g p) {r : ℝ} (hr : 0 < r) :
    ∃ c : K, ‖(scale g (origin K p) a : F) - g.C c‖ < r := by
  obtain ⟨b,hb⟩ := Metric.denseRange_iff.mp (dense_closureInclusion (poly g (Allowed p))) a r hr
  obtain ⟨c,hc⟩ := scalar_of_graph g (scale_spec g (origin K p) b)
  refine ⟨c,?_⟩
  rw [hc,← dist_eq_norm]
  exact (scale_dist_le g (origin K p) a _).trans_lt hb

omit [CompleteSpace F] in
theorem tendsto_finite {x u : F} (h : Graph g (origin K p) x u) (a : ℕ → F)
    (ha : ∀ n, Graph g (atLevel P hP n) x (a n)) : Tendsto a atTop (𝓝 u) := by
  revert a
  induction h with
  | zero =>
    intro a ha
    have e : a = fun _ => 0 := funext fun n => (ha n).unique .zero
    rw [e]
    exact tendsto_const_nhds
  | term c i hi =>
    intro a ha
    have e : a = fun n => g.C (c * (atLevel P hP n).wt i) * g.X i :=
      funext fun n => (ha n).unique (.term _ _ hi)
    rw [e]
    have hC : Continuous g.C :=
      (Isometry.of_dist_eq (fun a b => by rw [dist_eq_norm,← map_sub,g.norm_C,dist_eq_norm])).continuous
    exact (hC.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (tendsto_weight P hP hi))).mul tendsto_const_nhds
  | @add x y u v hx hy ih ik =>
    intro a ha
    have hx' : x ∈ poly g (Allowed p) := by
      clear ih ik ha
      induction hx with
      | zero => exact Subring.zero_mem _
      | term _ _ h => exact Subring.mul_mem _ (mem_C _ _ _) (mem_X _ h)
      | add _ _ h k => exact Subring.add_mem _ h k
    let b (n : ℕ) : F := (finiteScale g (atLevel P hP n) ⟨x,hx'⟩ : F)
    have hb (n : ℕ) : Graph g (atLevel P hP n) x (b n) :=
      (graph_total _ _ ⟨x,hx'⟩).choose_spec
    have hc : Tendsto (fun n => a n - b n) atTop (𝓝 v) := ik _ fun n => by
      simpa using (ha n).sub (hb n)
    simpa only [sub_add_cancel,add_comm v u] using hc.add (ih b hb)

theorem tendsto_scale [IsUltrametricDist F] (a : B g p) :
    Tendsto (fun n => scale g (atLevel P hP n) a) atTop (𝓝 (scale g (origin K p) a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨b,hb⟩ := Metric.denseRange_iff.mp (dense_closureInclusion (poly g (Allowed p))) a ε hε
  let b' := closureInclusion _ b
  have hl := tendsto_finite g P hP (scale_spec g (origin K p) b)
    (fun n => (scale g (atLevel P hP n) b' : F)) (fun n => scale_spec _ _ _)
  filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with n hn
  let φ := scale g (atLevel P hP n)
  let ψ := scale g (origin K p)
  apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (φ b') _)
  apply max_lt ((scale_dist_le _ _ _ _).trans_lt hb)
  apply lt_of_le_of_lt (IsUltrametricDist.dist_triangle_max _ (ψ b') _)
  exact max_lt hn ((scale_dist_le _ _ _ _).trans_lt (by rw [dist_comm];exact hb))

end Weight
end
end LocalPerfectoid.Fibres
