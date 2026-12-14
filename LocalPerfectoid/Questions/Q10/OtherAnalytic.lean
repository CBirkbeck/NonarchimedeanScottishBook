module

public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.Analytic
public import TauCeti.RingTheory.Huber.Normed
public import TauCeti.RingTheory.Huber.Pair
import Mathlib.Tactic.Ring

/-!
# An ultrametric Huber topology from a two-term decomposition of one

Two elements of norm at most r < 1 generating the unit ideal with
coefficients of norm at most 1/r give an ideal of definition. Its powers
are the closed balls of radii r^n. The resulting spectrum is analytic.
-/

@[expose] public section
namespace LocalPerfectoid.NonTate
noncomputable section
open TauCeti TauCeti.Huber TauCeti.ValuationSpectrum

variable {A : Type} [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]

def ballRing (A : Type) [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A] :
    Subring A where
  carrier := {a | ‖a‖ ≤ 1}
  one_mem' := norm_one.le
  zero_mem' := by simp
  add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  neg_mem' := fun hx => by simpa only [Set.mem_ofPred_eq,norm_neg] using hx
  mul_mem' := fun hx hy => (norm_mul_le _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) hy).trans hx)

def small (A : Type) [NormedCommRing A] [NormOneClass A] [IsUltrametricDist A]
    {s : ℝ} (hs : 0 ≤ s) : Ideal (ballRing A) where
  carrier := {a | ‖a.val‖ ≤ s}
  zero_mem' := by simpa using hs
  add_mem' := fun hx hy => (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hx hy)
  smul_mem' x _ hy := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) x.property).trans hy)

structure Data (A : Type) [NormedCommRing A] where
  r : ℝ
  pos : 0 < r
  lt : r < 1
  x : A
  y : A
  z : A
  w : A
  nx : ‖x‖ ≤ r
  ny : ‖y‖ ≤ r
  nz : ‖z‖ * r ≤ 1
  nw : ‖w‖ * r ≤ 1
  eq : x*z + y*w = 1

namespace Data

variable (d : Data A)

def X : ballRing A := ⟨d.x,d.nx.trans d.lt.le⟩
def Y : ballRing A := ⟨d.y,d.ny.trans d.lt.le⟩
def I : Ideal (ballRing A) := Ideal.span {d.X,d.Y}

lemma fg : d.I.FG := Submodule.fg_span ((Set.finite_singleton _).insert _)

lemma le_small : d.I ≤ small A d.pos.le := by
  apply Ideal.span_le.mpr
  rintro _ (rfl|h)
  · exact d.nx
  obtain rfl := Set.mem_singleton_iff.mp h
  exact d.ny

lemma coeff (n : ℕ) {u : A} (hu : ‖u‖ * d.r ≤ 1) {a : ballRing A}
    (ha : ‖a.val‖ ≤ d.r ^ (n+1)) : ‖u*a.val‖ ≤ d.r^n := by
  refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ha (norm_nonneg _)).trans ?_)
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg d.pos.le _) hu

lemma power (n : ℕ) : d.I ^ n = small A (pow_nonneg d.pos.le n) := by
  induction n with
  | zero =>
    rw [pow_zero,Ideal.one_eq_top,eq_comm,Ideal.eq_top_iff_one]
    change ‖(1 : A)‖ ≤ d.r ^ 0
    rw [norm_one,pow_zero]
  | succ n ih =>
    rw [pow_succ',ih]
    apply le_antisymm
    · refine Ideal.mul_le.mpr fun x hx y hy => ?_
      change ‖x.val * y.val‖ ≤ d.r ^ (n+1)
      rw [pow_succ']
      exact (norm_mul_le _ _).trans
        (mul_le_mul (d.le_small hx) hy (norm_nonneg _) d.pos.le)
    · intro a ha
      have hz := d.coeff n d.nz ha
      have hw := d.coeff n d.nw ha
      have hn := pow_le_one₀ d.pos.le d.lt.le (n := n)
      let b : ballRing A := ⟨d.z * a.val,hz.trans hn⟩
      let c : ballRing A := ⟨d.w * a.val,hw.trans hn⟩
      have he : a = d.X * b + d.Y * c := by
        apply Subtype.ext
        change a.val = d.x * (d.z * a.val) + d.y * (d.w * a.val)
        rw [← mul_assoc,← mul_assoc,← add_mul,d.eq,one_mul]
      have hx : d.X ∈ d.I := Ideal.subset_span (Set.mem_insert ..)
      have hy : d.Y ∈ d.I := Ideal.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      rw [he]
      exact add_mem (Ideal.mul_mem_mul hx (show b ∈ small A (pow_nonneg d.pos.le n) from hz))
        (Ideal.mul_mem_mul hy (show c ∈ small A (pow_nonneg d.pos.le n) from hw))

lemma adic : IsAdic d.I := by
  rw [isAdic_iff]
  refine ⟨fun n => ?_, fun s hs => ?_⟩
  · rw [d.power]
    have he : (small A (pow_nonneg d.pos.le n) : Set (ballRing A)) =
        Metric.closedBall 0 (d.r^n) := by
      ext a
      rw [mem_closedBall_zero_iff]
      rfl
    rw [he]
    exact IsUltrametricDist.isOpen_closedBall _ (pow_pos d.pos _).ne'
  · obtain ⟨ε,hε,hεs⟩ := Metric.mem_nhds_iff.mp hs
    obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε d.lt
    refine ⟨n,?_⟩
    rw [d.power]
    exact fun a ha => hεs (mem_ball_zero_iff.mpr (lt_of_le_of_lt ha hn))

def pair : PairOfDefinition A where
  ringOfDefinition := ballRing A
  isOpen_ringOfDefinition := by
    have he : (ballRing A : Set A) = Metric.closedBall 0 1 := by
      ext a
      rw [mem_closedBall_zero_iff]
      rfl
    rw [he]
    exact IsUltrametricDist.isOpen_closedBall _ one_ne_zero
  idealOfDefinition := d.I
  fg_idealOfDefinition := d.fg
  isAdic_idealOfDefinition := d.adic

include d in
lemma analytic (v : Spv A) : IsAnalyticPoint v := by
  have : IsHuberRing A := ⟨⟨d.pair⟩⟩
  apply (isAnalyticPoint_iff_exists_isTopologicallyNilpotent_notMem_supp v).mpr
  by_cases hx : d.x ∈ v.supp
  · refine ⟨d.y,tendsto_pow_atTop_nhds_zero_of_norm_lt_one (d.ny.trans_lt d.lt),?_⟩
    intro hy
    have h := v.supp.add_mem (v.supp.mul_mem_right d.z hx) (v.supp.mul_mem_right d.w hy)
    rw [d.eq] at h
    exact (inferInstance : v.supp.IsPrime).ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one)
  exact ⟨d.x,tendsto_pow_atTop_nhds_zero_of_norm_lt_one (d.nx.trans_lt d.lt),hx⟩

end Data
end
end LocalPerfectoid.NonTate
