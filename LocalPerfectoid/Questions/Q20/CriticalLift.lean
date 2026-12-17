module
public import LocalPerfectoid.Questions.Q20.CriticalData

/-! # Infinitesimal lifting for the normalized equations -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Critical
open Polynomial Function

variable {S ι R : Type} [CommRing S] [Fintype ι] [CommRing R] [Algebra S R]

namespace Data
variable (D : Data S ι)
local notation "j" => algebraMap S R

def Solution (x : R) (y : ι → R) : Prop :=
  aeval x D.F = 0 ∧ (∀ i, D.e x y i = 0) ∧ ∀ i, D.h x y i = 0

variable {I : Ideal R} (hI : I ^ 2 = ⊥) (x : R) (y : ι → R)

include hI in
lemma linearize {u : R} {v : ι → R} (hu : u ∈ I) (hv : ∀ i, v i ∈ I) :
    D.Solution (x + u) (y + v) ↔
      aeval x D.F.derivative *u = -aeval x D.F ∧
      (∀ i, D.b x i * v i = -D.e x y i - y i * u) ∧
      ∀ i, D.c y i * v i = -D.h x y i + aeval x (D.U i).derivative *u := by
  unfold Solution
  rw [aeval_add_of_sq_eq_zero _ _ _ (sq hI hu), add_eq_zero_iff_eq_neg']
  refine and_congr_right' (and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun i ↦ ?_))
  · unfold e b
    rw [Pi.add_apply]
    have hv' := van hI hu (hv i)
    constructor <;> intro h
    · linear_combination h - hv'
    · linear_combination h + hv'
  · unfold h c m
    rw [Pi.add_apply, power _ (sq hI (hv i)), aeval_add_of_sq_eq_zero _ _ _ (sq hI hu)]
    constructor <;> intro h <;> linear_combination h

include hI in
lemma delta_compat {u : R} (hu : u ∈ I) (i : ι) (hh : D.h x y i ∈ I) :
    D.δ x i * u = D.q x y i ↔
      D.b x i * (-D.h x y i + aeval x (D.U i).derivative * u) =
        D.c y i * (-D.e x y i - y i * u) := by
  have hv := van hI hh hu
  have he : D.c y i * y i * u = (D.m i : R) * aeval x (D.U i) * u := by
    unfold c
    rw [mul_assoc (D.m i : R), ← pow_succ]
    unfold h at hv
    rw [show y i ^ D.m i = y i ^ (D.n i + 1) from rfl] at hv
    linear_combination (D.m i : R) * hv
  unfold δ q
  constructor
  · intro h
    linear_combination h + he
  · intro h
    linear_combination h - he

include hI in
lemma correct (hf : aeval x D.F ∈ I) (he : ∀ i, D.e x y i ∈ I)
    (hh : ∀ i, D.h x y i ∈ I) :
    ∃ u ∈ I, ∃ v : ι → R, (∀ i, v i ∈ I) ∧ D.Solution (x + u) (y + v) := by
  have hq (i : ι) : D.q x y i ∈ I :=
    I.sub_mem (I.mul_mem_left _ (hh i)) (I.mul_mem_left _ (he i))
  obtain ⟨u, hu, h₁, h₂⟩ := simultaneous _ _ _ (D.fact x) (D.sep x) (D.cover x)
    (I.neg_mem hf) hq (fun i ↦ D.compat x y i hI (he i))
  choose v hv hp using fun i ↦ pair (D.coprime x y i hI (hh i))
    (I.sub_mem (I.neg_mem (he i)) (I.mul_mem_left _ hu))
    (I.add_mem (I.neg_mem (hh i)) (I.mul_mem_left _ hu))
    ((D.delta_compat hI x y hu i (hh i)).mp (h₂ i))
  exact ⟨u, hu, v, hv, (D.linearize hI x y hu hv).mpr ⟨h₁, fun i ↦ (hp i).1, fun i ↦ (hp i).2⟩⟩

include hI in
lemma only (h : D.Solution x y) {u : R} {v : ι → R} (hu : u ∈ I) (hv : ∀ i, v i ∈ I)
    (h' : D.Solution (x + u) (y + v)) : u = 0 ∧ v = 0 := by
  obtain ⟨h₁, h₂, h₃⟩ := (D.linearize hI x y hu hv).mp h'
  have hm (i) : D.h x y i ∈ I := (h.2.2 i).symm ▸ I.zero_mem
  have hu' : u = 0 := by
    apply unique _ _ (D.cover x)
    · rw [h₁, h.1, neg_zero, mul_zero]
    intro i
    have hh := (D.delta_compat hI x y hu i (hm i)).mpr (by
      rw [← h₂ i, ← h₃ i, mul_left_comm])
    rw [hh, q, h.2.2 i, h.2.1 i, mul_zero, mul_zero, sub_zero, mul_zero]
  refine ⟨hu', funext fun i ↦ ?_⟩
  apply coprime_eq (D.coprime x y i hI (hm i))
  · simp only [h₂, hu', h.2.1, mul_zero, neg_zero, sub_zero, Pi.zero_apply]
  · simp only [h₃, hu', h.2.2, mul_zero, neg_zero, add_zero, Pi.zero_apply]

end Data
end ScottishTwenty.Critical
end
