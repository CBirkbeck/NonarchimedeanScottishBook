module

public import LocalPerfectoid.Questions.Q32.SplitDescent
public import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-! # The splitting from the zeroth coefficient

A uniform estimate on finite polynomials suffices. The series may have
nonunique expansions. Only the constant coefficient must be determined.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyTwo.Weighted
open Filter Topology LocalPerfectoid.ScottishBook

variable {I : Type*} {R S : Type} [Zero I] [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [T2Space R] [CommRing S] [UniformSpace S] [IsTopologicalRing S]
    {i : R →+* S} {Z : I → S}

structure Series (i : R →+* S) (Z : I → S) : Prop where
  cont : Continuous i
  zero : Z 0 = 1
  expansion : ∀ x : S, ∃ a : I → R, HasSum (fun j ↦ i (a j) * Z j) x
  small : ∀ U ∈ 𝓝 (0 : R), ∃ V ∈ 𝓝 (0 : S), ∀ (a : I → R) (s : Finset I),
    0 ∈ s → (∑ j ∈ s, i (a j) * Z j) ∈ V → a 0 ∈ U

namespace Series
variable (H : Series i Z)

include H in
omit [T2Space R] [IsTopologicalRing R] [IsTopologicalRing S] in
theorem control (U : Set R) (hu : U ∈ 𝓝 (0 : R)) :
    ∃ V ∈ 𝓝 (0 : S), ∀ x ∈ V, ∀ a : I → R, HasSum (fun j ↦ i (a j) * Z j) x → a 0 ∈ U := by
  obtain ⟨V, hV, h⟩ := H.small U hu
  obtain ⟨W, hw, ho, hz⟩ := mem_nhds_iff.mp hV
  refine ⟨W, ho.mem_nhds hz, ?_⟩
  intro x hx a ha
  have ht : Tendsto (fun s : Finset I ↦ ∑ j ∈ s, i (a j) * Z j) atTop (𝓝 x) := ha
  obtain ⟨s, hs, hs'⟩ := ((eventually_ge_atTop ({0} : Finset I)).and
    (ht.eventually (ho.mem_nhds hx))).exists
  exact h a s (Finset.singleton_subset_iff.mp hs) (hw hs')

include H in
omit [IsTopologicalRing R] in
theorem unique {x : S} {a b : I → R} (ha : HasSum (fun j ↦ i (a j) * Z j) x)
    (hb : HasSum (fun j ↦ i (b j) * Z j) x) : a 0 = b 0 := by
  by_contra hn
  obtain ⟨V, hV, h⟩ := H.control {a 0 - b 0}ᶜ (isOpen_compl_singleton.mem_nhds
    (show (0 : R) ≠ a 0 - b 0 from (sub_ne_zero.mpr hn).symm))
  have hd := ha.sub hb
  rw [sub_self] at hd
  exact h 0 (mem_of_mem_nhds hV) (fun j ↦ a j - b j)
    (hd.congr_fun (fun j ↦ by rw [map_sub, sub_mul])) rfl

include H in
theorem split : LinearlySplit i := by
  classical
  choose a ha using H.expansion
  let r : S →+ R := {
    toFun := fun x ↦ a x 0
    map_zero' := H.unique (ha 0) (b := fun _ ↦ 0) (by simp)
    map_add' := fun x y ↦ H.unique (ha (x + y)) (b := fun j ↦ a x j + a y j)
      (((ha x).add (ha y)).congr_fun (fun j ↦ by rw [map_add, add_mul])) }
  refine ⟨H.cont, r, continuous_of_continuousAt_zero r ?_, ?_, ?_⟩
  · rw [ContinuousAt, map_zero, tendsto_def]
    intro U hu
    obtain ⟨V, hV, h⟩ := H.control U hu
    exact mem_of_superset hV fun x hx ↦ h x hx _ (ha x)
  · let b : I → R := fun j ↦ if j = 0 then 1 else 0
    have hb : HasSum (fun j ↦ i (b j) * Z j) 1 := by
      apply (hasSum_ite_eq (0 : I) (1 : S)).congr_fun
      intro j
      by_cases he : j = 0
      · simp [b, he, H.zero]
      · simp [b, he]
    exact (H.unique (ha 1) hb).trans (by simp [b])
  · intro t x
    exact H.unique (ha _) (b := fun j ↦ t * a x j)
      (((ha x).mul_left (i t)).congr_fun fun j ↦ by rw [map_mul, mul_assoc])

end Series
end ScottishThirtyTwo.Weighted
end
