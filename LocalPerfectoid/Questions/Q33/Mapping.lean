module

public import LocalPerfectoid.Questions.Q33.Coords
public import LocalPerfectoid.Questions.Q33.Filtration

/-! # Localizing a filtered retraction and passing to separated completions -/

@[expose] public section
noncomputable section
namespace ScottishThirtyThree
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open Topology TopologicalSpace UniformSpace
open LocalPerfectoid.ScottishBook

variable {A C S R : Type} [CommRing A] [CommRing C]
  [CommRing S] [TopologicalSpace S] [CommRing R] [TopologicalSpace R]

/-- The section comparison only needs linearity over the base. -/
structure Comparison (e : A →+* C) (r : C →+ A) (f : A →+* S) (g : C →+* R)
    extends Split S R where
  push_base (a) : push (f a) = g (e a)
  pull_base (c) : pull (g c) = f (r c)
  push_mul (a x) : push (x * f a) = push x * g (e a)
  pull_mul (a y) : pull (y * g (e a)) = pull y * f a

section Complete

variable {D E : Type} [CommRing D] [CommRing E] [UniformSpace D]
  [IsUniformAddGroup D] [IsTopologicalRing D] [UniformSpace E] [IsUniformAddGroup E]
  [IsTopologicalRing E] (e : A →+* C) (r : C →+ A) (hr : r 1 = 1)
  (f : A →+* D) (g : C →+* E) (j : D →+* E) (l : E →+ D)
  (hj : ∀ a, j (f a) = g (e a)) (hl : ∀ c, l (g c) = f (r c))
  (ll : ∀ x y, l (j x * y) = x * l y) (cj : Continuous j) (cl : Continuous l)

include hj hr hl ll cj cl in
theorem compare_completion :
    Nonempty (Comparison e r (Completion.coeRingHom.comp f) (Completion.coeRingHom.comp g)) := by
  have ul := uniformContinuous_of_continuousAt_zero l cl.continuousAt
  have uj := uniformContinuous_of_continuousAt_zero j cj.continuousAt
  refine ⟨⟨⟨Completion.map j, Completion.map l, Completion.continuous_map,
    Completion.continuous_map, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    have h1 : l 1 = 1 := by simpa [hr] using hl 1
    induction x using Completion.induction_on with
    | hp => exact isClosed_eq
              (Completion.continuous_map.comp Completion.continuous_map) continuous_id
    | ih a =>
      rw [Completion.map_coe uj, Completion.map_coe ul]
      exact congrArg (fun z : D ↦ (z : Completion D)) (by simpa [h1] using ll a 1)
  · intro a
    exact (Completion.map_coe uj _).trans (congrArg (fun z : E ↦ (z : Completion E)) (hj a))
  · intro c
    exact (Completion.map_coe ul _).trans (congrArg (fun z : D ↦ (z : Completion D)) (hl c))
  · intro a x
    change Completion.map j (x * (f a : Completion D)) =
      Completion.map j x * (g (e a) : Completion E)
    induction x using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp (continuous_id.mul continuous_const))
        ((Completion.continuous_map (f := (j : D → E))).mul
          (continuous_const (y := (g (e a) : Completion E))))
    | ih x =>
      rw [← Completion.coe_mul, Completion.map_coe uj, Completion.map_coe uj, map_mul, hj,
        Completion.coe_mul]
  · intro a y
    change Completion.map l (y * (g (e a) : Completion E)) =
      Completion.map l y * (f a : Completion D)
    induction y using Completion.induction_on with
    | hp =>
      exact isClosed_eq (Completion.continuous_map.comp (continuous_id.mul continuous_const))
        ((Completion.continuous_map (f := (l : E → D))).mul
          (continuous_const (y := (f a : Completion D))))
    | ih y =>
      rw [← Completion.coe_mul, Completion.map_coe ul, Completion.map_coe ul, ← hj,
        mul_comm y, ll, Completion.coe_mul, mul_comm]

end Complete

theorem transport {X Y : Type} [CommRing X] [CommRing Y] [TopologicalSpace X]
    [TopologicalSpace Y] (e : A →+* C) (r : C →+ A) (f : A →+* S) (g : C →+* R)
    (a : S →+* X) (b : X →+* S) (c : R →+* Y) (d : Y →+* R)
    (ha : Continuous a) (hb : Continuous b) (hc : Continuous c) (hd : Continuous d)
    (ba : Function.LeftInverse b a)
    (dc : Function.LeftInverse d c) (cd : Function.LeftInverse c d)
    (m : Comparison e r (a.comp f) (c.comp g)) :
    Nonempty (Comparison e r f g) := by
  refine ⟨⟨⟨fun x ↦ d (m.push (a x)), fun y ↦ b (m.pull (c y)),
    hd.comp (m.cpush.comp ha), hb.comp (m.cpull.comp hc), ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro x
    change b (m.pull (c (d (m.push (a x))))) = x
    rw [cd, m.split, ba]
  · intro x
    exact (congrArg d (m.push_base x)).trans (dc _)
  · intro y
    exact (congrArg b (m.pull_base y)).trans (ba _)
  · intro u v
    change d (m.push (a (v * f u))) = d (m.push (a v)) * g (e u)
    rw [map_mul, ← RingHom.comp_apply a f, m.push_mul, map_mul, RingHom.comp_apply, dc]
  · intro u v
    change b (m.pull (c (v * g (e u)))) = b (m.pull (c v)) * f u
    rw [map_mul, ← RingHom.comp_apply c g, m.pull_mul, map_mul, RingHom.comp_apply, ba]

end ScottishThirtyThree
end
