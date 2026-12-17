module
public import LocalPerfectoid.Questions.Q39.Successive
public import LocalPerfectoid.Questions.Q39.LiftChart

/-! # A single thickening detects the integral annihilator

A class killed by π^(N+1) has an integral primitive after this
multiplication. Its reduction is a cocycle modulo π^(N+1), in degree one
lower. Lifting the scaled reduced class kills the original class after
multiplication by π^N. Induction on the individual torsion exponent and
reassociation of refinements remove the initial bound on that exponent.
-/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Thick
open scoped nonZeroDivisors
variable {R : Type*} [CommRing R] {π : R} {N j : ℕ}

/-- After refinement the scaled class has an integral lift divisible
by the same power of π. -/
def LiftTest (π : R) (N j : ℕ) : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → R), Admissible f π →
    ∀ (q : Fin (j + 1)) (x : H f π (N + 1) q.val),
      ∃ (β : Type) (_inst : Fintype β) (_hne : Nonempty β) (h : β → R),
        Admissible h π ∧ ∃ u : closed (combine f h) (q.val + 1),
          pullClasses f h π (N + 1) q.val (π ^ N • x) =
            reduceClass (combine f h) π (N + 1) q.val (π ^ N • u)

/-- With no divisibility condition on the integral lift. -/
def WeakLiftTest (π : R) (N j : ℕ) : Prop :=
  ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → R), Admissible f π →
    ∀ (q : Fin (j + 1)) (x : H f π (N + 1) q.val),
      ∃ (β : Type) (_inst : Fintype β) (_hne : Nonempty β) (h : β → R),
        Admissible h π ∧ ∃ u : closed (combine f h) (q.val + 1),
          pullClasses f h π (N + 1) q.val (π ^ N • x) =
            reduceClass (combine f h) π (N + 1) q.val u

theorem LiftTest.weak (h : LiftTest π N j) : WeakLiftTest π N j := by
  intro α _ _ f hf q x
  obtain ⟨β, hβ, hne, g, hg, u, he⟩ := h f hf q x
  exact ⟨β, hβ, hne, g, hg, π ^ N • u, he⟩

section Primitive
variable {α β : Type*} [Finite α] [Finite β]
  (f : α → R) (h : β → R) {n m : ℕ}

theorem pull_primitive {x : regularAlt f (n + 1)} {z : closed f (n + 2)}
    (hx : integralD f n x = π ^ m • forget f (n + 1) z) :
    integralD (combine f h) n (integralPull f h n x) =
      π ^ m • forget (combine f h) (n + 1) (restrictCycles f h (n + 2) z) := by
  rw [integralPull_D, hx, map_smul, pull_forget]

theorem pull_representative {x : regularAlt f (n + 1)} {t : Z f π m n}
    (ht : t.val = mk f π m n x) :
    (pullCycles f h π m n t).val =
      mk (combine f h) π m n (integralPull f h n x) := by
  change pull f h π m n t.val = _
  rw [ht, pull_mk]

end Primitive

theorem point_implies_lift (hp : π ∈ R⁰)
    (ht : PointTest π (π ^ N) (j + 1)) : LiftTest π N j := by
  intro α _ _ f hf q x
  obtain ⟨t, rfl⟩ := (boundaries f π (N + 1) q.val).mkQ_surjective x
  obtain ⟨a, ha⟩ := (multiples f π (N + 1) q.val).mkQ_surjective t.val
  have ht' : t.val = mk f π (N + 1) q.val a := ha.symm
  obtain ⟨z, hz⟩ := integral_lift f hp (m := N + 1) (x := a) (by rw [← ht']; exact t.property)
  obtain ⟨β, hβ, hne, h, hh, he⟩ := ht f hf q (integralClass f (q.val + 1) z)
  rw [map_smul, pull_integralClass] at he
  obtain ⟨u, hu⟩ := correction (combine f h) N _ _ (pull_primitive f h hz) he
  refine ⟨β, hβ, hne, h, hh, u, ?_⟩
  change pullClasses f h π (N + 1) _ (π ^ N • cls f π (N + 1) _ t) = _
  rw [map_smul, pullClasses_cls, ← map_smul]
  unfold reduceClass
  rw [LinearMap.comp_apply, map_smul (reduceCycles ..)]
  apply congrArg (cls _ _ _ _)
  apply Subtype.ext
  change π ^ N • (pullCycles f h π (N + 1) _ t).val = _
  rw [pull_representative f h ht']
  exact hu

variable (hp : π ∈ R⁰)

include hp in
theorem WeakLiftTest.bounded (ht : WeakLiftTest π N j)
    {α : Type} [Fintype α] [Nonempty α] (f : α → R) (hf : Admissible f π)
    (q : Fin (j + 1)) (x : Charts.H f (q.val + 1))
    (hx : π ^ (N + 1) • x = 0) : Vanishes f π (π ^ N • x) := by
  obtain ⟨z, rfl⟩ := (LinearMap.range (coboundary f (q.val + 1))).mkQ_surjective x
  change π ^ (N + 1) • integralClass f (q.val + 1) z = 0 at hx
  rw [← map_smul, integralClass_zero] at hx
  obtain ⟨a, ha⟩ := hx
  rw [map_smul] at ha
  have hc : D f π (N + 1) q.val (mk f π (N + 1) q.val a) = 0 := by
    rw [D_mk, ha, mk_eq_zero]
    exact ⟨_, rfl⟩
  let t : Z f π (N + 1) q.val := ⟨_, hc⟩
  obtain ⟨β, hβ, hne, h, hh, u, he⟩ := ht f hf q (cls f π (N + 1) q.val t)
  rw [map_smul, pullClasses_cls] at he
  refine ⟨β, hβ, hne, h, hh, ?_⟩
  change restrictClasses f h _ (π ^ N • integralClass f (q.val + 1) z) = _
  rw [map_smul, pull_integralClass]
  exact kills_of_lift _ hp _ _ _ (pull_primitive f h ha)
    (pullCycles f h π (N + 1) q.val t) (pull_representative f h (x := a) (t := t) rfl) u he

include hp in
theorem WeakLiftTest.torsion (ht : WeakLiftTest π N j)
    (q : Fin (j + 1)) (M : ℕ) :
    ∀ {α : Type} [Fintype α] [Nonempty α] (f : α → R), Admissible f π →
      ∀ x : Charts.H f (q.val + 1), π ^ M • x = 0 → Vanishes f π (π ^ N • x) := by
  induction M with
  | zero =>
    intro α _ _ f hf x hx
    rw [pow_zero, one_smul] at hx
    exact ht.bounded hp f hf q x (by rw [hx, smul_zero])
  | succ M ih =>
    intro α _ _ f hf x hx
    rw [pow_succ, mul_smul] at hx
    obtain ⟨β, hβ, hne, h, hh, he⟩ := ih f hf (π • x) hx
    refine vanishes_of_restrict f h hh _ ?_
    rw [map_smul]
    refine ht.bounded hp _ (admissible_product f h hf hh) q _ ?_
    rw [map_smul, map_smul] at he
    rw [pow_succ, mul_smul]
    exact he

include hp in
theorem point_of_weak_lift (ht : WeakLiftTest π N j) : PointTest π (π ^ N) (j + 1) := by
  intro α _ _ f hf q x
  obtain ⟨M, hM⟩ := chart_torsion f hf x
  exact ht.torsion hp q M f hf x hM

include hp in
theorem point_iff_lift (N j : ℕ) : PointTest π (π ^ N) (j + 1) ↔ LiftTest π N j :=
  ⟨point_implies_lift hp, fun h ↦ point_of_weak_lift hp h.weak⟩

include hp in
theorem point_iff_weak_lift (N j : ℕ) : PointTest π (π ^ N) (j + 1) ↔ WeakLiftTest π N j :=
  ⟨fun h ↦ LiftTest.weak (point_implies_lift hp h), point_of_weak_lift hp⟩

end ScottishThirtyNine.Charts.Thick
end
