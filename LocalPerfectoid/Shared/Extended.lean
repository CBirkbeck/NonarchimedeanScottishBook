module

public import LocalPerfectoid.Shared.Common

/-!
# The two finite comparison rings

The inner comparison ring keeps degree zero. The outer one additionally
admits all grid exponents at every strictly positive degree.
-/

@[expose] public section
namespace LocalPerfectoid.Sparse
variable {p : ℕ} {F : Type*} [NontriviallyNormedField F]

theorem Degree.nonnegative [Fact p.Prime] {x : ℚ} (h : Degree p x) : 0 ≤ x := by
  obtain ⟨k,n,h⟩ := h
  have hp : 0 < (p : ℚ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hq : 0 < ((p ^ k : ℕ) : ℚ) := by rw [Nat.cast_pow]; exact pow_pos hp _
  exact nonneg_of_mul_nonneg_left (h.symm ▸ Nat.cast_nonneg n) hq

namespace Coords
variable (A : Coords F p) (outer : Bool)

def good (t : Term F) : Prop :=
  A.grid t ∧ (t.d = 0 ∨ outer = true) ∧ (t.d = 0 → A.allowed t)

def expansion (x : F) : Prop :=
  ∃ l : List (Term F), (∀ t ∈ l, A.good outer t) ∧ (l.map A.value).sum = x

theorem expansion_add {x y : F} (hx : A.expansion outer x) (hy : A.expansion outer y) :
    A.expansion outer (x+y) := by
  obtain ⟨l,hl,rfl⟩ := hx
  obtain ⟨k,hk,rfl⟩ := hy
  exact ⟨l ++ k, fun t ht => (List.mem_append.mp ht).elim (hl t) (hk t), by simp⟩

theorem expansion_zero : A.expansion outer 0 := ⟨[], by simp⟩

theorem expansion_term {t : Term F} (ht : A.good outer t) :
    A.expansion outer (A.value t) :=
  ⟨[t], by simpa using ht, by simp⟩

theorem expansion_induction {C : F → Prop} (hz : C 0) (ha : ∀ x y, C x → C y → C (x+y))
    (ht : ∀ t, A.good outer t → C (A.value t)) {x : F} (hx : A.expansion outer x) : C x := by
  obtain ⟨l, hl, rfl⟩ := hx
  induction l with
  | nil => simpa using hz
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons]
    exact ha _ _ (ht t (hl _ (by simp))) (ih fun s hs => hl s (List.mem_cons_of_mem _ hs))

variable [Fact p.Prime]

theorem expansion_scalar {x : F} (hx : x ∈ A.K) : A.expansion outer x := by
  have hz : InGrid p 0 := by simpa using InGrid.of_nat p 0
  have h := Mem.cone hz hz (by simp) (by simp)
  have ht : A.allowed ⟨x,0,0,0,0,0⟩ := ⟨hx,h,h⟩
  have hv := A.expansion_term outer (t := ⟨x, 0, 0, 0, 0, 0⟩)
    ⟨A.allowed_grid (Fact.out : p.Prime).two_le ht, Or.inl rfl, fun _ => ht⟩
  simpa [value, coeff, Powers.zero] using hv

theorem expansion_mul_term (s t : Term F) (hs : A.good outer s) (ht : A.good outer t) :
    A.expansion outer (A.value s * A.value t) := by
  obtain ⟨hsc, hsm, hsn, hsi, hsj, hsd⟩ := hs.1
  obtain ⟨htc, htm, htn, hti, htj, htd⟩ := ht.1
  let u : Term F := ⟨s.c*t.c, s.m+t.m, s.n+t.n, s.i+t.i, s.j+t.j, s.d+t.d⟩
  have hu : A.value u = A.value s * A.value t := by
    dsimp only [value, coeff, u]
    rw [A.P.add hsm htm, A.Q.add hsn htn, A.X.add hsi hti, A.Y.add hsj htj,
      A.Z.add hsd.inGrid htd.inGrid]
    ac_rfl
  rw [← hu]
  refine A.expansion_term outer ⟨⟨A.K.mul_mem hsc htc, hsm.add htm, hsn.add htn, hsi.add hti,
    hsj.add htj, hsd.add htd⟩, ?_, ?_⟩
  · rcases hs.2.1 with h | h
    · rcases ht.2.1 with k | k
      · exact Or.inl (by simp [u,h,k])
      · exact Or.inr k
    · exact Or.inr h
  · intro h
    have hst := (add_eq_zero_iff_of_nonneg hsd.nonnegative htd.nonnegative).mp h
    exact ⟨A.K.mul_mem hsc htc, (hs.2.2 hst.1).2.add (ht.2.2 hst.2).2⟩

theorem expansion_mul {x y : F} (hx : A.expansion outer x) (hy : A.expansion outer y) :
    A.expansion outer (x*y) := by
  refine A.expansion_induction outer (C := fun a => A.expansion outer (a * y))
    (by rw [zero_mul]; exact A.expansion_zero outer)
    (fun a b ha hb => by rw [add_mul]; exact A.expansion_add outer ha hb) ?_ hx
  intro t ht
  exact A.expansion_induction outer (C := fun b => A.expansion outer (A.value t * b))
    (by rw [mul_zero]; exact A.expansion_zero outer)
    (fun a b ha hb => by rw [mul_add]; exact A.expansion_add outer ha hb)
    (fun s hs => A.expansion_mul_term outer t s ht hs) hy

def extended : Subring F where
  carrier := {x | A.expansion outer x}
  zero_mem' := A.expansion_zero outer
  one_mem' := A.expansion_scalar outer A.K.one_mem
  add_mem' := A.expansion_add outer
  mul_mem' := A.expansion_mul outer
  neg_mem' := fun {x} hx => by
    change A.expansion outer (-x)
    simpa only [neg_one_mul] using A.expansion_mul outer
      (A.expansion_scalar outer (A.K.neg_mem A.K.one_mem)) (show A.expansion outer x from hx)

theorem zero_le : A.extended false ≤ A.polynomials := by
  intro x hx
  obtain ⟨l,hl,rfl⟩ := (show A.expansion false x from hx)
  exact ⟨l, fun t h => (hl t h).2.2 ((hl t h).2.1.resolve_right (by decide)), rfl⟩

theorem le_outer : A.polynomials ≤ A.extended true := by
  intro x hx
  obtain ⟨l,hl,rfl⟩ := (show A.finite x from hx)
  exact ⟨l, fun t h => ⟨A.allowed_grid (Fact.out : p.Prime).two_le (hl t h), Or.inr rfl,
    fun _ => hl t h⟩, rfl⟩

end Coords
end LocalPerfectoid.Sparse
