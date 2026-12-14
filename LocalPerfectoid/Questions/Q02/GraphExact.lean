module

public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Exactness after imposing a graph equation

The algebraic part of the Laurent computation. We need cancellation
only on the overlap. No flatness of any of the four quotient maps is used.
-/

@[expose] public section
noncomputable section

namespace ScottishBook.Question02.Graph

variable {A B C D : Type*} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

/-- The four restriction maps before or after imposing a graph relation. -/
structure Square (A B C D : Type*) [CommRing A] [CommRing B] [CommRing C] [CommRing D] where
  l : A →+* B
  r : A →+* C
  f : B →+* D
  g : C →+* D
  comm : ∀ a, f (l a) = g (r a)

namespace Square

structure Exact (S : Square A B C D) : Prop where
  separated : ∀ a, S.l a = 0 → S.r a = 0 → a = 0
  glue : ∀ b c, S.f b = S.g c → ∃ a, S.l a = b ∧ S.r a = c
  split : ∀ d, ∃ b c, S.f b - S.g c = d

/-- Once the annulus has been restricted to the circle, the fibre product
projects isomorphically onto the disc. -/
theorem Exact.left {S : Square A B C D} (H : S.Exact) (hg : Function.Bijective S.g) :
    Function.Bijective S.l := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact H.separated a ha (hg.1 (by rw [← S.comm, ha, map_zero, map_zero]))
  · intro b
    obtain ⟨c, hc⟩ := hg.2 (S.f b)
    obtain ⟨a, ha, -⟩ := H.glue b c hc.symm
    exact ⟨a, ha⟩

theorem Exact.right {S : Square A B C D} (H : S.Exact) (hf : Function.Bijective S.f) :
    Function.Bijective S.r := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro a ha
    exact H.separated a (hf.1 (by rw [S.comm, ha, map_zero, map_zero])) ha
  · intro c
    obtain ⟨b, hb⟩ := hf.2 (S.g c)
    obtain ⟨a, -, ha⟩ := H.glue b c hb
    exact ⟨a, ha⟩

abbrev Mod (x : A) := A ⧸ Ideal.span {x}

def reduce (φ : A →+* B) {a : A} {b : B} (h : φ a = b) : Mod a →+* Mod b :=
  Ideal.quotientMap _ φ ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.mem_comap.mpr (h.symm ▸ Ideal.subset_span (Set.mem_singleton _))))

@[simp] theorem reduce_mk (φ : A →+* B) {a : A} {b : B} (h : φ a = b) (x : A) :
    reduce φ h (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (φ x) := rfl

def modOut (S : Square A B C D) (a : A) :
    Square (Mod a) (Mod (S.l a)) (Mod (S.r a)) (Mod (S.f (S.l a))) where
  l := reduce S.l rfl
  r := reduce S.r rfl
  f := reduce S.f rfl
  g := reduce S.g (S.comm a).symm
  comm x := by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [reduce_mk, reduce_mk, reduce_mk, reduce_mk, S.comm x]

/-- The cokernel step for a single equation, including surjectivity at
the right and injectivity at the left. -/
theorem Exact.modOut {S : Square A B C D} (H : S.Exact) (u : A)
    (h : Function.Injective (fun d => S.f (S.l u) * d)) : (S.modOut u).Exact := by
  constructor
  · intro a hl hr
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    simp only [Square.modOut, reduce_mk, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hl hr ⊢
    obtain ⟨b, hb⟩ := hl
    obtain ⟨c, hc⟩ := hr
    have he : S.f b = S.g c := by
      apply h
      change S.f (S.l u) * S.f b = S.f (S.l u) * S.g c
      rw [← map_mul, ← hb, S.comm a, hc, map_mul, S.comm u]
    obtain ⟨x, hx, hx'⟩ := H.glue b c he
    refine ⟨x, sub_eq_zero.mp (H.separated _ ?_ ?_)⟩
    · rw [map_sub, map_mul, hx, hb, sub_self]
    · rw [map_sub, map_mul, hx', hc, sub_self]
  · intro b c he
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
    obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective c
    simp only [Square.modOut, reduce_mk, Ideal.Quotient.eq, Ideal.mem_span_singleton] at he
    obtain ⟨d, hd⟩ := he
    obtain ⟨b', c', h'⟩ := H.split d
    have eq : S.f (b - S.l u * b') = S.g (c - S.r u * c') := by
      rw [map_sub, map_sub, map_mul, map_mul, ← S.comm u, ← sub_eq_zero,
        sub_sub_sub_comm, hd, ← h', mul_sub, sub_self]
    obtain ⟨a, ha, ha'⟩ := H.glue _ _ eq
    refine ⟨Ideal.Quotient.mk _ a, ?_, ?_⟩
    · simp only [Square.modOut, reduce_mk, ha, map_sub, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
        zero_mul, sub_zero]
    · simp only [Square.modOut, reduce_mk, ha', map_sub, map_mul]
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)),
        zero_mul, sub_zero]
  · intro d
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective d
    obtain ⟨b, c, hbc⟩ := H.split d
    refine ⟨Ideal.Quotient.mk _ b, Ideal.Quotient.mk _ c, ?_⟩
    simp only [Square.modOut, reduce_mk, ← map_sub, hbc]

end Square
end ScottishBook.Question02.Graph
end
end
