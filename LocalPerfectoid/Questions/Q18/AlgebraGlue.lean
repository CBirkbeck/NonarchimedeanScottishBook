module

public import LocalPerfectoid.Questions.Q18.Descend

/-! # Gluing finite étale algebras over a patching square -/

@[expose] public section
noncomputable section

namespace ScottishEighteen.Patch

open TensorProduct
open TauCeti (ExactSquare UniversalPatching)

variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]
    [Algebra A B] [Algebra A C] [Algebra A D] [Algebra B D] [Algebra C D]
    [IsScalarTower A B D] [IsScalarTower A C D]
    {X Y Z : Type} [CommRing X] [CommRing Y] [CommRing Z]
    [Algebra A X] [Algebra A Y] [Algebra B X] [Algebra C Y] [Algebra D Z]
    [IsScalarTower A B X] [IsScalarTower A C Y]

def matching (p : X →+* Z) (q : Y →+* Z) : Subring (X × Y) where
  carrier := {z | p z.1 = q z.2}
  mul_mem' := by
    rintro ⟨x, y⟩ ⟨u, v⟩ (h : p x = q y) (h' : p u = q v)
    change p (x * u) = q (y * v)
    rw [map_mul, h, h', map_mul]
  one_mem' := by change p 1 = q 1; rw [map_one, map_one]
  add_mem' := by
    rintro ⟨x, y⟩ ⟨u, v⟩ (h : p x = q y) (h' : p u = q v)
    change p (x + u) = q (y + v)
    rw [map_add, h, h', map_add]
  zero_mem' := by change p 0 = q 0; rw [map_zero, map_zero]
  neg_mem' := by
    rintro ⟨x, y⟩ (h : p x = q y)
    change p (-x) = q (-y)
    rw [map_neg, h, map_neg]

/-- Effective descent of finite étale algebras, with the two comparison maps
and the equalizer property of their common source. -/
theorem glue (H : ExactSquare A B C D) (hp : UniversalPatching A B C D)
    (hm : ExactSquare.CoversMaximal A B C)
    [Module.Finite B X] [Module.Finite C Y] [Algebra.Etale B X] [Algebra.Etale C Y]
    (p : X →+* Z) (q : Y →+* Z) (h : ∀ a, p (algebraMap A X a) = q (algebraMap A Y a))
    (ep : ∃ e : D ⊗[B] X ≃ₐ[D] Z, ∀ x, e (1 ⊗ₜ[B] x) = p x)
    (eq : ∃ e : D ⊗[C] Y ≃ₐ[D] Z, ∀ y, e (1 ⊗ₜ[C] y) = q y) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra A R) (l : R →ₐ[A] X) (r : R →ₐ[A] Y),
      Module.Finite A R ∧ Algebra.Etale A R ∧
      Function.Bijective (extension B l) ∧ Function.Bijective (extension C r) ∧
      (∀ z, p (l z) = q (r z)) ∧ (∀ z z', l z = l z' → r z = r z' → z = z') ∧
      (∀ x y, p x = q y → ∃ t, l t = x ∧ r t = y) := by
  let R := matching p q
  let ρ := ((algebraMap A X).prod (algebraMap A Y)).codRestrict R h
  let _ := ρ.toAlgebra
  let l : R →ₐ[A] X := { (RingHom.fst X Y).comp R.subtype with commutes' := fun _ ↦ rfl }
  let r : R →ₐ[A] Y := { (RingHom.snd X Y).comp R.subtype with commutes' := fun _ ↦ rfl }
  have hcomm (t) : p (l t) = q (r t) := t.property
  have hsep (s t) (hl : l s = l t) (hr : r s = r t) : s = t := Subtype.ext (Prod.ext hl hr)
  have hglue (x y) (hxy : p x = q y) : ∃ t, l t = x ∧ r t = y := ⟨⟨(x, y), hxy⟩, rfl, rfl⟩
  obtain ⟨e, he⟩ := ep
  obtain ⟨f, hf⟩ := eq
  obtain ⟨hfin, het, hl, hr⟩ := descend H hp hm l r e f
    (fun t ↦ by rw [he, hf, hcomm]) hsep
    (fun x y hxy ↦ hglue _ _ (by rwa [he, hf] at hxy))
  exact ⟨R, inferInstance, inferInstance, l, r, hfin, het, hl, hr, hcomm, hsep, hglue⟩

end ScottishEighteen.Patch
end
