module

public import LocalPerfectoid.Questions.Q30.ThirtyNext

/-! # Separating the support of a principal quotient at a cut

If the generator becomes a unit on the overlap, the principal quotient
splits as a product of its two restrictions. No flatness is required.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Patching
variable {A B C D : Type} [CommRing A] [CommRing B] [CommRing C] [CommRing D]

def principalMap (f : A →+* B) (g : A) :
    (A ⧸ Ideal.span {g}) →+* (B ⧸ Ideal.span {f g}) :=
  Ideal.quotientMap _ f ((Ideal.span_singleton_le_iff_mem _).mpr
    (Ideal.subset_span (Set.mem_singleton _)))

variable {l : A →+* B} {r : A →+* C} {p : B →+* D} {q : C →+* D}

def Cut.separate (H : Cut l r p q) (g : A) (h : IsUnit (p (l g))) :
    (A ⧸ Ideal.span {g}) ≃+* (B ⧸ Ideal.span {l g}) × (C ⧸ Ideal.span {r g}) := by
  refine RingEquiv.ofBijective ((principalMap l g).prod (principalMap r g)) ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨x, rfl⟩ := (modulo_mk g).onto z
    obtain ⟨u, hu⟩ := ((modulo_mk (l g)).ker (l x)).mp (congrArg Prod.fst hz)
    obtain ⟨v, hv⟩ := ((modulo_mk (r g)).ker (r x)).mp (congrArg Prod.snd hz)
    have e : p u = q v := by
      apply h.mul_right_inj.mp
      rw [← map_mul, ← hu, H.comm, hv, map_mul, H.comm]
    obtain ⟨t, ht, ht'⟩ := H.glue _ _ e
    exact ((modulo_mk g).ker x).mpr ⟨t, H.sep _ _ (by rw [map_mul, ht, hu])
      (by rw [map_mul, ht', hv])⟩
  · rintro ⟨b, c⟩
    obtain ⟨u, rfl⟩ := (modulo_mk (l g)).onto b
    obtain ⟨v, rfl⟩ := (modulo_mk (r g)).onto c
    obtain ⟨w, hw⟩ := (h.dvd : p (l g) ∣ p u - q v)
    obtain ⟨i, j, hij⟩ := H.diff w
    have e : p (u - l g * i) = q (v - r g * j) := by
      rw [map_sub, map_sub, map_mul, map_mul, sub_eq_sub_iff_sub_eq_sub,
        hw, ← hij, mul_sub, H.comm]
    obtain ⟨t, ht, ht'⟩ := H.glue _ _ e
    refine ⟨Ideal.Quotient.mk _ t, Prod.ext ?_ ?_⟩
    · change Ideal.Quotient.mk _ (l t) = _
      rw [ht, map_sub, map_mul, (modulo_mk (l g)).kill, zero_mul, sub_zero]
    · change Ideal.Quotient.mk _ (r t) = _
      rw [ht', map_sub, map_mul, (modulo_mk (r g)).kill, zero_mul, sub_zero]

theorem Cut.noetherian_of_unit (H : Cut l r p q) (g : A) (h : IsUnit (p (l g)))
    (hB : IsNoetherianRing (B ⧸ Ideal.span {l g}))
    (hC : IsNoetherianRing (C ⧸ Ideal.span {r g})) :
    IsNoetherianRing (A ⧸ Ideal.span {g}) :=
  let e := (H.separate g h).symm
  isNoetherianRing_of_surjective _ _ e.toRingHom e.surjective

end ScottishThirty.Patching
end
