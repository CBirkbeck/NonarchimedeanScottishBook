module
public import LocalPerfectoid.Questions.Q39.RadiusIntrinsic
public import LocalPerfectoid.Questions.Q39.IdempotentBoundary

/-! # The simultaneous test after allowing all scalars on one component -/

@[expose] public section
noncomputable section
namespace ScottishThirtyNine.Charts.Intrinsic

open TauCeti TauCeti.Huber

/-- Allowing all ambient coefficients on a direct factor preserves the
denominator-one equations. The witness scalar and all auxiliary lists
are taken from the original subring. No coherence is required. -/
theorem equations_of_idempotent {B : Type} [CommRing B] {R T : Subring B}
    (e : R) (he : IsIdempotentElem e)
    (hT : ∀ x, x ∈ T ↔ (1 - e.val) * x ∈ R)
    {j : ℕ} (ht : Change.UnitEquations R j) : Change.UnitEquations T j := by
  let u := 1 - e.val
  have he' : IsIdempotentElem e.val := congrArg Subtype.val he.eq
  have hu : IsIdempotentElem u := he'.one_sub
  have he0 : e.val * u = 0 := he'.mul_one_sub_self
  have hu0 : u * e.val = 0 := (mul_comm _ _).trans he0
  have hi : R ≤ T := fun x hx ↦ (hT x).mpr (R.mul_mem (R.sub_mem R.one_mem e.property) hx)
  let inc := Subring.inclusion hi
  let E : T := inc e
  have hE (x : B) : E.val * x ∈ T := by
    rw [hT]
    change u * (e.val * x) ∈ R
    rw [← mul_assoc, hu0, zero_mul]
    exact R.zero_mem
  have htr (x : T) : u * T.subtype x ∈ R := (hT _).mp x.property
  have hrt (x : R) : u * R.subtype x ∈ T :=
    hi (R.mul_mem (R.sub_mem R.one_mem e.property) x.property)
  obtain ⟨w, hw, H⟩ := ht
  refine ⟨inc w, hw, ?_⟩
  intro α _ hne g hg
  let g' (i : α) : R := ⟨u * T.subtype (g i) + e.val, R.add_mem (htr _) e.property⟩
  have eg (i : α) : u * R.subtype (g' i) = u * T.subtype (g i) := by
    change u * (u * _ + e.val) = _
    rw [mul_add, ← mul_assoc, hu.eq, hu0, add_zero]
  have hg' : ideal (R.subtype ∘ g') = ⊤ := by
    have h₁ := Component.agree_mem eg hg
    have h₂ : e.val ∈ ideal (R.subtype ∘ g') := by
      obtain ⟨i⟩ := hne
      have h : e.val * R.subtype (g' i) = e.val := by
        change e.val * (u * _ + e.val) = _
        rw [mul_add, ← mul_assoc, he0, zero_mul, zero_add, he'.eq]
      exact h ▸ Ideal.mul_mem_left (ideal (R.subtype ∘ g')) e.val
        (Ideal.subset_span (Set.mem_range_self i))
    apply (Ideal.eq_top_iff_one _).mpr
    simpa only [u, sub_add_cancel] using (ideal (R.subtype ∘ g')).add_mem h₁ h₂
  obtain ⟨β, hβ, hb, h, hh, H'⟩ := H g' hg'
  let h' := inc ∘ h
  have hh' : ideal (T.subtype ∘ h') = ⊤ := hh
  have hc : E ∈ ideal (combine g h') := by
    apply Component.scalar_mem E hE
    have hc' : T.subtype ∘ combine g h' = combine (T.subtype ∘ g) (T.subtype ∘ h') := by
      funext i
      exact map_mul _ _ _
    unfold ideal at hg hh'
    rw [hc', ideal, span_combine, hg, hh', Ideal.top_mul]
  have ec (i : α × β) :
      u * T.subtype (combine g h' i) = u * R.subtype (combine g' h i) := by
    rw [combine, combine, map_mul, map_mul, ← mul_assoc, ← mul_assoc, eg]
    rfl
  refine ⟨β, hβ, hb, h', hh', ?_⟩
  intro i x hx hd
  obtain ⟨x', hx', ex⟩ := Component.entries htr eg hx
  have hd' : differential g' _ x' = 0 := by
    funext t
    apply R.subtype_injective
    rw [Component.diff eg ex, hd, Pi.zero_apply, Pi.zero_apply, map_zero, mul_zero, map_zero]
  obtain ⟨y, hy, ey⟩ := H' i x' hx' hd'
  obtain ⟨z, hz, ez⟩ := Component.entries hrt ec hy
  refine Component.restore E (inc w) hc hx hd hz (fun t ↦ T.subtype_injective ?_)
  rw [Component.diff ec ez, ey]
  simp only [map_mul, map_prod, map_sub, map_one, ex]
  change u * (R.subtype w * ((∏ a, R.subtype (h (t a).2)) * (u * _))) =
    u * R.subtype w * ((∏ a, R.subtype (h (t a).2)) * _)
  rw [mul_left_comm u (R.subtype w), mul_left_comm u (∏ a, R.subtype (h (t a).2)),
    ← mul_assoc u u, hu.eq]
  ac_rfl

theorem equations_projected {B : Type} [NormedCommRing B] [IsUltrametricDist B]
    (e : powerBoundedSubring B) (he : IsIdempotentElem e) {j : ℕ}
    (ht : Change.UnitEquations (powerBoundedSubring B) j) :
    Change.UnitEquations (projected e he) j :=
  equations_of_idempotent e he (fun _ ↦ Iff.rfl) ht

end ScottishThirtyNine.Charts.Intrinsic
end
