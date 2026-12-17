module

public import LocalPerfectoid.Questions.Q30.Monic

/-!
# Compatibility of monic division with restriction and differentiation

The coefficient operator need only be additive and continuous and commute
with multiplication by each coefficient of the polynomial. In particular
this works for a derivative along a restriction killing those coefficients.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.Disc

open Patching Filter Topology

variable {R S : Type} [NormedCommRing R] [IsUltrametricDist R]
    [NormedCommRing S] [IsUltrametricDist S]

/-- Apply a continuous additive map to the unshifted coefficients. -/
def coeffOp (D : R →+ S) (hD : Continuous D) : Series R →+ Series S where
  toFun f := Restricted.ofCoeff (fun i ↦ D (Restricted.entry f i))
    (by simpa only [map_zero, Function.comp_def] using (hD.tendsto 0).comp (Restricted.null f))
  map_zero' := by
    apply ext
    intro i
    change D (entry i 0) = entry i 0
    simp
  map_add' f g := by
    apply ext
    intro i
    rw [map_add]
    change D (entry i (f + g)) = D (entry i f) + D (entry i g)
    rw [map_add, map_add]

@[simp] theorem entry_coeffOp (D : R →+ S) (hD : Continuous D) (i : ℕ) (f : Series R) :
    entry i (coeffOp D hD f) = D (entry i f) := rfl

theorem coeffOp_poly_mul {P : Polynomial R} {Q : Polynomial S} (D : R →+ S)
    (hD : Continuous D) (hd : ∀ i x, D (P.coeff i * x) = Q.coeff i * D x)
    (f : Series R) :
    coeffOp D hD (poly P * f) = poly Q * coeffOp D hD f := by
  apply ext
  intro i
  simp only [entry_coeffOp, entry_mul, entry_poly, map_sum, hd]

namespace IntegralMonic

variable {P : Polynomial R} {Q : Polynomial S} (h : IntegralMonic P)

include h in
omit [IsUltrametricDist R] [IsUltrametricDist S] in
theorem map (e : R →+* S) (he : ∀ x, ‖e x‖ ≤ ‖x‖) :
    IntegralMonic (P.map e) where
  monic := h.monic.map e
  bound i := by rw [Polynomial.coeff_map]; exact (he _).trans (h.bound i)

variable [NormOneClass R] [CompleteSpace R] [NormOneClass S] [CompleteSpace S]

theorem natural (k : IntegralMonic Q) (he : Q.natDegree = P.natDegree)
    (D : R →+ S) (hD : Continuous D) (hd : ∀ i x, D (P.coeff i * x) = Q.coeff i * D x)
    (f : Series R) :
    k.quot (coeffOp D hD f) = coeffOp D hD (h.quot f) ∧
      poly (k.rem (coeffOp D hD f)) = coeffOp D hD (poly (h.rem f)) := by
  apply k.unique
  · intro i hi
    rw [he] at hi
    rw [entry_coeffOp, h.rem_vanishes f hi, map_zero]
  · rw [← coeffOp_poly_mul D hD hd, ← map_add, h.division]

theorem restriction (e : R →+* S) (he : ∀ x, ‖e x‖ ≤ ‖x‖) (hc : Continuous e)
    (f : Series R) :
    (h.map e he).quot (Restricted.map 1 e hc f) = Restricted.map 1 e hc (h.quot f) ∧
      (h.map e he).rem (Restricted.map 1 e hc f) = (h.rem f).map e := by
  let : Nontrivial S := nontrivial_of_ne (1 : S) 0 (ne_of_apply_ne norm (by simp))
  have hm (g : Series R) : Restricted.map 1 e hc g = coeffOp e.toAddMonoidHom hc g := by
    apply ext
    intro i
    rfl
  obtain ⟨a, b⟩ := h.natural (h.map e he) (h.monic.natDegree_map e) e.toAddMonoidHom hc
    (by simp) f
  rw [hm, hm]
  refine ⟨a, ?_⟩
  ext i
  simpa using congrArg (entry i) b

/-- A derivative equation on two unshifted coefficients survives both
division operations. In the application the two series are indexed by a
subset and by the same subset with one extra index. -/
theorem derivative (e : R →+* S) (he : ∀ x, ‖e x‖ ≤ ‖x‖) (hc : Continuous e)
    (D : R →+ S) (hD : Continuous D)
    (hd : ∀ x y, D (x * y) = e x * D y + D x * e y)
    (hp : ∀ i, D (P.coeff i) = 0)
    {f g : Series R} (heq : ∀ n, e (entry n g) = D (entry n f)) :
    (∀ n, e (entry n (h.quot g)) = D (entry n (h.quot f))) ∧
      ∀ n, e ((h.rem g).coeff n) = D ((h.rem f).coeff n) := by
  let : Nontrivial S := nontrivial_of_ne (1 : S) 0 (ne_of_apply_ne norm (by simp))
  have hfg : coeffOp e.toAddMonoidHom hc g = coeffOp D hD f := ext heq
  obtain ⟨a, b⟩ := h.natural (h.map e he) (h.monic.natDegree_map e) e.toAddMonoidHom hc
    (by simp) g
  obtain ⟨c, d⟩ := h.natural (h.map e he) (h.monic.natDegree_map e) D hD
    (by intro i x; rw [hd, hp, zero_mul, add_zero, Polynomial.coeff_map]) f
  rw [hfg] at a b
  constructor
  · intro n
    exact congrArg (entry n) (a.symm.trans c)
  · intro n
    simpa using congrArg (entry n) (b.symm.trans d)

end IntegralMonic
end ScottishThirty.Disc
end
