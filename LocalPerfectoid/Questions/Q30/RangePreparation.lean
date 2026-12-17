module

public import LocalPerfectoid.Questions.Q30.RangeDisc
public import LocalPerfectoid.Questions.Q30.MonicPerturbation

/-!
# Ordinary monic multiples suffice on the uniform chart

Square the entire division equation in the ordinary algebra. Both the
cofactor and the polynomial then belong to the actual horizontal ring.
The polynomial has square coefficients even if the original multiplier
was unrelated to the scalar disc.
-/

@[expose] public section
namespace ScottishThirty.Disc

theorem close_monic {R : Type} [NormedCommRing R] [NormOneClass R] [IsUltrametricDist R]
    (x : Series R) (d : ℕ) (hb : ‖x‖ ≤ 1) (hd : ‖entry d x - 1‖ < 1)
    (ht : ∀ i > d, ‖entry i x‖ < 1) :
    ∃ P : Polynomial R, IntegralMonic P ∧ P.natDegree = d ∧ ‖x - poly P‖ < 1 := by
  have : Nontrivial R := NormOneClass.nontrivial
  let y := PowerSeries.mk fun n ↦ entry n x
  let z := PowerSeries.trunc d y
  let p := (Polynomial.X : Polynomial R)^d
  have he : z.degree < p.degree := by
    dsimp only [p]
    rw [Polynomial.degree_X_pow]
    exact PowerSeries.degree_trunc_lt _ _
  have hp (i : ℕ) : (p+z).coeff i = if i < d then entry i x else if i = d then 1 else 0 := by
    simp only [p,z,y,Polynomial.coeff_add,Polynomial.coeff_X_pow,PowerSeries.coeff_trunc,
      PowerSeries.coeff_mk]
    by_cases hi : i < d
    · rw [ite_eq_right hi.ne,ite_eq_left hi,zero_add]
    simp only [ite_eq_right hi,add_zero]
  refine ⟨p+z,⟨(Polynomial.monic_X_pow d).add_of_left he,?_⟩,?_,?_⟩
  · intro i
    rw [hp]
    split
    · exact (entry_bound _ _).trans hb
    split <;> simp
  · rw [Polynomial.natDegree_add_eq_left_of_degree_lt he]
    exact Polynomial.natDegree_X_pow d
  obtain ⟨i,hi⟩ := exists_entry_norm (x - poly (p+z))
  rw [← hi,map_sub,entry_poly,hp]
  split
  · simp
  split
  · subst i
    exact hd
  rw [sub_zero]
  exact ht i (by omega)

end ScottishThirty.Disc

namespace ScottishThirty.Deformation.Range
open Annulus Disc Radii Patching
variable {F : Type} [Field F] [CharP F 2] {l r : ℝ} {n : ℕ}

theorem noetherian_dvd {A : Type*} [CommRing A] {x y : A} (hd : x ∣ y)
    (hy : IsNoetherianRing (A ⧸ Ideal.span {y})) :
    IsNoetherianRing (A ⧸ Ideal.span {x}) := by
  have hh : Ideal.span {y} ≤ (Ideal.span {x}).comap (RingHom.id A) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_span_singleton.mpr hd
  exact isNoetherianRing_of_surjective _ _ (Ideal.quotientMap _ _ hh)
    (Ideal.quotientMap_surjective Function.surjective_id)

variable (hl : l < b) (h : l ≤ r)
  (hs : ∀ (c : Coeff F l r n) (d : WithVars F l r n), c ≠ 0 →
    asDisc F l r n d = C (c^2) → IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {d}))

include hl h hs in
theorem noetherian_monic_multiple (g : WithVars F l r n)
    {P : Polynomial (Coeff F l r n)} (hP : IntegralMonic P)
    (hd : asDisc F l r n g ∣ poly P) :
    IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {g}) := by
  let := section_char F l r
  let := Restricted.gauss_char n (SectionRing F l r)
  have hp (i : ℕ) : ∃ a, (P ^ 2).coeff i = a^2 := by
    rw [← entry_poly,map_pow]
    exact entry_square i (poly P)
  obtain ⟨a,ha,hn⟩ := monic_quotient hl h hs (hP.pow 2) hp
  obtain ⟨y,hy⟩ := hd
  obtain ⟨z,hz⟩ := asDisc_square y
  apply noetherian_dvd _ hn
  refine ⟨g*z,asDisc_isometry.injective ?_⟩
  rw [ha,map_pow,hy,mul_pow,map_mul,map_mul,hz,sq,mul_assoc]

include hl h hs in
theorem noetherian_distinguished (g : WithVars F l r n)
    (x : Series (Coeff F l r n)) (hx : asDisc F l r n g ∣ x)
    (d : ℕ) (hb : ‖x‖ ≤ 1) (hd : ‖entry d x - 1‖ < 1)
    (ht : ∀ i > d, ‖entry i x‖ < 1) :
    IsNoetherianRing (WithVars F l r n ⧸ Ideal.span {g}) := by
  obtain ⟨_,hp,_,he⟩ := close_monic x d hb hd ht
  obtain ⟨_,hq,_,hdiv⟩ := hp.prepare x he
  exact noetherian_monic_multiple hl h hs g hq (hx.trans hdiv)

end ScottishThirty.Deformation.Range
