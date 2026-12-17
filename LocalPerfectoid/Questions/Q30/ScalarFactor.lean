module

public import LocalPerfectoid.Questions.Q30.FactorFinite

/-!
# Generic primes by scalar square remainders

Let a domain lie in an ordinary disc over R and contain the polynomials
over a smaller coefficient ring S. Suppose squares land in the scalar
disc. For each factor q away from X of a scalar integral monic P we
reduce finite generation of its prime to scalar quotients and exact
division. In particular there is no hypothesis about the derivations
of q, the residue field, or the multiplicity after base change.
-/

@[expose] public section
noncomputable section
namespace ScottishThirty.QuadraticFactor
open Disc Deformation Patching Polynomial
variable {A : Type*} [CommRing A] [IsDomain A]
  {S R : Type} [NormedCommRing S] [IsUltrametricDist S] [NormOneClass S]
  [CompleteSpace S] [IsDomain S] [NormedCommRing R] [IsUltrametricDist R]
  [NormOneClass R] [CompleteSpace R] [IsDomain R]
  {L : Type*} [Field L] [Algebra S L] [IsFractionRing S L]
  (σ : S →+* R) (hi : Function.Injective σ) (hb : ∀ x, ‖σ x‖ ≤ ‖x‖) (hc : Continuous σ)
  (e : A →+* Series R) (sqMap : A →+* Series S)
  (hsq : ∀ x, Restricted.map 1 σ hc (sqMap x) = (e x) ^ 2)
  {P : S[X]} (hP : IntegralMonic P) {q : L[X]}
  (hm : q.Monic) (hp : Prime q) (hdiv : q ∣ P.map (algebraMap S L)) (hq : q.coeff 0 ≠ 0)
  (hpol : ∀ b : S[X], poly (b.map σ) ∈ e.range)
  (hs : ∀ (c : S) (d : A), c ≠ 0 → e d = poly (Polynomial.C (σ c)) →
    IsNoetherianRing (A ⧸ Ideal.span {d}))
  (hcan : ∀ u x : A, entry 0 (e u) ≠ 0 → e u ∣ e x → u ∣ x)

include hi hb hc hsq hm hdiv hq hpol hs hcan in
theorem fg_second {J : Ideal A}
    (hJ : ∀ x, x ∈ J ↔ q^2 ∣ ((hP.pow 3).rem (sqMap x)).map (algebraMap S L)) : J.FG := by
  let ι := algebraMap R (FractionRing R)
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let τ : L →+* FractionRing R := IsFractionRing.lift (g := ι.comp σ) (hι.comp hi)
  have he : ι.comp σ = τ.comp (algebraMap S L) := by
    ext x
    exact (IsFractionRing.lift_algebraMap (K := L) (g := ι.comp σ) (hι.comp hi) x).symm
  have hd : q.map τ ∣ (P.map σ).map ι := by
    rw [map_map,he,← map_map]
    exact Polynomial.map_dvd τ hdiv
  apply fg_factor σ ι τ hι he e (hP.map σ hb) hm hd hq hpol hs hcan
  intro x
  have ha : ((hP.map σ hb).pow 3).rem ((e x)^2) = ((hP.pow 3).rem (sqMap x)).map σ := by
    have h := ((hP.pow 3).restriction σ hb hc (sqMap x)).2
    rw [hsq] at h
    simpa only [Polynomial.map_pow] using h
  rw [hJ,← rem_square_dvd_iff ι (hP.map σ hb) hd ((hP.map σ hb).pow 3),ha,
    map_map,he,← map_map,← Polynomial.map_pow,map_dvd_map']

include hi hb hc hsq hm hp hdiv hq hpol hs hcan in
theorem fg_generic {I : Ideal A} (hn : IsNoetherianRing (A ⧸ I))
    (hI : ∀ x, x ∈ I ↔ q ∣ (hP.rem (sqMap x)).map (algebraMap S L)) : I.FG := by
  let ι := algebraMap S L
  let F := (mapRingHom ι).toAddMonoidHom.comp ((hP.pow 3).rem.comp sqMap.toAddMonoidHom)
  have hmul (x y : A) : q ^ 3 ∣ F (x*y) - F x * F y := by
    change q ^ 3 ∣ ((hP.pow 3).rem (sqMap (x*y))).map ι -
      ((hP.pow 3).rem (sqMap x)).map ι * ((hP.pow 3).rem (sqMap y)).map ι
    rw [_root_.map_mul sqMap]
    exact rem_mul_pow_dvd ι hdiv (hP.pow 3) le_rfl _ _
  have h₁ : I = Truncated.level F q 1 (by decide) hmul := by
    ext x
    rw [hI]
    change _ ↔ q ^ 1 ∣ ((hP.pow 3).rem (sqMap x)).map ι
    rw [pow_one]
    exact (rem_dvd_iff_of_dvd ι hP hdiv (hP.pow 3) (dvd_pow_self _ (by decide)) _).symm
  rw [h₁] at hn ⊢
  apply Truncated.fg F q hmul hp hn
  exact fg_second σ hi hb hc e sqMap hsq hP hm hdiv hq hpol hs hcan (fun _ ↦ Iff.rfl)

end ScottishThirty.QuadraticFactor
end
