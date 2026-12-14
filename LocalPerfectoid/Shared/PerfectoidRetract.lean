module

public import LocalPerfectoid.Shared.CompareChar
public import TauCeti.RingTheory.Perfectoid.Basic

/-!
# Perfectoidness of a continuous retract

The mixed-characteristic comparison argument does not require a compatible
coefficient field. The pseudouniformizer maps through the retraction, and
surjectivity of Frobenius modulo p descends on the actual power-bounded rings.
-/

public section
namespace LocalPerfectoid.ScottishBook
open TauCeti.Huber TauCeti.Perfectoid

theorem perfectoid_of_continuous_retract (p : ℕ) [Fact p.Prime]
    {R S : Type*} [CommRing R] [UniformSpace R] [IsUniformAddGroup R]
    [IsTopologicalRing R] [IsTateRing R] [CompleteSpace R] [T2Space R]
    [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S]
    [IsPerfectoidTateRing p S]
    (i : R →+* S) (r : S →+* R) (hi : Continuous i) (hr : Continuous r)
    (he : r.comp i = RingHom.id R) : IsPerfectoidTateRing p R := by
  have left (x : R) : r (i x) = x := RingHom.congr_fun he x
  have hmem : ∀ a ∈ powerBoundedSubring R, i a ∈ powerBoundedSubring S :=
    fun _ ha ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp ha).map_of_isTateRing hi.continuousAt)
  have hu : IsUniform R := by
    apply isUniform_iff_isBounded_powerBoundedSubring.mpr
    have hb := IsPerfectoidTateRing.isBounded_powerBoundedSubring (p := p) (R := S)
    apply (hb.image_of_isTateRing hr.continuousAt).subset
    exact fun x hx ↦ ⟨i x, hmem x hx, left x⟩
  let g := r.restrict (powerBoundedSubring S) (powerBoundedSubring R)
    (fun _ ha ↦ mem_powerBoundedSubring.mpr
      ((mem_powerBoundedSubring.mp ha).map_of_isTateRing hr.continuousAt))
  obtain ⟨w, hw, hd, -, -⟩ := IsPerfectoidTateRing.exists_pseudoUniformizer (p := p) (R := S)
  apply isPerfectoidTateRing_iff_frobenius_surjective_modP.mpr
  refine ⟨g w, hw.map hr, ?_, fun x ↦ ?_⟩
  · simpa only [map_pow, map_natCast] using map_dvd g hd
  · let a : powerBoundedSubring S := ⟨i x, hmem _ x.property⟩
    have ha : g a = x := Subtype.ext (left x)
    obtain ⟨y, hy⟩ := IsPerfectoidTateRing.exists_natCast_dvd_sub_pow (p := p) a
    exact ⟨g y, by simpa only [map_natCast, map_sub, map_pow, ha] using map_dvd g hy⟩

open LocalPerfectoid.Sparse

/-- For a rational chart whose structure map factors through a comparison
ring, perfectoidness of the corresponding completed comparison chart suffices.
The hypothesis concerns the pushed chart and does not concern its retract. -/
theorem perfectoid_chart_of_factor (p : ℕ) [Fact p.Prime]
    {A B : Type*} [CommRing A] [TopologicalSpace A] [IsTopologicalRing A]
    [IsTateRing A] [CommRing B] [UniformSpace B] [IsTopologicalRing B] [IsTateRing B]
    (c : RationalChart A) (P : PairOfDefinition A) (Q : PairOfDefinition B)
    (φ : A →+* B) (hφ : Continuous φ) (ψ : B →+* c.model P) (hψ : Continuous ψ)
    (he : ψ.comp φ = c.ι P)
    (h : IsPerfectoidTateRing p ((c.push φ).model Q)) : c.Perfectoid P p := by
  obtain ⟨f, g, hf, hg, -, -, hgf⟩ := c.retract_of_factor P Q φ hφ ψ hψ he
  exact perfectoid_of_continuous_retract p f g hf hg hgf

end LocalPerfectoid.ScottishBook
