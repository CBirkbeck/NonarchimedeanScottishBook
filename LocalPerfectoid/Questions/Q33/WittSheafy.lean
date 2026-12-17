module

public import LocalPerfectoid.Questions.Q33.WittTopology
public import TauCeti.AlgebraicGeometry.AdicSpace.Spa.StructurePresheaf.SheafyRing

/-! # Transport of sheafiness to the actual adic topological ring -/

public section
namespace ScottishThirtyThree.Witt

open TauCeti.Huber

private theorem sheafy_congr {R : Type*} [CommRing R]
    {u₁ u₂ : UniformSpace R} [hg₁ : @IsUniformAddGroup R u₁ _]
    [ht₁ : @IsTopologicalRing R u₁.toTopologicalSpace _]
    [hh₁ : @IsHuberRing R _ u₁.toTopologicalSpace ht₁]
    [hg₂ : @IsUniformAddGroup R u₂ _]
    [ht₂ : @IsTopologicalRing R u₂.toTopologicalSpace _]
    [hh₂ : @IsHuberRing R _ u₂.toTopologicalSpace ht₂]
    (ht : u₁.toTopologicalSpace = u₂.toTopologicalSpace) :
    @IsSheafyRing R _ u₁ hg₁ ht₁ hh₁ → @IsSheafyRing R _ u₂ hg₂ ht₂ hh₂ :=
  (@isSheafyRing_iff_of_ringEquiv R _ u₁ hg₁ ht₁ hh₁ R _ u₂ hg₂ ht₂ hh₂
    (RingEquiv.refl R)
    (@continuous_def R R u₁.toTopologicalSpace u₂.toTopologicalSpace _ |>.mpr fun _ hs ↦ ht ▸ hs)
    (@continuous_def R R u₂.toTopologicalSpace u₁.toTopologicalSpace _ |>.mpr fun _ hs ↦
      ht.symm ▸ hs)).mp

variable (p : ℕ) [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
    (x : S) [IsHausdorff (Ideal.span {x}) S]

local notation "W" => WittVector p S

/-- The normed presentation yields sheafiness for the adic topology. -/
theorem sheafy :
    (letI := normed p x
     letI := huber p x
     IsSheafyRing W) →
    (letI : WithIdeal W := ⟨ideal p x⟩
     letI := isHuberRing_adicTopology _ (fg p x)
     IsSheafyRing W) :=
  @sheafy_congr W _
    (letI := normed p x; inferInstance)
    (letI : WithIdeal W := ⟨ideal p x⟩; inferInstance)
    (letI := normed p x; (inferInstance : IsUniformAddGroup W))
    (letI := normed p x; (inferInstance : IsTopologicalRing W))
    (huber p x)
    (letI : WithIdeal W := ⟨ideal p x⟩; (inferInstance : IsUniformAddGroup W))
    (letI : WithIdeal W := ⟨ideal p x⟩; (inferInstance : IsTopologicalRing W))
    (isHuberRing_adicTopology _ (fg p x))
    (isAdic p x)

end ScottishThirtyThree.Witt
