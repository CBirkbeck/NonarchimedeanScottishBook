module
public import LocalPerfectoid.Questions.Q25.LocalOpen

/-! # Replacing a locally pulled back section by an actual fraction -/

@[expose] public section
noncomputable section
namespace ScottishTwentyFive.Eventual.Local

open TauCeti TauCeti.Huber TauCeti.Perfectoid TauCeti.ValuationSpectrum Function

open CategoryTheory Topology TopologicalSpace UniformSpace
open TauCeti.Huber.PairOfDefinition
open ScottishTwentyOne.Tilde

variable {A : Type} [NormedCommRing A] [IsUltrametricDist A] [CompleteSpace A] [IsTateRing A]
    {B : Type} [CommRing B] [UniformSpace B] [IsUniformAddGroup B]
    [IsTopologicalRing B] [CompleteSpace B] [T2Space B] [IsTateRing B]
    (S : Pair B) (hs : IsSheafyForEveryPresentation S.plus)
    (Q : PairOfDefinition B) (hQ : Q.ringOfDefinition ≤ S.plus)
    (P : PairOfDefinition A)

theorem strict_pullback {R S : Type} [CommRing R] [CommRing S] (φ : R →+* S)
    {x : Spv R} {y : Spv S} (h : comap φ y = x) (a b : R) :
    y.valuation (φ a) < y.valuation (φ b) ↔ x.valuation a < x.valuation b := by
  rw [← h, lt_iff_not_ge, lt_iff_not_ge, valuation_le_iff, valuation_le_iff, comap_vle]

theorem strict_open {R E : Type} [CommRing R] [TopologicalSpace R]
    [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] (x : Spv E) (hx : x.IsContinuous)
    (φ : R →+* E) (hφ : Continuous φ) (a : E) (m : ℕ) :
    IsOpen {b : R | x.valuation (a - (φ b) ^ m) < 1} := by
  have h := Valuation.isContinuous_def.mp ((isContinuous_def _).mp hx) 1
  rw [map_one] at h
  exact h.preimage (continuous_const.sub (hφ.pow m))

section Pull
variable (φ : A →+* B) (hc : Continuous φ)
    (hp : ∀ a ∈ powerBoundedSubring A, φ a ∈ S.plus)
    {V : Opens (Space A)} (h : ⊤ ≤ (Opens.map (spaComapTopHom φ hc hp)).obj V)

/-- At a given point an approximation by an actual section over an arbitrary open
implies an equally good power approximation by a fraction of global functions. -/
theorem replace_section (y : spa S.plus) (a : A) (b : B) (m : ℕ)
    (hb : coeff S Q ⊤ b ∈ Set.range (pull S hs Q hQ P φ hc hp h))
    (ht : y.val.valuation (φ a - b ^ m) < 1) :
    ∃ u v : A, (comap φ y.val).valuation (a * v ^ m - u ^ m) < (comap φ y.val).valuation
    (v ^ m) := by
  let F := spaComapTopHom φ hc hp
  have hy : F y ∈ V := h (TopologicalSpace.Opens.mem_top y)
  obtain ⟨p, hp', hy', hle⟩ := exists_presentation_mem_spaBasicOpen_le P hy
  let W := spaBasicOpen (powerBoundedSubring A) p.num p.den
  obtain ⟨q, hq, hyq, hU⟩ := exists_presentation_mem_spaBasicOpen_le Q
    (show y ∈ (Opens.map F).obj W from hy')
  let U := spaBasicOpen S.plus q.num q.den
  obtain ⟨w, hw, hwy⟩ := section_point S Q hQ q hq y hyq
  obtain ⟨s, hs'⟩ := restrict_pull S hs Q hQ P φ hc hp h hle hU b hb
  let j := pull S hs Q hQ P φ hc hp hU
  let ι := coeff S Q U
  have hι (a : A) : j (scalar P W a) = ι (φ a) :=
    pull_scalar S hs Q hQ P φ hc hp hU a
  obtain ⟨hu, hd⟩ := fractions P p.num p.den hp'
  have hne : {c : Sections P W | w.valuation (ι (φ a) - (j c) ^ m) < 1}.Nonempty := by
    refine ⟨s, ?_⟩
    change w.valuation (ι (φ a) - (j s) ^ m) < 1
    rw [show j s = ι b from hs', ← map_pow, ← map_sub]
    exact (valuation_map_lt_one_iff hwy _).mpr ht
  obtain ⟨c, hc', k, u, hu'⟩ := hd.inter_open_nonempty _
    (strict_open w hw j (pull_cont S hs Q hQ P φ hc hp hU) (ι (φ a)) m) hne
  change w.valuation (ι (φ a) - (j c) ^ m) < 1 at hc'
  let v := p.den ^ k
  have hv : IsUnit (ι (φ v)) := by rw [← hι]; unfold v; rw [map_pow]; exact (hu.pow k).map j
  have he : j c * ι (φ v) = ι (φ u) := by
    rw [← hι, ← map_mul, show scalar P W v = scalar P W p.den ^ k from map_pow _ _ _, hu', hι]
  have hpos : 0 < w.valuation (ι (φ v)) ^ m := pow_pos
    (pos_of_ne_zero (hv.map w.valuation).ne_zero) _
  refine ⟨u, v, ?_⟩
  apply (strict_pullback (ι.comp φ) (by rw [← ValuationSpectrum.comap_comap, hwy]) _ _).mp
  simp only [RingHom.comp_apply, map_sub, map_mul, map_pow]
  rw [← he, mul_pow, ← sub_mul, map_mul, map_pow]
  exact mul_lt_of_lt_one_left hpos hc'
end Pull

end ScottishTwentyFive.Eventual.Local
end
