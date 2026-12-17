module
public import LocalPerfectoid.Questions.Q20.BoundaryPullback

/-! # Perfectoidness of the bounded shell ring with its boundary prescription -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TauCeti TauCeti.Huber TauCeti.Perfectoid Filter Topology

variable {E F : ℕ → Type} [∀ i, NormedCommRing (E i)]
  [∀ i, IsUltrametricDist (E i)] [∀ i, CompleteSpace (E i)] [∀ i, IsTateRing (E i)]
  {p : ℕ} [hp : Fact p.Prime] [∀ i, IsPerfectoidTateRing p (E i)]
  {c : ℝ} (w : ∀ i, Scale (E i) c)
  (hc : 0 < c) (hc' : c < 1) (hn : ∀ i, IsPowMul (‖·‖ : E i → ℝ))

include hc hc' hn w hp in
theorem Corona.of_perfectoid (h : ∀ i, ‖(1 : E i)‖ ≤ 1) [IsTateRing (Corona E h)]
    (hpr : ∀ i, ‖(p : E i)‖ ≤ c ^ p * c ^ p) :
    IsPerfectoidTateRing p (Corona E h) := by
  refine perfectoid h w hc hc' hn (fun i ↦ (hpr i).trans <|
    mul_le_of_le_one_right (pow_nonneg hc.le p) (pow_le_one₀ hc.le hc'.le)) ?_
  intro i x hx
  obtain ⟨y, hy, _⟩ := (w i).root_image (p := p) hc' (hn i) x hx
  exact ⟨y, hy.trans (hpr i)⟩

variable [∀ i, NormedCommRing (F i)] [∀ i, IsUltrametricDist (F i)]
  {Z : Type} [NormedCommRing Z] [IsUltrametricDist Z] [CompleteSpace Z]
  [IsTateRing Z] [IsPerfectoidTateRing p Z]
  {h : ∀ i, ‖(1 : E i)‖ ≤ 1}
  (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i) (θ : Z →+* Corona E h)
  (hl : ∀ i x, ‖L i x‖ ≤ ‖x‖) (hr : ∀ i x, ‖R i x‖ ≤ ‖x‖)
  (v : Scale Z c)
  (H : ∀ i, L i ((w i).u : E i) = R i ((w (i + 1)).u : E (i + 1)))
  (H' : Corona.red ((Box.scale h w).u : Box E h) = θ (v.u : Z))
  (k : ∀ i, ‖(1 : F i)‖ ≤ 1)
  (HF : ∀ i, IsPowMul (‖·‖ : F i → ℝ)) (HZ : IsPowMul (‖·‖ : Z → ℝ))

include H H' hn hc hc' HF HZ hp in
/-- Perfectoidness of the glued ring from perfectoid pieces and
a perfectoid boundary. Only the two maps on the boundary quotient
have to agree. A splitting at each finite stage with weights tending
towards the next overlap gives the required uniform correction. -/
theorem glued.perfectoid [CompleteSpace (glued L R θ)] [IsTateRing (glued L R θ)]
    (hθ : Continuous θ)
    (agree : ∀ z, Corona.map h k id tendsto_id L hl (θ z) =
      Corona.map h k (fun i ↦ i + 1) (tendsto_add_atTop_nat 1) R hr (θ z))
    {M K q : ℝ} (hm : 0 ≤ M) (hk : 0 ≤ K) (ht : 0 ≤ q) (hq : q * (M * K) < 1)
    (split : ∀ (i : ℕ) (w : F i), ∃ x : ∀ j, E j, (∀ j, ‖x j‖ ≤ M * ‖w‖) ∧
      (∀ j, i + 1 < j → x j = 0) ∧ (∀ j, j < i → adj L R x j = 0) ∧ adj L R x i = w)
    (weight : ∀ i, ∃ (a : ∀ j, E j) (b : F i),
      (∀ j, ‖a j‖ ≤ 1) ∧ (∀ j, j ≤ i → L j (a j) = R j (a (j + 1))) ∧
      L i (a i) * b = 1 ∧ ‖b‖ ≤ K ∧ ‖L (i + 1) (a (i + 1))‖ ≤ q)
    {s t : ℝ} (hs : 0 ≤ s) (hsc : s ≤ c) (hscale : M * K * s ≤ c)
    (hpz : ‖(p : Z)‖ ≤ c ^ p)
    (hpe : ∀ i, ‖(p : E i)‖ ≤ t) (hts : t < s ^ p) :
    IsPerfectoidTateRing p (glued L R θ) := by
  have ht' (i) := (hpe i).trans hts.le
  have hp' : ‖(p : Box E h)‖ ≤ t := Box.norm_le fun i ↦ by rw [map_natCast]; exact hpe i
  have hpc : ‖(p : Corona E h)‖ < s ^ p := by
    rw [← map_natCast (Corona.red (E := E) (h := h))]
    exact (Ideal.Quotient.norm_mk_le _ _).trans_lt (hp'.trans_lt hts)
  have hpg : ‖(p : glued L R θ)‖ ≤ c ^ p :=
    max_le ((hp'.trans hts.le).trans (pow_le_pow_left₀ hs hsc p)) hpz
  apply (glued.scale L R θ w v H H').perfectoid hc hc' (glued.pmul L R θ hn HZ) hpg
  intro x hx
  obtain ⟨a, ha, ha'⟩ := v.root_image (p := p) hc' HZ x.val.2 ((norm_snd_le _).trans hx)
  have hh := (ha' _ (Corona.scale h w) (Corona.pmul h hn) θ hθ).trans_lt hpc
  obtain ⟨b, hb⟩ := Corona.red_surj (θ a)
  have hy : ∀ᶠ i in atTop, ‖(Box.eval i b) ^ p - Box.eval i x.val.1‖ ≤ s ^ p := by
    rw [map_sub, map_pow, ← hb, ← x.property.2, ← map_pow, ← map_sub] at hh
    filter_upwards [Corona.eventually_lt hh] with i hi
    rw [map_sub, map_pow] at hi
    exact hi.le
  have hz : Tendsto (fun i ↦ ‖adj L R (fun j ↦ Box.eval j b) i‖) atTop (𝓝 0) := by
    have he := agree a
    rw [← hb, Corona.map_red, Corona.map_red] at he
    exact Corona.red_eq.mp he
  have frob (i) (y : E i) (hy : ‖y‖ ≤ 1) : ∃ u : E i, ‖u ^ p - y‖ ≤ s ^ p := by
    obtain ⟨u, hu, _⟩ := (w i).root_image (p := p) hc' (hn i) _ hy
    exact ⟨u, hu.trans (ht' i)⟩
  obtain ⟨z, he, hnz, hbz⟩ := roots L R hp.out h k
    (fun i y ↦ hn i y hp.out.pos) (fun i y ↦ HF i y hp.out.pos)
    (fun i ↦ contract_continuous _ (hl i)) (fun i ↦ contract_continuous _ (hr i)) hl hr
    hm hk ht hq split weight hs hsc hc'.le hscale ht' frob
    (fun i ↦ Box.eval i x.val.1) (fun i ↦ (Box.eval_le _ i).trans ((norm_fst_le _).trans hx))
    x.property.1 (fun i ↦ Box.eval i b) hy hz
  let z' := Box.ofFn h z (fun i ↦ (hnz i).1)
  have hz' : Corona.red z' = θ a := (Corona.red_eq.mpr hbz).symm.trans hb
  refine ⟨⟨(z', a), he, hz'⟩, ?_⟩
  change max ‖z' ^ p - x.val.1‖ ‖a ^ p - x.val.2‖ ≤ c ^ p
  refine max_le (Box.norm_le fun i ↦ ?_) (ha.trans hpz)
  rw [map_sub, map_pow]
  exact (hnz i).2

end ScottishTwenty.Shell
end
