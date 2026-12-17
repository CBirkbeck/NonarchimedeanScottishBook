module

public import LocalPerfectoid.Questions.Q36.Minima
public import LocalPerfectoid.Questions.Q36.Substitution

/-!
# Topology of the automorphism parameters

The proof of density of the complementary locus isolates its only input
from Kedlaya and Temkin, existence of a single proper continuous embedding.
It does not require an isometric embedding as input.
-/

@[expose] public section
noncomputable section
open Filter Topology

namespace ScottishBookTame

variable {K : Type} [NormedField K] (p : ℕ) [Fact p.Prime] [CharP K p]

def goodParameters (t : K) : Set K :=
  {x | ∀ m : ℕ, ∃ n : ℕ, Passes p t x (‖t‖ ^ m) n}

omit [Fact p.Prime] in
theorem good_isGδ (t : K) : IsGδ (goodParameters p t) := by
  rw [goodParameters, Set.ofPred_forall]
  apply IsGδ.iInter
  intro m
  apply IsOpen.isGδ
  simp only [Passes, Set.ofPred_exists]
  refine isOpen_iUnion fun n ↦ isOpen_iUnion fun A ↦ isOpen_iUnion fun i ↦ ?_
  have hr (j : Fin n) : Continuous (fun x : K ↦ row p A j x) :=
    continuous_finsetSum _ fun k _ ↦ continuous_const.mul (continuous_id.pow _)
  exact isOpen_lt (continuous_finsetSum _ fun j _ ↦ (hr j).mul continuous_const).norm
    ((hr i).norm.mul continuous_const)

variable [IsUltrametricDist K] [IsAlgClosed K]
variable (t : K) (ht : 0 < ‖t‖) (ht' : ‖t‖ < 1)
    (hd : Dense {z : K | IsAlgebraic (Subfield.closure ({t} : Set K)) z})

include ht ht' in
theorem mem_good_iff (x : K) :
    x ∈ goodParameters p t ↔ t ∈ closure
      {b : K | IsAlgebraic (Subfield.closure ({x} : Set K)) b} := by
  rw [Metric.mem_closure_iff]
  constructor
  · intro h ε hε
    obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε ht'
    obtain ⟨n, hn⟩ := h m
    obtain ⟨b, hb, hb'⟩ := passes_near p t x (pow_pos ht m) hn
    exact ⟨b, hb, hb'.trans hm⟩
  · intro h m
    exact (eventually_passes p t x (pow_pos ht m) (h _ (pow_pos ht m))).exists

variable [CompleteSpace K]

include ht ht' hd in
theorem good_iff_bijective (f : K →+* K) (hf : Continuous f) :
    f t ∈ goodParameters p t ↔ Function.Bijective f := by
  rw [mem_good_iff p t ht ht', Function.Bijective, and_iff_right f.injective,
    surjective_iff_mem_closure_alg f hf ht ht' hd]

def punctured (K : Type) [NormedField K] : Set K := {x : K | 0 < ‖x‖ ∧ ‖x‖ < 1}

omit [IsUltrametricDist K] [IsAlgClosed K] [CompleteSpace K] in
theorem isOpen_punctured : IsOpen (punctured K) :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

include ht ht' hd in
theorem algebraic_good {x : K} (hx : x ∈ punctured K)
    (ha : IsAlgebraic (Subfield.closure ({t} : Set K)) x) : x ∈ goodParameters p t := by
  obtain ⟨f, hf, rfl⟩ := PowerSubstitution.exists_continuous p t x ht ht' hx.1 hx.2 hd
  let E := Subfield.closure ({t} : Set K)
  have hle : E ≤ tame p t := Subfield.closure_le.mpr
    (Set.singleton_subset_iff.mpr (mem_tame p t))
  let : Algebra E (tame p t) := (Subfield.inclusion hle).toAlgebra
  have : IsScalarTower E (tame p t) K := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  exact (good_iff_bijective p t ht ht' hd f hf).mpr
    ⟨f.injective, tame_sufficient p t ht ht' hd f hf ((show IsAlgebraic E _ from ha).tower_top _)⟩

include ht ht' hd in
theorem good_dense {D : Set K} (ho : IsOpen D) (hD : D ⊆ punctured K) :
    Dense {x : D | x.val ∈ goodParameters p t} :=
  (hd.preimage ho.isOpenMap_subtypeVal).mono fun x hx ↦
    algebraic_good p t ht ht' hd (hD x.property) hx

include ht ht' hd in
theorem bad_meagre {D : Set K} (ho : IsOpen D) (hD : D ⊆ punctured K) :
    IsMeagre {x : D | x.val ∉ goodParameters p t} := by
  change {x : D | x.val ∈ goodParameters p t}ᶜᶜ ∈ residual D
  rw [compl_compl]
  exact residual_of_dense_Gδ ((good_isGδ p t).preimage continuous_subtypeVal)
    (good_dense p t ht ht' hd ho hD)

include ht ht' hd in
private theorem good_equiv {x : K} (hx : x ∈ punctured K) (hg : x ∈ goodParameters p t) :
    ∃ f : K ≃+* K, Continuous f ∧ Continuous f.symm ∧ f t = x := by
  obtain ⟨f, hf, rfl⟩ := PowerSubstitution.exists_continuous p t x ht ht' hx.1 hx.2 hd
  let e := RingEquiv.ofBijective f ((good_iff_bijective p t ht ht' hd f hf).mp hg)
  have h := (uniformEmbedding_of_parameter f hf ht ht').isEmbedding
  refine ⟨e, hf, h.continuous_iff.mpr ?_, rfl⟩
  change Continuous (e ∘ e.symm)
  simp only [Function.comp_def, RingEquiv.apply_symm_apply]
  exact continuous_id

include ht ht' hd in
/-- A single proper embedding gives proper embeddings approximating every
automorphism parameter. The middle automorphism can vary with the precision. -/
theorem approximate_proper (g : K →+* K) (hg : Continuous g) (hns : ¬ Function.Surjective g)
    {x : K} (hx : x ∈ punctured K) (hgood : x ∈ goodParameters p t)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y : K, y ∉ goodParameters p t ∧ dist y x < ε := by
  obtain ⟨σ, hσ, _, hσt⟩ := good_equiv p t ht ht' hd hx hgood
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hx.2
  have hy : g t ∈ punctured K := ⟨image_norm_pos g ht, image_norm_lt_one g hg ht'⟩
  let D := Metric.sphere (0 : K) ‖g t‖
  have hD : D ⊆ punctured K := by
    intro z hz
    have he : ‖z‖ = ‖g t‖ := by simpa [D, Metric.mem_sphere] using hz
    exact ⟨he.symm ▸ hy.1, he.symm ▸ hy.2⟩
  have ho : IsOpen D := IsUltrametricDist.isOpen_sphere _ hy.1.ne'
  obtain ⟨z, hz, hgoodz⟩ := Metric.dense_iff.mp (good_dense p t ht ht' hd ho hD)
    ⟨g t, by simp [D]⟩ _ (pow_pos hy.1 m)
  obtain ⟨τ, _, hτ, hτt⟩ := good_equiv p t ht ht' hd (hD z.property) hgoodz
  let u := σ.toRingHom.comp τ.symm.toRingHom
  have hu : Continuous u := hσ.comp hτ
  let v := u.comp g
  have hv : ¬ Function.Surjective v := by
    intro h
    apply hns
    intro a
    obtain ⟨b, hb⟩ := h (u a)
    exact ⟨b, u.injective hb⟩
  refine ⟨v t, fun h ↦ hv (((good_iff_bijective p t ht ht' hd v (hu.comp hg)).mp h).2), ?_⟩
  have hz' : ‖(z : K)‖ = ‖g t‖ := by simp [D]
  have he : ‖g t - z.val‖ < ‖z.val ^ m‖ := by
    rw [norm_pow, hz', ← dist_eq_norm, dist_comm]
    exact hz
  have hu' := image_norm_lt u hu he
  have huz : u z.val = x := by
    change σ (τ.symm z.val) = x
    rw [← hτt, RingEquiv.symm_apply_apply, hσt]
  rw [map_sub, map_pow, huz, norm_pow] at hu'
  rw [dist_eq_norm]
  exact hu'.trans hm

include ht ht' hd in
theorem bad_dense (g : K →+* K) (hg : Continuous g) (hns : ¬ Function.Surjective g)
    {D : Set K} (ho : IsOpen D) (hD : D ⊆ punctured K) :
    Dense {x : D | x.val ∉ goodParameters p t} := by
  intro a
  apply closure_minimal (s := {x : D | x.val ∈ goodParameters p t}) _ isClosed_closure
    (good_dense p t ht ht' hd ho hD a)
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp ho x.val x.property
  obtain ⟨y, hy, hy'⟩ := approximate_proper p t ht ht' hd g hg hns (hD x.property) hx
    (lt_min hδ hε)
  obtain ⟨h1, h2⟩ := lt_min_iff.mp hy'
  exact ⟨⟨y, hb h1⟩, hy, by exact (dist_comm x.val y).trans_lt h2⟩

end ScottishBookTame
end
