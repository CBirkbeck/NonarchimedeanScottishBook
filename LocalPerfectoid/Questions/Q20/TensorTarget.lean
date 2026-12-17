module
public import LocalPerfectoid.Questions.Q20.ScalePrefix
public import LocalPerfectoid.Questions.Q20.OpenEtale
public import LocalPerfectoid.Questions.Q20.OpenUniform
public import LocalPerfectoid.Questions.Q20.ShellDetect

/-! # The target obtained from the finite algebras of the shells -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell
open TensorProduct Solvable SwanObject Function TauCeti TauCeti.Huber TauCeti.Perfectoid Topology
  UniformSpace Polynomial

open Filter OpenTensor

variable {p : ℕ} [hp : Fact p.Prime] {A B Z W : Type}
    [NormedCommRing A] [CompleteSpace A] [IsTateRing A] [IsPerfectoidTateRing p A]
    [CommRing B] [Algebra A B] [Module.Finite A B]
    [NormedCommRing Z] [IsUltrametricDist Z]
    [CommRing W] [UniformSpace W] [IsUniformAddGroup W] [IsTopologicalRing W]
    [IsTateRing W] [CompleteSpace W] [T2Space W] [IsPerfectoidTateRing p W] [Algebra Z W]
    (G : Type) [Group G] [Fintype G] [MulSemiringAction G B] [SMulCommClass G A B]
    [Algebra.IsInvariant A B G] [MulSemiringAction G W] [ContinuousConstSMul G W]
    [SMulCommClass G Z W] [Algebra.IsInvariant Z W G]
    (hi : Injective (algebraMap A B)) (hZ : IsEmbedding (algebraMap Z W))
    {U V E F : ℕ → Type} [∀ i, NormedCommRing (U i)] [∀ i, NormedCommRing (V i)]
    [∀ i, NormedCommRing (E i)] [∀ i, NormedCommRing (F i)] [∀ i, IsUltrametricDist (E i)]
    [∀ i, Algebra A (E i)] [∀ i, Algebra A (F i)]
    [∀ i, IsTateRing (E i)] [∀ i, CompleteSpace (E i)] [∀ i, IsPerfectoidTateRing p (E i)]
    [∀ i, IsTateRing (F i)] [∀ i, CompleteSpace (F i)] [∀ i, IsPerfectoidTateRing p (F i)]

local notation "H" => (fun i : ℕ ↦ E i ⊗[A] B)
local notation "J" => (fun i : ℕ ↦ F i ⊗[A] B)

variable {c M : ℝ} (w : Scale A c) (hc : 0 < c) (hc' : c < 1)
    (v : ∀ i, Scale (E i) c) (u : ∀ i, Scale (F i) c) (v₀ : Scale Z c)
    (z : A →+* Z) (hz : Surjective z)
    (hv : ∀ i, algebraMap A (E i) w.u = ((v i).u : E i)) (hu : ∀ i, algebraMap A (F i) w.u =
      ((u i).u : F i))
    (hv₀ : z w.u = (v₀.u : Z))
    (hE : ∀ i, IsPowMul (‖·‖ : E i → ℝ)) (hF : ∀ i, IsPowMul (‖·‖ : F i → ℝ))
    (h₀ : IsPowMul (‖·‖ : Z → ℝ))
    (L : ∀ i, E i →+* F i) (R : ∀ i, E (i + 1) →+* F i)
    (hL : ∀ i x, L i (algebraMap A (E i) x) = algebraMap A (F i) x)
    (hR : ∀ i x, R i (algebraMap A (E (i + 1)) x) = algebraMap A (F i) x)
    (cl : ∀ i, Continuous (L i)) (cr : ∀ i, Continuous (R i))
    (D : BaseCuts U V (fun i ↦ algebraMap A (E i)) z L R M) (hm : 0 ≤ M)
      (hbase : DetectsNorm (fun i ↦ algebraMap A (E i)) z)
    (b : B →+* W) (hb : ∀ x, b (algebraMap A B x) = algebraMap Z W (z x))
    (hbg : ∀ (g : G) x, b (g • x) = g • b x)
    (d : powerBoundedSubring A) (hbd : BoundaryExtends p (d : A) b)
    (hd : (p : A) ∣ (d : A)) (hd' : ∀ i, IsUnit (algebraMap A (E i) d))
    (he : ∀ (S : Type) [CommRing S] [Algebra A S], IsUnit (algebraMap A S d) →
      Algebra.Etale S (S ⊗[A] B))
    (hA : ∀ x : powerBoundedSubring A, ‖(x : A)‖ ≤ 1)
    (hpA : ‖(p : A)‖ ≤ c ^ (8 * p))
    (e : ℕ → ℕ) (hne : ∀ i, 6 * p ^ (e i) ≤ p ^ (e (i + 1)))
    (ht : Tendsto (fun i : ℕ ↦ ‖algebraMap A (E i) d‖) atTop (𝓝 0))
    (hd₁ : ∀ i, ‖L i (algebraMap A (E i) d)‖ ≤ c ^ (p ^ (e i)))
    (hd₂ : ∀ i, ∃ y : F i, L i (algebraMap A (E i) d) * y = 1 ∧ ‖y‖ ≤ (c ^ (p ^ (e i)))⁻¹)

local notation "l" => (fun i : ℕ ↦ change A B (L i) (hL i))
local notation "r" => (fun i : ℕ ↦ change A B (R i) (hR i))
local notation "s" => (fun i : ℕ ↦ algebraMap (F i) (J i))

include hL hR hi hZ hc hc' hz hv hu hv₀ hE hF h₀ cl cr D hm hbase hb hbg hbd hd hd' he hA hpA hne ht
  hd₁ hd₂

set_option maxRecDepth 6400 in
theorem tensor_target (ap : EtaleAscent p)
    (split :
      letI : ∀ i, UniformSpace (H i) := fun i : ℕ ↦ finiteUniform (E i) (H i)
      letI : ∀ i, UniformSpace (J i) := fun i : ℕ ↦ finiteUniform (F i) (J i)
      ∀ i (y : J i), IsPowerBounded y →
        ∃ x : ∀ j, H j, (∀ j, IsPowerBounded (x j)) ∧ (∀ j, i + 1 < j → x j = 0) ∧
        (∀ j, j < i → l j (x j) - r j (x (j + 1)) = 0) ∧
        l i (x i) - r i (x (i + 1)) = s i (algebraMap A (F i) w.u) * y) :
    HasTarget p G A B := by
  have : ∀ i, IsUniform (E i) := fun _ ↦ IsPerfectoidTateRing.isUniform p
  have : ∀ i, IsUniform (F i) := fun _ ↦ IsPerfectoidTateRing.isUniform p
  have : IsUniform W := IsPerfectoidTateRing.isUniform p
  have hf (i : ℕ) : IsUnit (algebraMap A (F i) d) := transfer_unit A (L i) (hL i) (hd' i)
  let : ∀ i, UniformSpace (H i) := fun i : ℕ ↦ finiteUniform (E i) (H i)
  let : ∀ i, UniformSpace (J i) := fun i : ℕ ↦ finiteUniform (F i) (J i)
  obtain ⟨hg, hrt, hmt, htate, h₂, hhc, hun⟩ := open_uniform_family he E hd'
  obtain ⟨jg, jrt, jmt, jtate, j₂, jhc, jun⟩ := open_uniform_family he F hf
  have : ∀ i, IsPerfectoidTateRing p (H i) :=
    fun i : ℕ ↦ ap.tensor p hd (hd' i) (he _ (hd' i))
  have : ∀ i, IsPerfectoidTateRing p (J i) := fun i : ℕ ↦ ap.tensor p hd (hf i) (he _ (hf i))
  obtain ⟨ha, hcomm, hinv, ja, jcomm, jinv, hih, hij, hll, hrr, hgl, hgr, hfa, hfg, hmatch⟩ :=
    open_cuts p G hi hd L R hL hR hd'
  have ph (i : ℕ) := ((v i).pseudo hc').map (continuous_algebraMap (E i) (H i))
  have pj (i : ℕ) := ((u i).pseudo hc').map (continuous_algebraMap (F i) (J i))
  have pw := (v₀.pseudo hc').map hZ.continuous
  let : ∀ i, NormedCommRing (H i) := fun i : ℕ ↦ normalized (ph i) hc hc'
  let : ∀ i, NormedCommRing (J i) := fun i : ℕ ↦ normalized (pj i) hc hc'
  let := normalized pw hc hc'
  have : ∀ i, IsUltrametricDist (H i) := fun i : ℕ ↦ normalized_ultra (ph i) hc hc'
  have : ∀ i, IsUltrametricDist (J i) := fun i : ℕ ↦ normalized_ultra (pj i) hc hc'
  have := normalized_ultra pw hc hc'
  let wh (i : ℕ) := normalizedScale (ph i) hc hc'
  let wj (i : ℕ) := normalizedScale (pj i) hc hc'
  let ww := normalizedScale pw hc hc'
  have nh (i : ℕ) := normalized_pow (ph i) hc hc'
  have nj (i : ℕ) := normalized_pow (pj i) hc hc'
  have nw := normalized_pow pw hc hc'
  have hhv (i) : l i ((wh i).u : H i) = ((wj i).u : J i) := by
    change l i (algebraMap (E i) (H i) (v i).u) = s i (u i).u
    rw [hll, ← hv, hL, hu]
  have hhu (i) : r i ((wh (i + 1)).u : H (i + 1)) = ((wj i).u : J i) := by
    change r i (algebraMap (E (i + 1)) (H (i + 1)) (v (i + 1)).u) = s i (u i).u
    rw [hrr, ← hv, hR, hu]
  have heq (i) (x : E i) : ‖algebraMap (E i) (H i) x‖ = ‖x‖ :=
    ((v i).isometry (wh i) hc hc' (hE i) (nh i) _ rfl
      (open_embedding G (hih i)
        (open_nat_unit p (E i) hd (hd' i) Fintype.card_pos)).isInducing).norm_map_of_map_zero
        (map_zero _) x
  have heq₀ (x : Z) : ‖algebraMap Z W x‖ = ‖x‖ :=
    (v₀.isometry ww hc hc' h₀ nw _ rfl hZ.isInducing).norm_map_of_map_zero (map_zero _) x
  have hact (g : G) (i) (x : H i) : ‖g • x‖ ≤ ‖x‖ :=
    (wh i).contract (wh i) hc hc' (nh i) (nh i) (MulSemiringAction.toRingHom G (H i) g)
      ((MulSemiringAction.toAlgHom (E i) (H i) g).commutes (v i).u)
      (continuous_smul (S := E i) G g) x
  have hact₀ (g : G) (x : W) : ‖g • x‖ ≤ ‖x‖ :=
    ww.contract ww hc hc' nw nw (MulSemiringAction.toRingHom G W g)
      ((MulSemiringAction.toAlgHom Z W g).commutes v₀.u) (continuous_const_smul g) x
  have hcl (i : ℕ) := (wh i).contract (wj i) hc hc' (nh i) (nj i) (l i) (hhv i)
    (change_continuous (L i) (hL i) (cl i))
  have hcr (i : ℕ) := (wh (i + 1)).contract (wj i) hc hc' (nh (i + 1)) (nj i) (r i) (hhu i)
    (change_continuous (R i) (hR i) (cr i))
  have hs (i : ℕ) := (u i).contract (wj i) hc hc' (hF i) (nj i) (s i) rfl
    (continuous_algebraMap _ _)
  obtain ⟨y, hy⟩ := exists_parameter A
  apply (statement_iff_target p G hi y hy).mp
  refine of_radii l r
    (fun i ↦ algebraMap A (E i)) z D hm hz hbase heq heq₀ s hij hll hrr hact hact₀ hgl hgr hi
    wh wj ww hc hc' nh nj nw hcl hcr (fun i : ℕ ↦ incl A B (E i)) b hfa hb hfg hbg hmatch
    (algebraMap A B w.u) ?_ ?_ d ht hbd hA hpA e hne hd₁ hd₂ hs ?_ y hy
  · intro i
    exact (hfa i w.u).trans (congrArg (algebraMap (E i) (H i)) (hv i))
  · exact (hb w.u).trans (congrArg (algebraMap Z W) hv₀)
  · intro i
    apply scale_prefix l r wh wj hc hc' nh nj hhv hhu
    intro x hx
    obtain ⟨k, hk, hk₀, hk₁, hk₂⟩ := split i x hx
    exact ⟨k, hk, hk₀, hk₁, hk₂.trans (congrArg (fun t ↦ s i t * x) (hu i))⟩

end ScottishTwenty.Shell
end
