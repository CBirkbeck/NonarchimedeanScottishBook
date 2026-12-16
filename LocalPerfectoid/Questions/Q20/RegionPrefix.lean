module
public import LocalPerfectoid.Questions.Q20.PrefixTensor
public import LocalPerfectoid.Questions.Q20.OpenUniform
public import LocalPerfectoid.Questions.Q20.OpenEtale
public import LocalPerfectoid.Questions.Q20.RegionValues

/-! # Integral splitting on the canonical finite étale shells -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree TauCeti.Perfectoid TensorProduct OpenTensor
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 6000

variable {A B : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] [CommRing B] [Algebra A B] [Module.Finite A B]
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
    (hπ : IsTopologicallyNilpotent (π:A)) (hn : Monotone n)
    (hd : (p:A) ∣ d)
    (he : ∀ (S : Type) [CommRing S] [Algebra A S], IsUnit (algebraMap A S d) →
      Algebra.Etale S (S ⊗[A] B))

local notation "H" => (fun i : ℕ ↦ E P π d n i ⊗[A] B)
local notation "J" => (fun i : ℕ ↦ F P π d n i ⊗[A] B)
local notation "D" => (fun i : ℕ ↦ U P π d n i ⊗[A] B)

include hd he in
/-- At every index, a single scalar multiple of every integral overlap
section admits an integral splitting supported on the finite prefix. -/
theorem prefix_split (ap : EtaleAscent p) :
    letI : ∀ i, Algebra A (E P π d n i) := fun i ↦ (a P π d n i).toAlgebra
    letI : ∀ i, Algebra A (F P π d n i) :=
      fun i ↦ (sectionMap (edge P π d (n i))).toAlgebra
    let l := fun i ↦ change A B (L P π d n hπ hn i) (res_apply (left P π d n hπ hn i))
    let r := fun i ↦ change A B (R P π d n hπ hn i) (res_apply (right P π d n hπ hn i))
    letI : ∀ i, UniformSpace (H i) := fun i ↦ finiteUniform (E P π d n i) (H i)
    letI : ∀ i, UniformSpace (J i) := fun i ↦ finiteUniform (F P π d n i) (J i)
    ∀ i (y : J i), IsPowerBounded y →
      ∃ x : ∀ j, H j, (∀ j, IsPowerBounded (x j)) ∧ (∀ j, i+1 < j → x j = 0) ∧
        (∀ j, j < i → l j (x j) - r j (x (j+1)) = 0) ∧
        l i (x i) - r i (x (i+1)) =
          algebraMap (F P π d n i) (J i) (algebraMap A (F P π d n i) (π:A)) * y := by
  let : ∀ i, Algebra A (E P π d n i) := fun i ↦ (a P π d n i).toAlgebra
  let : ∀ i, Algebra A (F P π d n i) := fun i ↦ (sectionMap (edge P π d (n i))).toAlgebra
  let : ∀ i, Algebra A (U P π d n i) := fun i ↦ (sectionMap (outer P π d (n i))).toAlgebra
  have : ∀ i, IsUniform (E P π d n i) :=
    fun i ↦ sections_uniform p _ (annulus_open P π d n i)
  have : ∀ i, IsUniform (F P π d n i) :=
    fun i ↦ sections_uniform p _ (edge_open P π d (n i))
  have : ∀ i, IsPerfectoidTateRing p (U P π d n i) :=
    fun i ↦ sections_perfectoid p _ (outer_open P π d (n i))
  have : ∀ i, IsUniform (U P π d n i) := fun _ ↦ IsPerfectoidTateRing.isUniform p
  let : ∀ i, UniformSpace (H i) := fun i ↦ finiteUniform (E P π d n i) (H i)
  let : ∀ i, UniformSpace (J i) := fun i ↦ finiteUniform (F P π d n i) (J i)
  let : ∀ i, UniformSpace (D i) := fun i ↦ finiteUniform (U P π d n i) (D i)
  obtain ⟨hg,hr,hm,ht,h₂,hc,hu⟩ :=
    open_uniform_family he (E P π d n) (annulus_unit P π d n)
  obtain ⟨jg,jr,jm,jt,j₂,jc,ju⟩ :=
    open_uniform_family he (F P π d n) (fun i ↦ edge_unit P π d (n i))
  have hud (i : ℕ) : IsUnit (algebraMap A (U P π d n i) d) := outer_unit P π d (n i)
  obtain ⟨dg,dr,dm,dt,d₂,dc,du⟩ := open_uniform_family he (U P π d n) hud
  have : ∀ i, IsPerfectoidTateRing p (D i) :=
    fun i ↦ ap.tensor p hd (hud i) (he _ (hud i))
  intro l r i y hy
  refine prefix_tensor (p := p) B (L P π d n hπ hn) (R P π d n hπ hn)
    (fun j ↦ res_apply (left P π d n hπ hn j))
    (fun j ↦ res_apply (right P π d n hπ hn j))
    (i := i) (fromPrefix P π d n hπ hn i)
    (fun j h ↦ res_apply (part P π d n hπ hn h))
    (fun j h ↦ res_cont (part P π d n hπ hn h)) ?_
    (l := res (annulus_outer P π d n (i+1)))
    (r := res (outer_mono P π d n hπ hn (Nat.le_succ i)))
    (res_apply _) (res_apply _) (nextRatio P π d n i) (step_inside ..)
    (step_exterior P π d n hπ hn i) (step_overlap P π d n hπ hn i)
    (res_cont _) (res_cont _) ?_ (sectionMap_continuous _) (π:A) hπ y hy
  · intro j h x
    unfold L R fromPrefix
    rw [← RingHom.comp_apply,← RingHom.comp_apply,res_comp,res_comp]
  · intro x
    unfold L R fromPrefix
    rw [← RingHom.comp_apply,res_comp,← RingHom.comp_apply,res_comp,
      ← RingHom.comp_apply,res_comp]

end ScottishTwenty.Shell.Regions
end
