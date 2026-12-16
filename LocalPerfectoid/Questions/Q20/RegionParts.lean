module
public import LocalPerfectoid.Questions.Q20.RegionGauge
public import LocalPerfectoid.Questions.Q20.RegionStep
public import LocalPerfectoid.Questions.Q20.LaurentBase

/-! # The canonical normalized rings and finite prefix gluing -/

@[expose] public section
noncomputable section
namespace ScottishTwenty.Shell.Regions
open TauCeti TauCeti.Huber TauCeti.Huber.PairOfDefinition TauCeti.ValuationSpectrum
open ScottishNine.LaurentTree TauCeti.Perfectoid ScottishNine.Laurent
open scoped TauCeti.TopCommRingCat

set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 280000

variable {A : Type} [CommRing A] [UniformSpace A] [IsUniformAddGroup A] [IsTopologicalRing A]
    [CompleteSpace A] [T2Space A] [IsTateRing A] {P : PairOfDefinition A}
    (p : ℕ) [Fact p.Prime] [IsPerfectoidTateRing p A]
    {c : ℝ} (hc : 0 < c) (hc' : c < 1)

variable (P : PairOfDefinition A) (π : Aˣ) (d : A) (n : ℕ → ℕ)
    (hπ : IsTopologicallyNilpotent (π:A)) (hn : Monotone n)

abbrev U (i : ℕ) := sections (outer P π d (n i))
abbrev V (i : ℕ) := sections (inner P π d (n i))
abbrev E (i : ℕ) := sections (annulus P π d n i)
abbrev F (i : ℕ) := sections (edge P π d (n i))

abbrev a (i : ℕ) : A →+* E P π d n i := sectionMap _
abbrev L (i : ℕ) : E P π d n i →+* F P π d n i := res (left P π d n hπ hn i)
abbrev R (i : ℕ) : E P π d n (i+1) →+* F P π d n i := res (right P π d n hπ hn i)
abbrev fromPrefix (i j : ℕ) (h : j ≤ i) : U P π d n i →+* E P π d n j :=
  res (part P π d n hπ hn h)
abbrev fromTail (i j : ℕ) (h : i < j) : V P π d n i →+* E P π d n j :=
  res (tail P π d n hπ hn h)

abbrev normU : ∀ i, NormedCommRing (U P π d n i) :=
  fun i ↦ gauge p π hπ hc hc' _ (outer_open P π d (n i))
abbrev normV : ∀ i, NormedCommRing (V P π d n i) :=
  fun i ↦ gauge p π hπ hc hc' _ (inner_open P π d (n i))
abbrev normE : ∀ i, NormedCommRing (E P π d n i) :=
  fun i ↦ gauge p π hπ hc hc' _ (annulus_open P π d n i)
abbrev normF : ∀ i, NormedCommRing (F P π d n i) :=
  fun i ↦ gauge p π hπ hc hc' _ (edge_open P π d (n i))

omit [Fact p.Prime] [IsPerfectoidTateRing p A] in
lemma res_self (M : P.Presentation) : res (Set.Subset.refl (region M)) =
    RingHom.id (sections M) :=
  ((model M).comparison (model M) (Set.Subset.refl (region M))).unique
    ⟨res_cont _,res_sectionMap _⟩ ⟨continuous_id,RingHom.id_comp _⟩

omit [Fact p.Prime] [IsPerfectoidTateRing p A] in
lemma start : Function.Surjective (fromPrefix P π d n hπ hn 0 0 le_rfl) := by
  change Function.Surjective (res (Set.Subset.refl (region (outer P π d (n 0)))))
  rw [res_self]
  exact Function.surjective_id

def finitePrefix :
    letI := normU p hc hc' P π d n hπ
    letI := normE p hc hc' P π d n hπ
    letI := normF p hc hc' P π d n hπ
    PrefixMaps (U P π d n) (L P π d n hπ hn) (R P π d n hπ hn) := by
  letI := normU p hc hc' P π d n hπ
  letI := normE p hc hc' P π d n hπ
  letI := normF p hc hc' P π d n hπ
  apply prefixMaps (fromPrefix P π d n hπ hn) (start P π d n hπ hn)
    (fun i ↦ res (outer_mono P π d n hπ hn (Nat.le_succ i)))
  · intro i j h x
    unfold fromPrefix
    rw [←RingHom.comp_apply,res_comp]
  · intro i
    have := sections_uniform p _ (outer_open P π d (n (i+1)))
    unfold L fromPrefix
    rw [res_comp]
    exact step_cut P π d n hπ hn i

end ScottishTwenty.Shell.Regions
end
