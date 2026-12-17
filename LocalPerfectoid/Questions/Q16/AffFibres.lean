module

public import LocalPerfectoid.Questions.Q16.PerfectTensor

/-! # Affinoid perfectoid fibre products and finite v-covers

The tensor product remains perfect. Tau Ceti's base-change theorem
therefore gives an actual affinoid perfectoid test and lifts any
pair of compatible points. This identifies the covering sieves with
the finite joint surjectivity test without universal quantifiers.
-/

@[expose] public section
noncomputable section
namespace ScottishSixteen.Support.Perf

open TauCeti TauCeti.Huber TauCeti.AdicSpace TauCeti.Perfectoid CategoryTheory

variable {p : ℕ} [Fact p.Prime]

abbrev ptMap {X Y : Aff p} (f : X ⟶ Y) := (underlying p).map f

theorem fibre (A B C : Aff p) (f : B ⟶ A) (g : C ⟶ A) :
    ∃ (D : Aff p) (i : D ⟶ B) (j : D ⟶ C),
      IsPullback ((Perf.forget p).map i) ((Perf.forget p).map j)
        ((Perf.forget p).map f) ((Perf.forget p).map g) ∧
      ∀ x y, ptMap f x = ptMap g y → ∃ z, ptMap i z = x ∧ ptMap j z = y := by
  let φ := ofPairHomEquiv A.sheafy B.sheafy f
  let ψ := ofPairHomEquiv A.sheafy C.sheafy g
  let : Algebra A.R B.R := φ.toRingHom.toAlgebra
  let : Algebra A.R C.R := ψ.toRingHom.toAlgebra
  have : IsAdicHom (algebraMap A.R B.R) := IsAdicHom.of_isTateRing φ.continuous_toRingHom
  have : IsAdicHom (algebraMap A.R C.R) := IsAdicHom.of_isTateRing ψ.continuous_toRingHom
  let R := CompletedTensor A.R B.R C.R
  let hI := B.integral.completedTensor A.R C.integral
  have hzero : (p : R) = 0 := by rw [← map_natCast (algebraMap A.R R), A.zero, map_zero]
  have hp := perfect_tensor A B C
  have ht : IsPerfectoidTateRing p R := by
    rcases subsingleton_or_nontrivial R with hs | hn
    · exact isPerfectoidTateRing_of_subsingleton p _
    have : CharP R p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hzero
    exact isPerfectoidTateRing_iff_perfectRing.mpr hp
  have := isStablyUniform_of_perfectRing hzero
  have hS := isSheafyForEveryPresentation_of_isStablyUniform hI.isRingOfIntegralElements
  let D : Aff p := { R := R, zero := hzero, integral := hI, sheafy := hS }
  let i : D ⟶ B := comapOfPair B.sheafy hS (Pair.completedTensor.inl A.R B.integral C.integral)
  let j : D ⟶ C := comapOfPair C.sheafy hS (Pair.completedTensor.inr A.R B.integral C.integral)
  have hf : comapOfPair A.sheafy B.sheafy φ = (Perf.forget p).map f :=
    comapOfPair_ofPairHomEquiv _ _ _
  have hg : comapOfPair A.sheafy C.sheafy ψ = (Perf.forget p).map g :=
    comapOfPair_ofPairHomEquiv _ _ _
  refine ⟨D, i, j, ?_, ?_⟩
  · rw [← hf, ← hg]
    exact affinoid_isPullback A.sheafy B.sheafy C.sheafy hS φ ψ rfl rfl
  · intro x y hxy
    apply exists_ofPair_completedTensor_point A.sheafy B.sheafy C.sheafy hS φ ψ rfl rfl
    erw [hf, hg]
    exact hxy

theorem cover_iff (X : Aff p) (s : Sieve X) :
    s ∈ vTopology p X ↔ Site.finiteCover (underlying p) s := by
  refine ⟨Site.finite_of_mem _ , ?_⟩
  rintro ⟨ι, hι, Y, f, hf, hs⟩ Z g
  choose W i j h hl using fun a ↦ fibre X (Y a) Z (f a) g
  refine ⟨ι, hι, W, j, ?_, ?_⟩
  · intro a
    have e : i a ≫ f a = j a ≫ g := (h a).w
    change s (j a ≫ g)
    rw [← e]
    exact s.downward_closed (hf a) _
  · intro z
    obtain ⟨a, y, hy⟩ := hs (ptMap g z)
    obtain ⟨w, _, hw⟩ := hl a y z hy
    exact ⟨a, w, hw⟩

end ScottishSixteen.Support.Perf
end
