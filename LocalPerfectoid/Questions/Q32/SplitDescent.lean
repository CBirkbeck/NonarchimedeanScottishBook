module

public import LocalPerfectoid.Questions.Q32.NilLocalizationLinear
public import LocalPerfectoid.Questions.Q32.NilSheafyCoordinates

/-!
# Sheafiness descends along a continuously split map of Tate rings

We localize a single linear projection, with no finiteness, nilpotence
or multiplicativity condition. The localization argument adapts the
coordinate construction in NilLocalizationPush. For descent it suffices
to compare pairs of Laurent restrictions on all iterated charts.
-/

@[expose] public section
noncomputable section

namespace LocalPerfectoid.ScottishBook
open TauCeti TauCeti.Huber LocalPerfectoid.Sparse UniformSpace Topology
open SplitNil
attribute [local instance] Classical.decEq

variable {A D : Type} [CommRing A] [CommRing D] [UniformSpace A] [UniformSpace D]
    [IsTopologicalRing A] [IsTopologicalRing D] [IsTateRing A] [IsTateRing D]

/-- A continuous ring homomorphism split as a continuous module map. -/
def LinearlySplit (e : A →+* D) : Prop :=
  Continuous e ∧ ∃ r : D →+ A, Continuous r ∧ r 1 = 1 ∧
    ∀ a b, r (e a * b) = a * r b

variable {e : A →+* D}

omit [IsTateRing A] [IsTateRing D] [IsTopologicalRing A] [IsTopologicalRing D] in
theorem LinearlySplit.embedding (h : LinearlySplit e) : IsEmbedding e := by
  obtain ⟨he,r,hr,h1,hl⟩ := h
  exact IsEmbedding.of_leftInverse (fun a ↦ by simpa [h1] using hl a 1) hr he

omit [IsTateRing D] in
set_option maxHeartbeats 900000 in
theorem LinearlySplit.chart (h : LinearlySplit e)
    (c : RationalChart A) (P : PairOfDefinition A) (Q : PairOfDefinition D) :
    ∃ j : c.model P →+* (c.push e).model Q,
      LinearlySplit j ∧ ∀ a, j (c.ι P a) = (c.push e).ι Q (e a) := by
  obtain ⟨he,r,hr,h1,hl⟩ := h
  let S := Localization.Away c.den
  let R := Localization.Away (e c.den)
  let T := c.nums
  let M := (c.push e).nums
  have hM : (M : Set D) = e '' (T : Set A) := by
    ext z
    exact c.mem_push_nums e z
  let ha : P.HasDenominatorPower T c.den S := c.hden P
  let hd : Q.HasDenominatorPower M (e c.den) R := (c.push e).hden Q
  let _ := P.locUniformSpace T c.den S ha
  have _ := P.isUniformAddGroup_locUniformSpace T c.den S ha
  have _ := P.isTopologicalRing_locUniformSpace T c.den S ha
  let _ := Q.locUniformSpace M (e c.den) R hd
  have _ := Q.isUniformAddGroup_locUniformSpace M (e c.den) R hd
  have _ := Q.isTopologicalRing_locUniformSpace M (e c.den) R hd
  have _ := Q.isHuberRing_locUniformSpace M (e c.den) R hd
  have hu : IsUnit (((algebraMap D R).comp e) c.den) :=
    IsLocalization.Away.algebraMap_isUnit (e c.den)
  let j : S →+* R := IsLocalization.Away.lift c.den hu
  have hj : ∀ a, j (algebraMap A S a) = algebraMap D R (e a) :=
    IsLocalization.Away.lift_eq c.den hu
  have hjc : Continuous j := by
    rw [P.locUniformSpace_toTopologicalSpace]
    refine P.continuous_of_continuous_algebraMap_of_isPowerBounded T c.den S ha j ?_ ?_
    · have hdc : Continuous (algebraMap D R) := by
        rw [Q.locUniformSpace_toTopologicalSpace]
        exact Q.continuous_algebraMap_locTopology M (e c.den) R hd
      exact (hdc.comp he).congr (fun a => (hj a).symm)
    · intro f hf
      rw [Summand.map_divBy e c.den j hj]
      exact Q.isPowerBounded_divBy_locUniformSpace M _ R hd (by rw [hM]; exact ⟨f,hf,rfl⟩)
  obtain ⟨l, lc, ll, lh⟩ := SplitNil.continuous_coords e r hl c.den j hj
    he hr P Q T M hM ha hd
  let j₀ := (Completion.coeRingHom : R →+* Completion R).comp j
  have hj₀ : Continuous j₀ := (Completion.continuous_coe _).comp hjc
  let J := Completion.extensionHom j₀ hj₀
  let l₀ := (Completion.coeRingHom : S →+* Completion S).toAddMonoidHom.comp l
  have hl₀ : Continuous l₀ := (Completion.continuous_coe _).comp lh
  let L := l₀.extension hl₀
  have hJ : Continuous J := Completion.continuous_extension
  have hL : Continuous L := l₀.continuous_extension _
  have heJ (a : S) : J ↑a = ↑(j a) := Completion.extensionHom_coe _ _ _
  have heL (b : R) : L ↑b = ↑(l b) := AddMonoidHom.extension_coe _ _ _
  have heL' (b : D) : L ((c.push e).ι Q b) = c.ι P (r b) := by
    simp only [RationalChart.ι, PairOfDefinition.toCompletionLoc_apply]
    exact (heL _).trans (congrArg (fun x : S => (x : Completion S)) (lc b))
  refine ⟨J, ⟨hJ,L,hL,?_,?_⟩,?_⟩
  · have h := heL' 1
    rw [map_one,h1,map_one] at h
    exact h
  · change ∀ x : Completion S, ∀ y : Completion R, L (J x * y) = x * L y
    intro x y
    refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a b
    rw [heJ, ← Completion.coe_mul, heL, ll, Completion.coe_mul, heL]
  · intro a
    simp only [RationalChart.ι, PairOfDefinition.toCompletionLoc_apply]
    exact (heJ _).trans (congrArg (fun x : R => (x : Completion R)) (hj a))

variable [IsUniformAddGroup A] [CompleteSpace A]

set_option maxHeartbeats 800000 in
theorem LinearlySplit.closed (h : LinearlySplit e) (hd : AllLaurentClosed D) :
    AllLaurentClosed A := by
  obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := D)
  intro P f hf
  have hpos := h.chart (pos f) P Q
  have hneg := h.chart (neg f) P Q
  rw [pos_push] at hpos
  rw [neg_push] at hneg
  obtain ⟨j,hj,ej⟩ := hpos
  obtain ⟨k,hk,ek⟩ := hneg
  let a := ((pos f).ι P).prod ((neg f).ι P)
  let b := ((pos (e f)).ι Q).prod ((neg (e f)).ι Q)
  have hb : IsEmbedding b := (hd Q (e f) ((neg (e f)).hden Q)).isEmbedding
  have hc : Continuous a := ((pos f).continuous_ι P).prodMk ((neg f).continuous_ι P)
  have heq : (j.prodMap k) ∘ a = b ∘ e := funext fun x ↦ Prod.ext (ej x) (ek x)
  have ha : IsEmbedding a := IsEmbedding.of_comp hc
    (show Continuous (j.prodMap k) from hj.1.prodMap hk.1)
    (by rw [heq]; exact hb.comp h.embedding)
  exact (AddMonoidHom.isUniformEmbedding_of_isEmbedding
    (f := a.toAddMonoidHom) ha).isClosedEmbedding

section Descent
variable (C : ∀ (S : Type) [CommRing S] [UniformSpace S] [IsTopologicalRing S]
  [IsTateRing S], Prop)

/-- Continuous module summands of members of a class of Tate rings. -/
def SummandOf (R : Type) [CommRing R] [UniformSpace R] [IsTopologicalRing R]
    [IsTateRing R] : Prop :=
  ∃ (S : Type) (_ : CommRing S) (_ : UniformSpace S) (_ : IsTopologicalRing S)
    (_ : IsTateRing S) (_ : IsUniformAddGroup S) (_ : CompleteSpace S) (_ : T2Space S)
    (i : R →+* S), LinearlySplit i ∧ C S

variable (step : ∀ {S : Type} [CommRing S] [UniformSpace S] [IsTopologicalRing S] [IsTateRing S],
    C S → ∀ (P : PairOfDefinition S) (c : RationalChart S), C (c.model P))
  (test : ∀ {S : Type} [CommRing S] [UniformSpace S] [IsUniformAddGroup S]
    [IsTopologicalRing S] [IsTateRing S] [CompleteSpace S] [T2Space S],
    C S → AllLaurentClosed S)

include step test in
/-- Descent via closed Laurent embeddings. The given projection only needs
to be defined on the original rings. -/
theorem sheafy_of_linearlySplit [T2Space A] [IsUniformAddGroup D] [CompleteSpace D] [T2Space D]
    (h : LinearlySplit e) (hd : C D) : IsSheafyRing A := by
  apply sheafy_of_closed (C := SummandOf C)
  · rintro S _ _ _ _ ⟨R,_,_,_,_,_,_,_,j,hj,hR⟩ P c
    obtain ⟨Q⟩ := IsHuberRing.nonempty_pairOfDefinition (A := R)
    obtain ⟨k,hk,_⟩ := hj.chart c P Q
    exact ⟨_,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,k,hk,step hR Q (c.push j)⟩
  · rintro S _ _ _ _ _ _ _ ⟨R,_,_,_,_,_,_,_,j,hj,hR⟩
    exact hj.closed (test hR)
  · exact ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
      inferInstance,inferInstance,e,h,hd⟩

end Descent
end LocalPerfectoid.ScottishBook
end
