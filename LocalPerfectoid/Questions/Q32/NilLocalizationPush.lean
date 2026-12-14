module

public import LocalPerfectoid.Questions.Q32.NilLocalizationLinear

/-!
# Base changes of a split nilpotent extension

On charts pulled back from the quotient, both the section and the coordinate
maps can be localized algebraically, then extended by continuity.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.SplitNil
open TauCeti TauCeti.Huber TauCeti.Localization LocalPerfectoid.Sparse UniformSpace

variable {A D ι : Type*} [CommRing A] [CommRing D] [Fintype ι]
  [TopologicalSpace A] [TopologicalSpace D] (d : SplitNil A D ι)

theorem expand_away {S R : Type*} [CommRing S] [CommRing R]
    [Algebra A S] [Algebra D R] (s : A)
    [IsLocalization.Away s S] [IsLocalization.Away (d.inc s) R]
    (j : S →+* R) (hj : ∀ a, j (algebraMap A S a) = algebraMap D R (d.inc a))
    (l : ι → R →+ S) (lc : ∀ i b, l i (algebraMap D R b) = algebraMap A S (d.l i b))
    (ll : ∀ i x y, l i (j x * y) = x * l i y)
    (y : R) : ∑ i, j (l i y) * algebraMap D R (d.v i) = y := by
  obtain ⟨n,b,hb⟩ := IsLocalization.Away.surj (d.inc s) y
  let a := algebraMap A S s ^ n
  have he : j a * y = algebraMap D R b := by
    rw [mul_comm,show j a = _ from map_pow j (algebraMap A S s) n,hj,hb]
  apply ((IsLocalization.Away.algebraMap_isUnit (S := S) s).pow n |>.map j).mul_left_cancel
  rw [Finset.mul_sum,he]
  dsimp [a] at he
  simp only [← mul_assoc, ← map_mul, ← ll, he, lc, hj]
  conv_rhs => rw [← d.expand b]
  simp only [map_sum,map_mul]

variable [IsTopologicalRing A] [IsTateRing A] [IsTopologicalRing D]

set_option maxHeartbeats 900000 in
theorem coords (c : RationalChart A) (P : PairOfDefinition A) (Q : PairOfDefinition D) :
    ∃ (j : c.model P →+* (c.push d.inc).model Q)
      (l : ι → (c.push d.inc).model Q →+ c.model P),
      Continuous j ∧ (∀ a, j (c.ι P a) = (c.push d.inc).ι Q (d.inc a)) ∧
      (∀ i, Continuous (l i)) ∧
      (∀ i b, l i ((c.push d.inc).ι Q b) = c.ι P (d.l i b)) ∧
      (∀ i x y, l i (j x * y) = x * l i y) ∧
      ∀ y, ∑ i, j (l i y) * (c.push d.inc).ι Q (d.v i) = y := by
  let S := Localization.Away c.den
  let R := Localization.Away (d.inc c.den)
  let T := c.nums
  let M := (c.push d.inc).nums
  have hM : (M : Set D) = d.inc '' (T : Set A) := by
    ext z
    exact c.mem_push_nums d.inc z
  let ha : P.HasDenominatorPower T c.den S := c.hden P
  let hd : Q.HasDenominatorPower M (d.inc c.den) R := (c.push d.inc).hden Q
  let _ := P.locUniformSpace T c.den S ha
  have _ := P.isUniformAddGroup_locUniformSpace T c.den S ha
  have _ := P.isTopologicalRing_locUniformSpace T c.den S ha
  let _ := Q.locUniformSpace M (d.inc c.den) R hd
  have _ := Q.isUniformAddGroup_locUniformSpace M (d.inc c.den) R hd
  have _ := Q.isTopologicalRing_locUniformSpace M (d.inc c.den) R hd
  have _ := Q.isHuberRing_locUniformSpace M (d.inc c.den) R hd
  have hu : IsUnit (((algebraMap D R).comp d.inc) c.den) :=
    IsLocalization.Away.algebraMap_isUnit (d.inc c.den)
  let j : S →+* R := IsLocalization.Away.lift c.den hu
  have hj : ∀ a, j (algebraMap A S a) = algebraMap D R (d.inc a) :=
    IsLocalization.Away.lift_eq c.den hu
  have hjc : Continuous j := by
    rw [P.locUniformSpace_toTopologicalSpace]
    refine P.continuous_of_continuous_algebraMap_of_isPowerBounded T c.den S ha j ?_ ?_
    · have hdc : Continuous (algebraMap D R) := by
        rw [Q.locUniformSpace_toTopologicalSpace]
        exact Q.continuous_algebraMap_locTopology M (d.inc c.den) R hd
      exact (hdc.comp d.ci).congr (fun a => (hj a).symm)
    · intro f hf
      rw [Summand.map_divBy d.inc c.den j hj]
      exact Q.isPowerBounded_divBy_locUniformSpace M _ R hd (by rw [hM]; exact ⟨f,hf,rfl⟩)
  choose l lc ll lh using fun i => continuous_coords d.inc (d.l i) (d.lin i) c.den j hj
    d.ci (d.cl i) P Q T M hM ha hd
  let j₀ := (Completion.coeRingHom : R →+* Completion R).comp j
  have hj₀ : Continuous j₀ := (Completion.continuous_coe _).comp hjc
  let J := Completion.extensionHom j₀ hj₀
  let l₀ (i : ι) := (Completion.coeRingHom : S →+* Completion S).toAddMonoidHom.comp (l i)
  have hl₀ (i : ι) : Continuous (l₀ i) := (Completion.continuous_coe _).comp (lh i)
  let L (i : ι) := (l₀ i).extension (hl₀ i)
  have hJ : Continuous J := Completion.continuous_extension
  have hL (i : ι) : Continuous (L i) := (l₀ i).continuous_extension _
  have heJ (a : S) : J ↑a = ↑(j a) := Completion.extensionHom_coe _ _ _
  have heL (i : ι) (b : R) : L i ↑b = ↑(l i b) := AddMonoidHom.extension_coe _ _ _
  refine ⟨J,L,hJ,?_,hL,?_,?_,?_⟩
  · intro a
    simp only [RationalChart.ι, PairOfDefinition.toCompletionLoc_apply]
    exact (heJ _).trans (congrArg (fun x : R => (x : Completion R)) (hj a))
  · intro i b
    simp only [RationalChart.ι, PairOfDefinition.toCompletionLoc_apply]
    exact (heL i _).trans (congrArg (fun x : S => (x : Completion S)) (lc i b))
  · intro i
    change ∀ x : Completion S, ∀ y : Completion R, L i (J x * y) = x * L i y
    intro x y
    refine Completion.induction_on₂ x y (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro a b
    rw [heJ, ← Completion.coe_mul, heL, ll, Completion.coe_mul, heL]
  · simp only [RationalChart.ι, PairOfDefinition.toCompletionLoc_apply]
    change ∀ y : Completion R, ∑ i, J (L i y) * (↑(algebraMap D R (d.v i)) : Completion R) = y
    intro y
    refine Completion.induction_on y (isClosed_eq (by fun_prop) continuous_id) ?_
    intro b
    simp only [heL, heJ, ← Completion.coe_mul]
    exact (map_sum (Completion.coeRingHom : R →+* Completion R) _ _).symm.trans
      (congrArg (fun x : R => (x : Completion R)) (d.expand_away c.den j hj l lc ll b))


theorem push (c : RationalChart A) (P : PairOfDefinition A) (Q : PairOfDefinition D) :
    ∃ e : SplitNil (c.model P) ((c.push d.inc).model Q) ι,
      (∀ i y, e.l i ((c.push d.inc).ι Q y) = c.ι P (d.l i y)) ∧
      (∀ x, e.inc (c.ι P x) = (c.push d.inc).ι Q (d.inc x)) ∧
      (∀ y, e.proj ((c.push d.inc).ι Q y) = c.ι P (d.proj y)) := by
  obtain ⟨j,l,hj,hje,hl,hle,hlin,hex⟩ := d.coords c P Q
  let k := (c.ι P).comp d.proj
  have hk (a : A) : k (d.inc a) = c.ι P a := by simp [k,d.left]
  have hu : IsUnit (k (c.push d.inc).den) := by rw [RationalChart.push_den,hk]; exact c.isUnit_ι _
  have hb (x : D) (hx : x ∈ (c.push d.inc).nums) : IsPowerBounded (k x * ↑hu.unit⁻¹) := by
    obtain ⟨a,ha,rfl⟩ := (c.mem_push_nums _ _).mp hx
    have he : hu.unit = (c.isUnit_ι P).unit := Units.ext (hk _)
    rw [hk, he]
    exact c.isPowerBounded_fraction P _ ha
  obtain ⟨p,hp,he⟩ := (c.push d.inc).extend Q k ((c.continuous_ι P).comp d.cp) hu hb
  have hpe (y : D) : p ((c.push d.inc).ι Q y) = c.ι P (d.proj y) := DFunLike.congr_fun he y
  have hleft (x : c.model P) : p (j x) = x := by
    have h := c.eq_id P (p.comp j) (hp.comp hj) (by
      ext a
      simp only [RingHom.comp_apply,hje,hpe,d.left])
    exact DFunLike.congr_fun h x
  let v (i : ι) := (c.push d.inc).ι Q (d.v i)
  refine ⟨⟨j,p,hj,hp,hleft,?_,v,l,hl,hlin,hex⟩,hle,hje,hpe⟩
  intro y
  have hm (i : ι) : v i - j (p (v i)) ∈ nilradical ((c.push d.inc).model Q) := by
    unfold v
    rw [hpe,hje,← map_sub,mem_nilradical]
    exact (d.nil _).map _
  have hid : y - j (p y) = ∑ i, j (l i y) * (v i - j (p (v i))) := by
    have ht : ∑ i, j (l i y) * v i = y := hex y
    simp only [mul_sub, Finset.sum_sub_distrib,ht]
    congr 1
    conv_lhs => rw [← ht]
    simp only [map_sum,map_mul,hleft]
  rw [hid, ← mem_nilradical]
  exact Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (hm i)

end LocalPerfectoid.ScottishBook.SplitNil
