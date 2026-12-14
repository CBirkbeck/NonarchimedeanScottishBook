module
public import LocalPerfectoid.Questions.Q32.IndAct32
public import LocalPerfectoid.Questions.Q32.IndTransport32
public import LocalPerfectoid.Questions.Q32.IndLaur32Strict

/-!
# Regularity of distinguished equations on coefficient quotients

After extending an ideal in the coefficient algebra to a rational chart,
each monic equation in the remaining variable acts by a closed embedding.
The monic polynomial for the Laurent argument is obtained by translating
the input equation by the image of the variable in the quotient.
-/

@[expose] public section
noncomputable section
namespace LocalPerfectoid.ScottishBook.Ind32
open TauCeti.Huber TauCeti.Perfectoid Topology IndWeier32 Polynomial
set_option maxHeartbeats 1500000

private theorem shift_eval {S T E : Type} [CommRing S] [CommRing T] [CommRing E]
    (f : Polynomial S) (s : S →+* T) (q : T →+* E) (v a : T) :
    ((f.map (q.comp s)).comp (X + C (q v))).eval (q a) = q (f.eval₂ s (v + a)) := by
  rw [eval_comp,eval_add,eval_X,eval_C,eval_map,hom_eval₂,map_add,add_comm]

variable {K σ : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
    [Finite σ] {U D : Type}
    [CommRing U] [UniformSpace U] [IsUniformAddGroup U] [IsTopologicalRing U] [IsTateRing U]
    [CompleteSpace U] [T2Space U] [IsStablyUniform U]
    [CommRing D] [UniformSpace D] [IsTopologicalRing D] [IsTateRing D]
    {b : Disc K (Option σ) →+* U} {t : Disc K (Option σ) →+* D}

/-- Multiplication by a monic polynomial is strict after base change to any
extended coefficient quotient, including nonreduced ones. -/
theorem regular (p : ℕ) [Fact p.Prime] [IsPerfectoidField p K]
    (hb : Lift K b) (ht : Desc32.Tower b t) (I : Ideal (Disc K σ))
    (hi : Desc32.IdealCondition I (b.comp (inc K σ).toRingHom))
    (f : Polynomial (Disc K σ)) (hf : f.Monic) :
    let L := I.map (t.comp (inc K σ).toRingHom)
    IsClosedEmbedding fun x : (D ⧸ L) => Ideal.Quotient.mk L (t (Polynomial.aeval (var K σ) f)) * x := by
  intro L
  have _ := ht.addGroup
  have _ := ht.complete
  have _ := ht.hausdorff
  have hpre := ht.pre (inc K σ).toRingHom
  have hL : IsClosed (L : Set D) := (hi hpre).1
  let E := D ⧸ L
  let _ : UniformSpace E := IsTopologicalAddGroup.rightUniformSpace _
  have _ : IsUniformAddGroup E := isUniformAddGroup_of_addCommGroup
  have _ : CompleteSpace E := QuotientAddGroup.completeSpace_right _ L.toAddSubgroup
  have _ : T1Space E := (Ideal.Quotient.t1Space_iff L).mpr hL
  let q := Ideal.Quotient.mk L
  have hq : IsOpenQuotientMap q := QuotientRing.isOpenQuotientMap_mk L
  have hE : Desc32.Descended I (b.comp (inc K σ).toRingHom) E := by
    refine ⟨D,inferInstance,inferInstance,inferInstance,inferInstance,_,q,hpre,hq,?_⟩
    rw [Ideal.closure_eq_of_isClosed _ hL]
    exact Ideal.mk_ker
  let a := algebraMap K (Disc K (Option σ))
  let ι := algebraMap (Disc K σ) (Disc K (Option σ))
  let v := var K σ
  let g : Polynomial E := (f.map ((q.comp t).comp ι)).comp (X + C (q (t v)))
  let h : K →+* E := (q.comp t).comp a
  have hh : Continuous h :=
    (hq.continuous.comp (ht.cont hb.1)).comp (continuous_algebraMap K _)
  have hg : g.Monic := (hf.map ((q.comp t).comp ι)).comp_X_add_C _
  have he (d : K) : g.eval (h d) = q (t (f.eval₂ ι (v + a d))) :=
    shift_eval f ι (q.comp t) v (a d)
  have hzero : g.eval 0 = q (t (Polynomial.aeval v f)) := by
    have hz := he 0
    rwa [map_zero,map_zero,add_zero,← Polynomial.aeval_def] at hz
  obtain ⟨R,π,ε,ho,hb',hp,heps,ha⟩ := quotient_action hb ht I f
  change IsClosedEmbedding (fun x : E => q (t (Polynomial.aeval v f)) * x)
  rw [← hzero]
  refine IndLaur32.strict K p (E := E) (fun ht' => quotient_closed_all hi hE ht')
    h hh g hg R ho hb' π hp ε heps ?_
  intro d hd
  obtain ⟨φ,hφ,hπ,hR,ha'⟩ := ha d hd
  refine ⟨φ,hφ,hπ,hR,fun z => ?_⟩
  rw [he,he]
  exact ha' z

end LocalPerfectoid.ScottishBook.Ind32
