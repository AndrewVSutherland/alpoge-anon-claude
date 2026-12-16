module

public import P.Framework.PrimePowerFiltrations.GoodRuleTowers.Isomorphic
public import P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.MapPosPart

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.L2Filtration
open RadialMetricAction
namespace Flat
variable {L : Type*} [CompleteRankLattice L] {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {Φ : Flat L ν}
  {f g : Ω → ℝ} {x y z : L2Filtration L} {A B : Set Ω} {S T : L}

theorem subringInProof_10.isomorphicImpl (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 A T) : S = T := by
  have h := congrArg (fun w : L2Filtration L => w.step 1) (Flat.isomorphicImpl hS.rep hT.rep)
  simpa only [stepEqS _ one_pos le_rfl] using h

theorem subringInProof_10.congr (hS : Φ.subringInProof_10 A S) (h : A = B) : Φ.subringInProof_10 B S := h ▸ hS

theorem topInProof (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) : IsOpposite x y := by
  have h := Φ.add hx hy
  simp only [add_neg_cancel] at h
  exact Flat.isomorphicImpl h (Flat.aevalIff Φ)

theorem comapBound (hx : Φ.Rep f x) (hy : Φ.Rep (fun ω => -f ω) y) (hz : Φ.Rep g z) : PairingsCancelOnSteps x y z := by
  rw [(topInProof hx hy).sEqStep, Φ.lowIdentity hz hx, Φ.lowIdentity hz hy]
  simp [integral_neg]

theorem repGt (hx : Φ.Rep f x) (hy : Φ.Rep g y) (h : IsOpposite x y) : Φ.Rep (fun ω => -f ω) y := by
  obtain ⟨y', hy'⟩ := Φ.ex (f := fun ω => -f ω) (Φ.measurableGtENNReal hx).neg (Φ.memLp hx).neg
  rw [(topInProof hx hy').yIdentity_14 h (comapBound hx hy' hy)]
  exact hy'

variable [IsFiniteMeasure ν]
theorem subringInProof_166 (Φ : Flat L ν) : Φ.subringInProof_10 ∅ ⊥ := by
  obtain ⟨S, hS⟩ := existsMvPowerSeries Φ MeasurableSet.empty
  have e : S = ⊥ := by
    by_contra hNeInProof
    have hvImpl := RealValuedLattice.strict (bot_lt_iff_ne_bot.2 hNeInProof)
    rw [hS.aevalEqC, CompleteRankLattice.val_bot] at hvImpl
    simp at hvImpl
  exact e ▸ hS

theorem subringUniv (Φ : Flat L ν) : Φ.subringInProof_10 univ ⊤ := by
  obtain ⟨S, hS⟩ := existsMvPowerSeries Φ MeasurableSet.univ
  have e : S = ⊤ := by
    by_contra hNeInProof
    have hvImpl := RealValuedLattice.strict (lt_top_iff_ne_top.2 hNeInProof)
    rw [hS.aevalEqC, realEqRank Φ] at hvImpl
    exact lt_irrefl (totalRank L) hvImpl
  exact e ▸ hS

theorem subringInProof_10.subringMemSup {J : Type*} (s : Finset J) {E : J → Set Ω} {U : J → L}
    (h : ∀ j ∈ s, Φ.subringInProof_10 (E j) (U j)) : Φ.subringInProof_10 (⋃ j ∈ s, E j) (s.sup U) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using subringInProof_166 Φ
  | insert j s _ ih =>
    rw [Finset.sup_insert, Finset.set_biUnion_insert]
    exact (h j (Finset.mem_insert_self j s)).submoduleEqTop (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem subringInProof_10.isComplLinearMap (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 Aᶜ T) : IsCompl S T :=
  IsCompl.of_eq (((hS.degreeOfLeN hT).congr (inter_compl_self A)).isomorphicImpl (subringInProof_166 Φ))
    (((hS.submoduleEqTop hT).congr (union_compl_self A)).isomorphicImpl (subringUniv Φ))

theorem subringInProof_10.split {U : L} (hS : Φ.subringInProof_10 A S) (hT : Φ.subringInProof_10 Aᶜ T) (hU : Φ.subringInProof_10 B U) : U = (U ⊓ S) ⊔ (U ⊓ T) :=
  ((((hU.degreeOfLeN hS).submoduleEqTop (hU.degreeOfLeN hT)).congr (inter_union_compl B A)).isomorphicImpl hU).symm

theorem repInProof_2 (hf : Measurable f) (h2 : MemLp f 2 ν)
    (h : ∀ a, Φ.subringInProof_10 (f ⁻¹' Ici a) (x.step a)) : Φ.Rep f x := by
  obtain ⟨y, hy⟩ := Φ.ex hf h2
  rw [← L2Filtration.ext (funext fun a => (subringIci hy a).isomorphicImpl (h a))]
  exact hy

theorem natAbsInProof (hx : Φ.Rep f x) (c : ℝ) : Φ.Rep (fun ω => f ω + c) (x.shift c) := by
  refine repInProof_2 ((Φ.measurableGtENNReal hx).add_const c) ((Φ.memLp hx).add (memLp_const c)) fun a => ?_
  rw [natAbsEqStep]
  refine (subringIci hx (a - c)).congr ?_
  ext ω
  simp
end Flat

theorem TopComapBoundConstData.repGt_2 {L : Type*} [CompleteRankLattice L] {J : Type} [Fintype J] {x x' : J → L2Filtration L}
    (h : TopComapBoundConstData x x') : ∃ (Ω : Type) (_ : MeasurableSpace Ω) (ν : Measure Ω) (_ : IsFiniteMeasure ν)
      (Φ : Flat L ν) (f : J → Ω → ℝ),
      ∀ j, Φ.Rep (f j) (x j) ∧ Φ.Rep (fun ω => -f j ω) (x' j) := by
  have hc : TopComapBoundConstData (Sum.elim x x') (Sum.elim x' x) := by
    refine ⟨by rintro (j | j); exacts [h.topInProof j, (h.topInProof j).symm], ?_⟩
    rintro (i | i) (k | k)
    · exact h.comapBound i k
    · exact (h.comapBound i k).symm
    · exact ⟨(h.comapBound i k).1.symm, (h.comapBound i k).2.symm⟩
    · exact ⟨(h.comapBound i k).2.symm, (h.comapBound i k).1.symm⟩
  obtain ⟨ν, hν, Φ, hΦ⟩ := hc.isFiniteMeasureGtIndicatorIdentity
  exact ⟨J ⊕ J → ℝ, inferInstance, ν, hν, Φ, fun j ω => ω (Sum.inl j),
    fun j => ⟨hΦ (.inl j), Flat.repGt (hΦ (.inl j)) (hΦ (.inr j)) (h.topInProof j)⟩⟩

end ArithmeticProofFramework.L2Filtration
