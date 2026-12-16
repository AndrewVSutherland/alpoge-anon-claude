module
public import P.Framework.GaussianModels.StepRankIntegrals.SubmoduleSystemIdentity2
import P.Framework.GaussianModels.StepRankIntegrals.InrBoundBound
import P.Framework.GaussianModels.StepRankIntegrals.ScalarColumnImageLeS
import P.Framework.GaussianModels.CentralLimitModels.LimConstAddLe
import P.Framework.GaussianModels.StepRankIntegrals.CellIffAddBoundEq

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
set_option warn.classDefReducibility false
universe u

variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {Q : PartitionPath N → Prop} {J f : ColumnFunctional N} {Δ : ℕ → ColumnFunctional N}

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q f)
variable (hQ : PlusAevalIffScaleMoveAddData Q) (hf : ColumnFunctionalAxioms Q f) (hp : ValuationBoundCondition Q f) {x : PartitionPath N}
include hQ hf hp
theorem integrablePos {ρ κ : Type} [Fintype ρ] [DecidableEq ρ] [Fintype κ] (s : FilteredColumnSystem N ρ κ) (hs : s.IsAdmissible Q) :
    Integrable (fun b => R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
    ∀ φ ξ : ℝ, 0 < φ → 0 < ξ →
      Integrable (fun b => R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0) ∧
      ξ * (∫ b, (R.T.normLeN (R.subInProof_19 s b) φ / φ - if b < 0 then (Fintype.card ρ : ℝ) else 0)) -
        Fintype.card ρ * φ ≤ f (s.evalIff ξ) ∧
      f (s.evalIff ξ) ≤ ξ * ∫ b, (R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  refine ⟨R.integrableGtInrBound hQ hf hp hs, fun φ ξ hφ hξ => ?_⟩
  have hEvalDistinct_6 : (s.evalIff ξ).IsAdmissible Q := ⟨fun i => hQ.scale (hs.1 i) hξ, hs.2⟩
  have sub : ∀ g : ℝ → ℝ, ∫ b, g (b / ξ) = ξ * ∫ b, g b := fun g => by
    simpa [abs_of_pos hξ] using Measure.integral_comp_div g ξ
  have lo := R.cardBound_77 hQ hf hp hEvalDistinct_6 hφ
  have up := R.inrBoundBound_4 hQ hf hp hEvalDistinct_6
  simp only [R.evalIffIdentity_12 hQ hf hp hs hξ, ← sub, div_lt_iff₀ hξ, zero_mul] at lo up ⊢
  exact ⟨R.integrableGtCard hQ hf hp hs hφ, lo, up⟩
end ClosedSubUZeroData

namespace ClosedSubUZeroData
variable (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) {ρ κ : Type} [Fintype ρ] [DecidableEq ρ]
  [Fintype κ] {s : FilteredColumnSystem N ρ κ} {x : PartitionPath N}
include hQ h
variable (r : R.T.DepSubalgebraEndDegreeDepData ℚ)

private theorem bGtPair (hs : s.IsAdmissible Q) (b : ℝ) : R.T.IsPure (R.subInProof_19 s b) := by
  have hf := h.columnFunctionalAxioms
  have hp := h.pair
  have hx : ∀ o : Option κ, Q (o.elim PartitionPath.zero s.x) := fun o => by cases o <;> simp [hQ.zero,
      hs.1]
  have hom : ∀ c, 0 < c → ∀ φ, 0 ≤ φ → R.T.normLeN (R.subInProof_19 s b) (c * φ) = c * R.T.normLeN (R.subInProof_19 s b) φ :=
    fun c hc φ hφ => by
    have e := R.submoduleSystemIdentity_9 hQ hf hp (fun o => o.elim PartitionPath.zero s.x)
      (fun o => (o.elim PartitionPath.zero s.x).dilate c) hx (fun o => hQ.scale (hx o) hc)
      ⟨none, rfl, PartitionPath.aevalIffIdentity_6 hc⟩ c hc (by
        intro ρ' κ' _ _ _ v a ξ β hξ hvImpl
        rw [← h.scale ⟨v, fun i => (a i).elim PartitionPath.zero s.x |>.dilate (ξ i), β⟩ c hc
          ⟨fun i => hQ.scale (hx _) (hξ i), hvImpl⟩]
        simp only [FilteredColumnSystem.evalIff, PartitionPath.evalIffIdentity, mul_comm])
      s.v some (fun i => b - s.β i) hφ
    simp only [Option.elim_some, fun i β => R.evalIffIdentity_7 hQ hf hp (hs.1 i) hc β] at e
    exact e
  refine (ClosedSubmoduleSystem.mulIdentity_63 (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b)).2 fun φ hφ => ?_
  rcases hφ.lt_or_eq with hφ | rfl
  · rw [← mul_one φ, hom φ hφ 1 zero_le_one, mul_one]; rfl
  · simpa [two_mul] using hom 2 two_pos 0 le_rfl

private theorem cardIdentity_99 (hs : s.IsAdmissible Q) :
    J s = ∫ b, (R.T.localRank (R.subInProof_19 s b) - if b < 0 then (Fintype.card ρ : ℝ) else 0) := by
  have hb := (R.integrablePos hQ h.columnFunctionalAxioms h.pair s hs).2 1
  refine le_antisymm ?_ (AntitoneIoiTheory.aLeB_6 (C := Fintype.card ρ * 1) fun ξ hξ => ?_)
  · simpa only [h.scale s 1 one_pos hs, one_mul,
    fun b => ToRealLeOfLeOfRealLeInfTheory.inrBoundEqS_2 (R.bGtPair hQ h hs b)] using (hb 1 one_pos one_pos).2.2
  · simpa only [h.scale s ξ hξ hs, div_one, ClosedSubmoduleSystem.normLeN, ClosedSubmoduleSystem.localRank] using (hb ξ one_pos hξ).2.1

private theorem subMeasurable (hx : Q x) : IsL2Filtration (L := r.M.Sub Unit) fun b => r.ρ (R.mvPolynomialEqLam x b) := by
  have hm : Measurable fun z : ℝ => x.norm * z := measurable_id.const_mul _
  refine MeasurableSetIciMeasureRealComplTheory.antitoneAnti (fun a b hab => r.ρ.monotone (R.antitoneInProof_4 hQ h.columnFunctionalAxioms h.pair hx hab))
    ((ProbabilityTheory.gaussianReal 0 1).map fun z => x.norm * z) ?_ (fun a => ?_) ?_
  · show MemLp id 2 _
    rw [memLp_map_measure_iff measurable_id.aestronglyMeasurable hm.aemeasurable]
    exact (by exact_mod_cast ProbabilityTheory.memLp_id_gaussianReal (μ := 0) (v := 1) 2 :
      MemLp id 2 _).const_mul x.norm
  · have hr := R.normIdentity_6 hQ h.columnFunctionalAxioms h.pair hx a
    rw [map_measureReal_apply hm measurableSet_Ici]
    exact (r.hMem_5 _ hr.1.1 hr.1.2.1).trans hr.2
  · exact r.mass.trans probReal_univ.symm

end ClosedSubUZeroData

theorem ClosedSubUZeroData.idealBound_2 (R : ClosedSubUZeroData Q J) (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} ℚ) (F : PartitionPath N → M.F), RepresentsColumnFunctional Q J M F := by
  classical
  have hf := h.columnFunctionalAxioms
  have hp := h.pair
  obtain ⟨r⟩ := ClosedSubmoduleSystem.closedPrime R.T (R.endDep hQ h)
  let F : PartitionPath N → r.M.F := fun x => if hx : Q x then L2Filtration.ofIsL2Filtration _ (R.subMeasurable hQ h r hx) else 0
  refine ⟨r.M, F, r.mass, L2Filtration.ext (funext fun b => ?_), ?_⟩
  · simp only [F, hQ.zero, dite_true, R.aevalIffEqBot_2 hQ hf hp]
    show r.ρ (if b ≤ 0 then R.T.o else ⊥) = if b ≤ 0 then ⊤ else ⊥
    split_ifs
    · exact top_unique (r.topIdentity_14.ge.trans (r.ρ.monotone fun y hy => SubmoduleSystem.Sub.aevalMemSubmodule_3.1 hy ()))
    · exact CompleteRankLattice.aEqBot ((r.hMem_5 _ ClosedSubmoduleSystem.subEqZero_3.1.1 ClosedSubmoduleSystem.subEqZero_3.1.2.1).trans ClosedSubmoduleSystem.subEqZero_3.2).le
  · intro ρ κ _ _ _ s hs
    rw [R.cardIdentity_99 hQ h hs]
    simp only [integratedColumnRank, Finite.of_fintype ρ, ↓reduceDIte]
    congr! 3 with b
    rw [← r.hMem_5 _ (R.normIdentityMem hQ hf hp hs b) (R.normIdentityLe hQ hf hp hs b), ClosedSubUZeroData.subInProof_19,
      r.submoduleSystemIdentity_13 s.v fun i => (R.normIdentity_6 hQ hf hp (hs.1 i) _).1.imp_right And.left]
    simp only [F, hs.1, dite_true, columnSpan, SubmoduleSystem.Sub.isUnitGtElim, Finset.sup_univ_eq_iSup]
    all_goals congr!
theorem GaussianFunctionalAxioms.idealBound_2 (hQ : PlusAevalIffScaleMoveAddData Q) (h : GaussianFunctionalAxioms Q J Δ) :
    ∃ (M : FiniteMassSubmoduleSystem.{0} ℚ) (F : PartitionPath N → M.F), RepresentsColumnFunctional Q J M F ∧
      ∀ (ι : Type) [Fintype ι], M.genClosure (subInProof_65 Q F) ι = Set.univ := by
  obtain ⟨R⟩ := uZero hQ h h.comapAlgebraMap
  obtain ⟨M, F, hR⟩ := R.idealBound_2 hQ h
  exact RepresentsColumnFunctional.appIdentity_2 hR hQ h

end ArithmeticProofFramework
