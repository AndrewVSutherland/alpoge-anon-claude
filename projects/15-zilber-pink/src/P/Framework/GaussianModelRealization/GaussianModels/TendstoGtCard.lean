module

public import P.Framework.GaussianModelRealization.GaussianModels.GramRead
import P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix
import P.Framework.GaussianModelRealization.GaussianModels.TagSteps
import P.Framework.GaussianModelRealization.GaussianModels.TendstoGtLog

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization
open MeasureTheory
variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {σ κ : Type} [Fintype σ] [DecidableEq σ] [Fintype κ]

theorem integrableOnEqExp (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) {I : Finset BinaryIndex}
    (A : InjectiveIdentityMatrixAgreeTagData r I) (s : FilteredColumnSystem BinaryIndex σ κ) (hs : s.IsAdmissible (TagCondition I)) {a : ℝ} (ha : 0 < a) :
    IntegrableOn
      (fun β => Real.exp (a * β) * FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)))
      Set.univ ∧
    aevalIff_22 r s a = ∫ β, a * Real.exp (a * β) *
      FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) := by
  obtain ⟨ρ'⟩ := PreorderMatrixColTagData.hcolsMatrix A.r
  have hx : ∀ i, TagCondition I (s.x i) := hs.1
  obtain ⟨hi, hvImpl⟩ := BotSupEqIntegrableOnExpMulIicTheory.integrableEqExp ρ' (s.v.map (↑)) s.β h hx ha
  simp only [BotSupEqIntegrableOnExpMulIicTheory.stepIdentity_37 m ρ' s.v hx]
  refine ⟨integrableOn_univ.2 ?_, ?_⟩
  · simpa [← mul_assoc, ha.ne'] using hi.const_mul a⁻¹
  · rw [aevalIff_22, ← A.agree (fun _ : σ => (⟨PartitionPath.zero, 0⟩ : Tag (PartitionPath BinaryIndex)))
      (fun i => ⟨aevalIffEvalIff (s.x i) a, a * s.β i⟩) _ (fun _ => aevalIff_10 I) fun i => (hx i).aevalIffEvalIff a]
    exact hvImpl

theorem tendstoGtCard (h : MatrixMoveTagData r) {ρ : PreorderSubMonotoneTagData r} (m : AevalIffStepReadTagData ρ) {I : Finset BinaryIndex}
    (A : InjectiveIdentityMatrixAgreeTagData r I) (s : FilteredColumnSystem BinaryIndex σ κ) (hs : s.IsAdmissible (TagCondition I)) :
    Tendsto (fun L : ℕ => (Fintype.card σ : ℝ) *
        (L * (Real.log (aevalIff_22 r s (1 / L)) - Real.log (Fintype.card σ))))
      atTop (𝓝 (integratedColumnRank m.F s)) := by
  set f := fun β => FiniteMassSubmoduleSystem.rank (columnSpan s.v fun i => (m.F (s.x i)).step (β - s.β i)) with hf
  have anti : Antitone f := fun b b' hb => FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe <| iSup_mono fun i =>
    SubmoduleSystem.Sub.scalarColumnImageInclusion _ ((m.F _).anti (by linarith))
  have top : FiniteMassSubmoduleSystem.rank (⊤ : m.W.N.Sub σ) = Fintype.card σ := by rw [FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, h.eNNRealLeMetric m, mul_one]
  have shift (x : m.W.N.F) (t : ℝ) :
      IntegrableOn (fun β => m.W.N.mass - FiniteMassSubmoduleSystem.rank (x.step (β - t))) (Set.Iio 0) := by
    have := ((BotSupEqIntegrableOnExpMulIicTheory.integrableOnGtStep x (-t)).integrable_indicator
      measurableSet_Iio).comp_sub_right t
    refine (integrable_indicator_iff measurableSet_Iio).1
      (this.congr (Eventually.of_forall fun β => ?_))
    simp only [Set.indicator, Set.mem_Iio, sub_lt_iff_lt_add, neg_add_cancel]
    split_ifs <;> rfl
  choose e he using hs.2
  have low : IntegrableOn (fun β => (Fintype.card σ : ℝ) - f β) (Set.Iio 0) := by
    refine Integrable.mono'
      (integrable_finsetSum univ fun j _ => shift (m.F (s.x (e j))) (s.β (e j)))
      (measurable_const.sub anti.measurable).aestronglyMeasurable (Eventually.of_forall fun β => ?_)
    rw [Real.norm_of_nonneg (sub_nonneg.2 (top ▸ FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top)), ← top]
    exact BotSupEqIntegrableOnExpMulIicTheory.subLeSum_5 s.v _ e he
  convert BotSupEqIntegrableOnExpMulIicTheory.tendstoGtLog_12 anti.measurable (fun β => FiniteMassSubmoduleSystem.valueNonneg_5 _)
    (fun β => top ▸ FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe le_top) (fun a ha => (integrableOnEqExp h m A s hs ha).imp_left
      integrableOn_univ.1) low using 2
  simp only [integratedColumnRank, Finite.of_fintype, dite_true, hf]
  congr!

end ArithmeticProofFramework.FlatRealization
